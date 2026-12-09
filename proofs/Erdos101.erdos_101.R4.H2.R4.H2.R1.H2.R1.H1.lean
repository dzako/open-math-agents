import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4_H2_R1_H2_R1

/-!
# Proof of Erdos101.erdos_101.R4.H2.R4.H2.R1.H2.R1.H1

Projective chart sending the pencil center `p ∈ V` to vertical infinity:
choose `c : ℝ` so `u(q) = (q 0 - p 0) + c * (q 1 - p 1) ≠ 0` for all `q ∈ V.erase p`,
and map `q ↦ ((q 1 - p 1) / u(q), 1 / u(q))`.
-/

open EuclideanGeometry
open scoped Classical

private noncomputable def pt (a b : ℝ) : ℝ² :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]

private lemma pt_zero (a b : ℝ) : pt a b 0 = a := by simp [pt]
private lemma pt_one (a b : ℝ) : pt a b 1 = b := by simp [pt]

private lemma card_line_le_four {V : Finset ℝ²}
    (h5 : NonCollinearFor 5 (V : Set ℝ²)) (p0 v : ℝ²) :
    (V.filter (fun q => ∃ t : ℝ, t • v +ᵥ p0 = q)).card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hgt
  have hAS : (A : Set ℝ²) ⊆ (V : Set ℝ²) := fun q hq =>
    (Finset.mem_filter.mp (hAsub hq)).1
  have hAcol : Collinear ℝ (A : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨p0, v, fun q hq => ?_⟩
    obtain ⟨t, ht⟩ := (Finset.mem_filter.mp (hAsub hq)).2
    exact ⟨t, ht.symm⟩
  have hAncard : (A : Set ℝ²).ncard = 5 := by
    rw [Set.ncard_coe_finset]
    exact hAcard
  exact h5 (A : Set ℝ²) hAS A.finite_toSet hAncard hAcol

private lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> [exact h0; exact h1]

private lemma card_affine_eq_le_four {V : Finset ℝ²}
    (h5 : NonCollinearFor 5 (V : Set ℝ²)) (α β γ : ℝ) (hne : α ≠ 0 ∨ β ≠ 0) :
    (V.filter (fun q => α * q 0 + β * q 1 = γ)).card ≤ 4 := by
  have hsub : ∃ p0 v : ℝ², ∀ q : ℝ², α * q 0 + β * q 1 = γ → ∃ t : ℝ, t • v +ᵥ p0 = q := by
    rcases hne with hα | hβ
    · refine ⟨pt (γ / α) 0, pt (-β / α) 1, fun q hq => ⟨q 1, r2_ext ?_ ?_⟩⟩
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero]
        field_simp [hα]
        linarith
      · simp [pt_one]
    · refine ⟨pt 0 (γ / β), pt 1 (-α / β), fun q hq => ⟨q 0, r2_ext ?_ ?_⟩⟩
      · simp [pt_zero]
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_one]
        field_simp [hβ]
        linarith
  obtain ⟨p0, v, hv⟩ := hsub
  exact (Finset.card_le_card fun q hq =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, hv q (Finset.mem_filter.mp hq).2⟩).trans
    (card_line_le_four h5 p0 v)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R1_H2_R1.H1 := by
  intro V p B h5 hpV hB
  let V' : Finset ℝ² := V.erase p
  -- Pick a generic slope c so u(q) = (q 0 - p 0) + c * (q 1 - p 1) ≠ 0 on V'.
  let Bad : Finset ℝ :=
    (V'.filter (fun q => q 1 ≠ p 1)).image (fun q => -(q 0 - p 0) / (q 1 - p 1))
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset Bad
  let u : ℝ² → ℝ := fun q => (q 0 - p 0) + c * (q 1 - p 1)
  let w : ℝ² → ℝ := fun q => q 1 - p 1
  have hu_ne : ∀ q ∈ V', u q ≠ 0 := by
    intro q hq hu0
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    by_cases h1 : q 1 = p 1
    · have h0 : q 0 = p 0 := by
        dsimp only [u] at hu0
        rw [h1] at hu0
        linarith
      apply hqp
      ext i
      fin_cases i
      · exact h0
      · exact h1
    · apply hc
      refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, h1⟩, ?_⟩
      have hsub : q 1 - p 1 ≠ 0 := sub_ne_zero.mpr h1
      dsimp only [u] at hu0
      field_simp [hsub]
      linarith
  let Φ : ℝ² → ℝ × ℝ := fun q => (w q / u q, 1 / u q)
  have hΦ_inj : Set.InjOn Φ (V' : Set ℝ²) := by
    intro q1 hq1 q2 hq2 heq
    have hu1 : u q1 ≠ 0 := hu_ne q1 hq1
    have hu2 : u q2 ≠ 0 := hu_ne q2 hq2
    have h1 : w q1 / u q1 = w q2 / u q2 := (Prod.mk.inj heq).1
    have h2 : 1 / u q1 = 1 / u q2 := (Prod.mk.inj heq).2
    have hueq : u q1 = u q2 := by
      have : (u q1)⁻¹ = (u q2)⁻¹ := by simpa only [one_div] using h2
      exact inv_injective this
    have hweq : w q1 = w q2 := by
      rw [hueq] at h1
      exact (div_left_inj' hu2).mp h1
    have hy : q1 1 = q2 1 := by dsimp only [w] at hweq; linarith
    have hx : q1 0 = q2 0 := by dsimp only [u] at hueq; rw [hy] at hueq; linarith
    ext i
    fin_cases i
    · exact hx
    · exact hy
  let W : Finset (ℝ × ℝ) := V'.image Φ
  have hW_card : W.card + 1 = V.card := by
    rw [Finset.card_image_of_injOn hΦ_inj, Finset.card_erase_of_mem hpV]
    have hpos : 1 ≤ V.card := Finset.card_pos.mpr ⟨p, hpV⟩
    omega
  -- Vertical fiber at x corresponds to V' on the line through p with direction (1 - c*x, x).
  have h_vert_eq : ∀ x : ℝ,
      (W.filter (fun z => z.1 = x)).card =
      (V'.filter (fun q => w q = x * u q)).card := by
    intro x
    have hfilt : W.filter (fun z => z.1 = x) = (V'.filter (fun q => w q = x * u q)).image Φ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_image, W]
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, hz⟩
        refine ⟨q, ⟨hq, ?_⟩, rfl⟩
        exact (div_eq_iff (hu_ne q hq)).mp hz
      · rintro ⟨q, ⟨hq, hwx⟩, rfl⟩
        exact ⟨⟨q, hq, rfl⟩, (div_eq_iff (hu_ne q hq)).mpr hwx⟩
    rw [hfilt, Finset.card_image_of_injOn (hΦ_inj.mono (by
      intro q hq; exact (Finset.mem_filter.mp hq).1))]
  have h_vert_le3 : ∀ x : ℝ, (W.filter (fun z => z.1 = x)).card ≤ 3 := by
    intro x
    rw [h_vert_eq x]
    let α : ℝ := -x
    let β : ℝ := 1 - c * x
    let γ : ℝ := α * p 0 + β * p 1
    have hne : α ≠ 0 ∨ β ≠ 0 := by
      by_cases hx0 : x = 0
      · right; simp [β, hx0]
      · left; exact neg_ne_zero.mpr hx0
    have hle4 := card_affine_eq_le_four h5 α β γ hne
    have hsub : insert p (V'.filter (fun q => w q = x * u q)) ⊆
        V.filter (fun q => α * q 0 + β * q 1 = γ) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_filter] at hq ⊢
      rcases hq with rfl | ⟨hqV', hwx⟩
      · exact ⟨hpV, rfl⟩
      · refine ⟨(Finset.mem_erase.mp hqV').2, ?_⟩
        dsimp only [α, β, γ, w, u] at hwx ⊢
        linarith
    have hp_not : p ∉ V'.filter (fun q => w q = x * u q) := by
      simp [V']
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hp_not] at hcard
    omega
  -- Affine graph z.2 = a * z.1 + b on W has card ≤ 4.
  have h_graph_eq : ∀ a b : ℝ,
      (W.filter (fun z => z.2 = a * z.1 + b)).card =
      (V'.filter (fun q => b * u q + a * w q = 1)).card := by
    intro a b
    have hfilt : W.filter (fun z => z.2 = a * z.1 + b) =
        (V'.filter (fun q => b * u q + a * w q = 1)).image Φ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_image, W]
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, hz⟩
        refine ⟨q, ⟨hq, ?_⟩, rfl⟩
        have huq : u q ≠ 0 := hu_ne q hq
        dsimp only [Φ] at hz
        field_simp [huq] at hz
        linarith
      · rintro ⟨q, ⟨hq, hlin⟩, rfl⟩
        refine ⟨⟨q, hq, rfl⟩, ?_⟩
        have huq : u q ≠ 0 := hu_ne q hq
        dsimp only [Φ]
        field_simp [huq]
        linarith
    rw [hfilt, Finset.card_image_of_injOn (hΦ_inj.mono (by
      intro q hq; exact (Finset.mem_filter.mp hq).1))]
  have h_graph_le4 : ∀ a b : ℝ, (W.filter (fun z => z.2 = a * z.1 + b)).card ≤ 4 := by
    intro a b
    rw [h_graph_eq a b]
    by_cases hab : b = 0 ∧ a = 0
    · have hemp : V'.filter (fun q => b * u q + a * w q = 1) = ∅ := by
        ext q
        simp [hab.1, hab.2]
      rw [hemp]
      simp
    · let α : ℝ := b
      let β : ℝ := a + b * c
      let γ : ℝ := 1 + α * p 0 + β * p 1
      have hne : α ≠ 0 ∨ β ≠ 0 := by
        by_cases hb0 : b = 0
        · right
          have ha0 : a ≠ 0 := fun ha => hab ⟨hb0, ha⟩
          simp [β, hb0, ha0]
        · left; exact hb0
      have hle4 := card_affine_eq_le_four h5 α β γ hne
      have hsub : V'.filter (fun q => b * u q + a * w q = 1) ⊆
          V.filter (fun q => α * q 0 + β * q 1 = γ) := by
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqV', hlin⟩
        refine Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hqV').2, ?_⟩
        dsimp only [α, β, γ, u, w] at hlin ⊢
        linarith
      exact (Finset.card_le_card hsub).trans hle4
  -- Link between line[ℝ, p, q] ∈ linesWithPointsFor 4 V and vertical fiber card = 3.
  have h_line_p_iff : ∀ q ∈ V',
      line[ℝ, p, q] ∈ linesWithPointsFor 4 (V : Set ℝ²) ↔
      (W.filter (fun z => z.1 = (Φ q).1)).card = 3 := by
    intro q hq
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    have huq : u q ≠ 0 := hu_ne q hq
    have hmem_iff : ∀ r : ℝ², r ∈ line[ℝ, p, q] ↔ w r * u q = w q * u r := by
      intro r
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      constructor
      · rintro ⟨t, rfl⟩
        have h0 : (AffineMap.lineMap p q t) 0 - p 0 = t * (q 0 - p 0) := by
          simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
        have h1 : (AffineMap.lineMap p q t) 1 - p 1 = t * (q 1 - p 1) := by
          simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
        dsimp only [w, u]
        rw [h0, h1]
        ring
      · intro hdet
        refine ⟨u r / u q, ?_⟩
        have h1 : (AffineMap.lineMap p q (u r / u q)) 1 = r 1 := by
          have hl1 : (AffineMap.lineMap p q (u r / u q)) 1 = p 1 + (u r / u q) * w q := by
            simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, w]; ring
          rw [hl1]
          dsimp only [w] at hdet ⊢
          field_simp [huq]
          linarith
        have h0 : (AffineMap.lineMap p q (u r / u q)) 0 = r 0 := by
          have hlu : u (AffineMap.lineMap p q (u r / u q)) = (u r / u q) * u q := by
            simp only [u, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
              PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
          rw [div_mul_cancel₀ _ huq] at hlu
          dsimp only [u] at hlu
          rw [h1] at hlu
          linarith
        ext i
        fin_cases i
        · exact h0
        · exact h1
    have hset : ((line[ℝ, p, q] : Set ℝ²) ∩ (V : Set ℝ²)) =
        ((insert p (V'.filter (fun r => w r = (Φ q).1 * u r)) : Finset ℝ²) : Set ℝ²) := by
      ext r
      simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_filter, V', Finset.mem_erase, hmem_iff]
      constructor
      · rintro ⟨hdet, hrV⟩
        by_cases hrp : r = p
        · left; exact hrp
        · right
          refine ⟨⟨hrp, hrV⟩, ?_⟩
          dsimp only [Φ]
          field_simp [huq]
          linarith
      · rintro (rfl | ⟨⟨_, hrV⟩, hwx⟩)
        · exact ⟨by dsimp only [w, u]; ring, hpV⟩
        · refine ⟨?_, hrV⟩
          dsimp only [Φ] at hwx
          field_simp [huq] at hwx
          linarith
    have hncard : ((line[ℝ, p, q] : Set ℝ²) ∩ (V : Set ℝ²)).ncard =
        (W.filter (fun z => z.1 = (Φ q).1)).card + 1 := by
      rw [hset, Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp [V']), h_vert_eq]
    rw [linesWithPointsFor]
    simp only [Set.mem_setOf_eq, hncard]
    constructor
    · intro h; omega
    · intro h3
      refine ⟨⟨p, hpV, q, (Finset.mem_erase.mp hq).2, hqp.symm, rfl⟩, by omega⟩
  -- For each L ∈ B, find unique (a, b) such that ∀ q ∈ V', q ∈ L ↔ (Φ q).2 = a * (Φ q).1 + b.
  have hex_param : ∀ L ∈ B, ∃ t : ℝ × ℝ,
      ∀ q ∈ V', q ∈ L ↔ (Φ q).2 = t.1 * (Φ q).1 + t.2 := by
    intro L hL
    have hL4 := (hB L hL).1
    have hpL : p ∉ L := (hB L hL).2.1
    rcases hL4 with ⟨⟨q1, hq1V, q2, hq2V, hq12, rfl⟩, _⟩
    have hq1V' : q1 ∈ V' := Finset.mem_erase.mpr ⟨fun h => hpL (h ▸ left_mem_affineSpan_pair ℝ _ _), hq1V⟩
    have hq2V' : q2 ∈ V' := Finset.mem_erase.mpr ⟨fun h => hpL (h ▸ right_mem_affineSpan_pair ℝ _ _), hq2V⟩
    let Δ : ℝ := u q1 * w q2 - u q2 * w q1
    have hΔ : Δ ≠ 0 := by
      intro hΔ0
      apply hpL
      have hu1 : u q1 ≠ 0 := hu_ne q1 hq1V'
      have hu2 : u q2 ≠ 0 := hu_ne q2 hq2V'
      have hne_u : u q2 - u q1 ≠ 0 := by
        intro hsub0
        have hueq : u q1 = u q2 := by linarith
        have hweq : w q1 = w q2 := by
          dsimp only [Δ] at hΔ0
          rw [hueq] at hΔ0
          have : u q2 * (w q2 - w q1) = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h
          · exact absurd h hu2
          · linarith
        apply hq12
        have hy : q1 1 = q2 1 := by dsimp only [w] at hweq; linarith
        have hx : q1 0 = q2 0 := by dsimp only [u] at hueq; rw [hy] at hueq; linarith
        ext i
        fin_cases i
        · exact hx
        · exact hy
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨-u q1 / (u q2 - u q1), ?_⟩
      have h1_lm : (AffineMap.lineMap q1 q2 (-u q1 / (u q2 - u q1))) 1 = p 1 := by
        have hl1 : (AffineMap.lineMap q1 q2 (-u q1 / (u q2 - u q1))) 1 - p 1 =
            w q1 + (-u q1 / (u q2 - u q1)) * (w q2 - w q1) := by
          simp only [w, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
            PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
        have hw0 : w q1 + (-u q1 / (u q2 - u q1)) * (w q2 - w q1) = 0 := by
          apply mul_right_cancel₀ hne_u
          rw [zero_mul]
          calc (w q1 + -u q1 / (u q2 - u q1) * (w q2 - w q1)) * (u q2 - u q1)
              = w q1 * (u q2 - u q1) - u q1 * (w q2 - w q1) := by field_simp [hne_u]; ring
            _ = -Δ := by dsimp only [Δ]; ring
            _ = 0 := by rw [hΔ0, neg_zero]
        linarith
      have h0_lm : (AffineMap.lineMap q1 q2 (-u q1 / (u q2 - u q1))) 0 = p 0 := by
        have hlu : u (AffineMap.lineMap q1 q2 (-u q1 / (u q2 - u q1))) =
            u q1 + (-u q1 / (u q2 - u q1)) * (u q2 - u q1) := by
          simp only [u, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
            PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
        have hu0 : u q1 + (-u q1 / (u q2 - u q1)) * (u q2 - u q1) = 0 := by
          field_simp [hne_u]; ring
        rw [hu0] at hlu
        dsimp only [u] at hlu
        rw [h1_lm] at hlu
        linarith
      ext i
      fin_cases i
      · exact h0_lm
      · exact h1_lm
    let a : ℝ := (u q1 - u q2) / Δ
    let b : ℝ := (w q2 - w q1) / Δ
    refine ⟨(a, b), fun q hq => ?_⟩
    have huq : u q ≠ 0 := hu_ne q hq
    have hgraph_iff : (Φ q).2 = a * (Φ q).1 + b ↔ b * u q + a * w q = 1 := by
      dsimp only [Φ]
      constructor
      · intro h; field_simp [huq] at h; linarith
      · intro h; field_simp [huq]; linarith
    rw [hgraph_iff, mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t, rfl⟩
      have hu_lm : u (AffineMap.lineMap q1 q2 t) = (1 - t) * u q1 + t * u q2 := by
        simp only [u, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        ring
      have hw_lm : w (AffineMap.lineMap q1 q2 t) = (1 - t) * w q1 + t * w q2 := by
        simp only [w, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        ring
      rw [hu_lm, hw_lm]
      apply mul_right_cancel₀ hΔ
      calc (b * ((1 - t) * u q1 + t * u q2) + a * ((1 - t) * w q1 + t * w q2)) * Δ
          = (w q2 - w q1) * ((1 - t) * u q1 + t * u q2) + (u q1 - u q2) * ((1 - t) * w q1 + t * w q2) := by
            dsimp only [a, b]; field_simp [hΔ]
        _ = 1 * Δ := by dsimp only [Δ]; ring
    · intro hlin
      let t : ℝ := (u q1 * w q - w q1 * u q) / Δ
      refine ⟨t, ?_⟩
      have h1 : (AffineMap.lineMap q1 q2 t) 1 = q 1 := by
        have hl1 : (AffineMap.lineMap q1 q2 t) 1 - p 1 = w q1 + t * (w q2 - w q1) := by
          simp only [w, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
            PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          ring
        have hlin' : (w q2 - w q1) * u q + (u q1 - u q2) * w q = Δ := by
          dsimp only [a, b] at hlin
          field_simp [hΔ] at hlin
          linarith
        have hwt : w q1 + t * (w q2 - w q1) = w q := by
          apply mul_right_cancel₀ hΔ
          calc (w q1 + t * (w q2 - w q1)) * Δ
              = w q1 * Δ + (u q1 * w q - w q1 * u q) * (w q2 - w q1) := by
                dsimp only [t]; field_simp [hΔ]
            _ = w q * Δ := by dsimp only [Δ] at hlin' ⊢; linear_combination -w q1 * hlin'
        dsimp only [w] at hwt
        linarith
      have h0 : (AffineMap.lineMap q1 q2 t) 0 = q 0 := by
        have hl0 : u (AffineMap.lineMap q1 q2 t) = u q1 + t * (u q2 - u q1) := by
          simp only [u, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
            PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          ring
        have hlin' : (w q2 - w q1) * u q + (u q1 - u q2) * w q = Δ := by
          dsimp only [a, b] at hlin
          field_simp [hΔ] at hlin
          linarith
        have hut : u q1 + t * (u q2 - u q1) = u q := by
          apply mul_right_cancel₀ hΔ
          calc (u q1 + t * (u q2 - u q1)) * Δ
              = u q1 * Δ + (u q1 * w q - w q1 * u q) * (u q2 - u q1) := by
                dsimp only [t]; field_simp [hΔ]
            _ = u q * Δ := by dsimp only [Δ] at hlin' ⊢; linear_combination -u q1 * hlin'
        rw [hut] at hl0
        dsimp only [u] at hl0
        rw [h1] at hl0
        linarith
      ext i
      fin_cases i
      · exact h0
      · exact h1
  let param : AffineSubspace ℝ ℝ² → ℝ × ℝ := fun L =>
    if h : L ∈ B then Classical.choose (hex_param L h) else (0, 0)
  have hparam_spec : ∀ L ∈ B, ∀ q ∈ V', q ∈ L ↔ (Φ q).2 = (param L).1 * (Φ q).1 + (param L).2 := by
    intro L hL
    dsimp only [param]
    rw [dif_pos hL]
    exact Classical.choose_spec (hex_param L hL)
  let T : Finset (ℝ × ℝ) := B.image param
  -- Injectivity of param on B (distinct lines in B cannot share all 4 points in V').
  have hparam_inj : Set.InjOn param (B : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 hL1 L2 hL2 heq
    have hL1_4 := (hB L1 hL1).1
    have hL2_4 := (hB L2 hL2).1
    have hpL1 : p ∉ L1 := (hB L1 hL1).2.1
    rcases hL1_4 with ⟨⟨q1, hq1V, q2, hq2V, hq12, hL1eq⟩, _⟩
    have hq1L1 : q1 ∈ L1 := hL1eq ▸ left_mem_affineSpan_pair ℝ _ _
    have hq2L1 : q2 ∈ L1 := hL1eq ▸ right_mem_affineSpan_pair ℝ _ _
    have hq1V' : q1 ∈ V' := Finset.mem_erase.mpr ⟨fun h => hpL1 (h ▸ hq1L1), hq1V⟩
    have hq2V' : q2 ∈ V' := Finset.mem_erase.mpr ⟨fun h => hpL1 (h ▸ hq2L1), hq2V⟩
    have hq1L2 : q1 ∈ L2 := by
      rw [hparam_spec L2 hL2 q1 hq1V', ← heq, ← hparam_spec L1 hL1 q1 hq1V']
      exact hq1L1
    have hq2L2 : q2 ∈ L2 := by
      rw [hparam_spec L2 hL2 q2 hq2V', ← heq, ← hparam_spec L1 hL1 q2 hq2V']
      exact hq2L1
    rcases hL2_4 with ⟨⟨a, _, b, _, _, rfl⟩, _⟩
    rw [← hL1eq]
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hq1L2 hq2L2 hq12
  have hB_le_T : B.card ≤ T.card := by
    rw [Finset.card_image_of_injOn hparam_inj]
  refine ⟨W, T, hW_card, hB_le_T, h_vert_le3, h_graph_le4, ?_⟩
  intro t ht
  rcases Finset.mem_image.mp ht with ⟨L, hL, rfl⟩
  have hL4 := (hB L hL).1
  have hpL : p ∉ L := (hB L hL).2.1
  have h2good := (hB L hL).2.2
  have hcard4 : (W.filter (fun z => z.2 = (param L).1 * z.1 + (param L).2)).card = 4 := by
    have hfilt : W.filter (fun z => z.2 = (param L).1 * z.1 + (param L).2) =
        (V'.filter (fun q => q ∈ L)).image Φ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_image, W]
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, hz⟩
        exact ⟨q, ⟨hq, (hparam_spec L hL q hq).mpr hz⟩, rfl⟩
      · rintro ⟨q, ⟨hq, hqL⟩, rfl⟩
        exact ⟨⟨q, hq, rfl⟩, (hparam_spec L hL q hq).mp hqL⟩
    rw [hfilt, Finset.card_image_of_injOn (hΦ_inj.mono (fun q hq => (Finset.mem_filter.mp hq).1))]
    have hset : ((L : Set ℝ²) ∩ (V : Set ℝ²)) = ((V'.filter (fun q => q ∈ L) : Finset ℝ²) : Set ℝ²) := by
      ext q
      simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.mem_coe, Finset.mem_filter, V', Finset.mem_erase]
      constructor
      · rintro ⟨hqL, hqV⟩
        exact ⟨⟨fun h => hpL (h ▸ hqL), hqV⟩, hqL⟩
      · rintro ⟨⟨_, hqV⟩, hqL⟩
        exact ⟨hqL, hqV⟩
    have hnc := hL4.2
    rw [hset, Set.ncard_coe_finset] at hnc
    exact hnc
  have hcard2 : 2 ≤ (W.filter (fun z => z.2 = (param L).1 * z.1 + (param L).2 ∧
      (W.filter (fun u => u.1 = z.1)).card = 3)).card := by
    have hfilt : W.filter (fun z => z.2 = (param L).1 * z.1 + (param L).2 ∧
        (W.filter (fun u => u.1 = z.1)).card = 3) =
        (V.filter (fun q => q ∈ L ∧ line[ℝ, p, q] ∈ linesWithPointsFor 4 (V : Set ℝ²))).image Φ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_image, W]
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, hzg, hz3⟩
        exact ⟨q, ⟨(Finset.mem_erase.mp hq).2, (hparam_spec L hL q hq).mpr hzg,
          (h_line_p_iff q hq).mpr hz3⟩, rfl⟩
      · rintro ⟨q, ⟨hqV, hqL, hline4⟩, rfl⟩
        have hqV' : q ∈ V' := Finset.mem_erase.mpr ⟨fun h => hpL (h ▸ hqL), hqV⟩
        exact ⟨⟨q, hqV', rfl⟩, (hparam_spec L hL q hqV').mp hqL, (h_line_p_iff q hqV').mp hline4⟩
    rw [hfilt, Finset.card_image_of_injOn (hΦ_inj.mono (fun q hq =>
      Finset.mem_erase.mpr ⟨fun (h : q = p) => hpL (h ▸ (Finset.mem_filter.mp hq).2.1),
        (Finset.mem_filter.mp hq).1⟩))]
    exact h2good
  exact ⟨hcard4, hcard2⟩
