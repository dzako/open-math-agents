import OMAReductions.R_Erdos101_erdos_101_R5_H2_R1_H2_R2

/-!
# Proof of Erdos101.erdos_101.R5.H2.R1.H2.R2.H1

Ordered 4-strip packing for dense 4-point line families using rank-based
1D quantile bucketing (`rank x = #{p ∈ U | p 0 < x}`) and pigeonhole over
ordered 4-tuples of blocks.
-/

open EuclideanGeometry SimpleGraph SimpleGraph.TripartiteFromTriangles
open OMA.R_Erdos101_erdos_101_R5
open scoped Classical

private lemma vertical_card_le_four {U : Finset ℝ²}
    (h5 : NonCollinearFor 5 (U : Set ℝ²)) (x0 : ℝ) :
    (U.filter (fun p => p 0 = x0)).card ≤ 4 := by
  by_contra hgt
  push_neg at hgt
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hgt
  have hAS : (A : Set ℝ²) ⊆ (U : Set ℝ²) := fun p hp =>
    (Finset.mem_filter.mp (hAsub hp)).1
  have hAcol : Collinear ℝ (A : Set ℝ²) := by
    let p0 : ℝ² := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x0, 0]
    let v : ℝ² := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨p0, v, fun p hp => ?_⟩
    have hx : p 0 = x0 := (Finset.mem_filter.mp (hAsub hp)).2
    refine ⟨p 1, ?_⟩
    ext i
    fin_cases i
    · simp [p0, v, hx]
    · simp [p0, v]
  have hAncard : (A : Set ℝ²).ncard = 5 := by
    rw [Set.ncard_coe_finset]
    exact hAcard
  exact h5 (A : Set ℝ²) hAS A.finite_toSet hAncard hAcol

private lemma line_eq_of_two_mem {U : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (U : Set ℝ²))
    {p q : ℝ²} (hpq : p ≠ q) (hp : p ∈ L) (hq : q ∈ L) :
    L = line[ℝ, p, q] := by
  rcases hL with ⟨⟨a, _, b, _, hab, rfl⟩, _⟩
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq).symm

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R2.H1 := by
  intro δ hδ
  let M : ℕ := Nat.ceil (4 / δ) + 4
  have hM4 : 4 ≤ M := by omega
  have hM_pos : 0 < M := by omega
  have hM_real : (4 : ℝ) / δ ≤ (M : ℝ) := by
    have h1 : 4 / δ ≤ (Nat.ceil (4 / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 / δ) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (show Nat.ceil (4 / δ) ≤ M by omega)
    linarith
  let κ : ℝ := δ / (2 * (M : ℝ) ^ 4)
  have hκ : 0 < κ := by positivity
  let N : ℕ := Nat.ceil (128 * (M : ℝ) / δ) + 1
  refine ⟨κ, hκ, N, ?_⟩
  intro U hN h5 hlines
  let n : ℕ := U.card
  have hn_pos : 0 < n := by
    have : 1 ≤ N := by omega
    omega
  have hn_ge : 128 * (M : ℝ) / δ ≤ (n : ℝ) := by
    have h1 : 128 * (M : ℝ) / δ ≤ (Nat.ceil (128 * (M : ℝ) / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (128 * (M : ℝ) / δ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show Nat.ceil (128 * (M : ℝ) / δ) ≤ n by omega)
    linarith
  -- Rank-based monotone block assignment β : ℝ → Fin M.
  let rank : ℝ → ℕ := fun x => (U.filter (fun p => p 0 < x)).card
  have hrank_mono : Monotone rank := fun x y hxy =>
    Finset.card_le_card fun _ hp =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, lt_of_lt_of_le (Finset.mem_filter.mp hp).2 hxy⟩
  have hrank_le : ∀ x : ℝ, rank x ≤ n := fun x => Finset.card_filter_le _ _
  let β : ℝ → Fin M := fun x => ⟨min (M - 1) (rank x * M / n), by omega⟩
  have hβ_mono : Monotone β := by
    intro x y hxy
    show min (M - 1) (rank x * M / n) ≤ min (M - 1) (rank y * M / n)
    exact min_le_min_left _ (Nat.div_le_div_right (Nat.mul_le_mul_right M (hrank_mono hxy)))
  -- Each block fiber F_j = {p ∈ U | β (p 0) = j} has card ≤ n / M + 4.
  have hfiber_le : ∀ j : Fin M, (U.filter (fun p => β (p 0) = j)).card ≤ n / M + 4 := by
    intro j
    let Fj := U.filter (fun p => β (p 0) = j)
    change Fj.card ≤ n / M + 4
    by_cases hne : Fj.Nonempty
    · obtain ⟨pmin, hpmin_mem, hpmin_le⟩ := Finset.exists_min_image Fj (fun p => p 0) hne
      obtain ⟨pmax, hpmax_mem, hpmax_ge⟩ := Finset.exists_max_image Fj (fun p => p 0) hne
      have hsub_union : Fj ⊆ ((U.filter (fun p => p 0 < pmax 0)) \
          (U.filter (fun p => p 0 < pmin 0))) ∪ (U.filter (fun p => p 0 = pmax 0)) := by
        intro p hp
        have hpU : p ∈ U := (Finset.mem_filter.mp hp).1
        have hle_max : p 0 ≤ pmax 0 := hpmax_ge p hp
        have hge_min : pmin 0 ≤ p 0 := hpmin_le p hp
        rcases lt_or_eq_of_le hle_max with hlt | heq
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨hpU, hlt⟩, by simp [Finset.mem_filter, not_lt.mpr hge_min]⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpU, heq⟩)
      have hle_sum : Fj.card ≤ (rank (pmax 0) - rank (pmin 0)) + 4 := by
        have h1 := Finset.card_le_card hsub_union
        have h2 := Finset.card_union_le
          ((U.filter (fun p => p 0 < pmax 0)) \ (U.filter (fun p => p 0 < pmin 0)))
          (U.filter (fun p => p 0 = pmax 0))
        have hsub_lt : U.filter (fun p => p 0 < pmin 0) ⊆ U.filter (fun p => p 0 < pmax 0) :=
          fun _ hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
            lt_of_lt_of_le (Finset.mem_filter.mp hp).2 (hpmax_ge pmin hpmin_mem)⟩
        have h3 := Finset.card_sdiff_of_subset hsub_lt
        have h4 := vertical_card_le_four h5 (pmax 0)
        dsimp only [rank]
        omega
      have hjmin : min (M - 1) (rank (pmin 0) * M / n) = j.val :=
        congrArg Fin.val (Finset.mem_filter.mp hpmin_mem).2
      have hjmax : min (M - 1) (rank (pmax 0) * M / n) = j.val :=
        congrArg Fin.val (Finset.mem_filter.mp hpmax_mem).2
      have hdiff_le : rank (pmax 0) - rank (pmin 0) ≤ n / M := by
        have hrmax_le : rank (pmax 0) ≤ n := hrank_le (pmax 0)
        have hr_le : rank (pmin 0) ≤ rank (pmax 0) := hrank_mono (hpmax_ge pmin hpmin_mem)
        by_cases hjm : j.val < M - 1
        · have hdiv_min : rank (pmin 0) * M / n = j.val := by omega
          have hdiv_max : rank (pmax 0) * M / n = j.val := by omega
          have hlow : j.val * n ≤ rank (pmin 0) * M := by
            have := Nat.div_mul_le_self (rank (pmin 0) * M) n
            rw [hdiv_min] at this
            exact this
          have hhigh : rank (pmax 0) * M < (j.val + 1) * n := by
            have := Nat.lt_div_mul_add (a := rank (pmax 0) * M) hn_pos
            rw [hdiv_max] at this
            linarith
          have hmul : (rank (pmax 0) - rank (pmin 0)) * M ≤ n := by
            rw [Nat.sub_mul]
            have hstep : (j.val + 1) * n = j.val * n + n := by ring
            exact Nat.sub_le_of_le_add (by linarith)
          exact (Nat.le_div_iff_mul_le hM_pos).mpr hmul
        · have hj_eq : j.val = M - 1 := by omega
          have hdiv_min : M - 1 ≤ rank (pmin 0) * M / n := by omega
          have hlow : (M - 1) * n ≤ rank (pmin 0) * M := by
            have h1 := Nat.mul_le_mul_right n hdiv_min
            have h2 := Nat.div_mul_le_self (rank (pmin 0) * M) n
            omega
          have hmul : (rank (pmax 0) - rank (pmin 0)) * M ≤ n := by
            rw [Nat.sub_mul]
            have h1 : rank (pmax 0) * M ≤ n * M := Nat.mul_le_mul_right M hrmax_le
            have h2 : (M - 1) * n + n = n * M := by
              have hM1 : M - 1 + 1 = M := by omega
              calc (M - 1) * n + n = (M - 1 + 1) * n := by ring
                _ = M * n := by rw [hM1]
                _ = n * M := mul_comm M n
            exact Nat.sub_le_of_le_add (by linarith)
          exact (Nat.le_div_iff_mul_le hM_pos).mpr hmul
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  -- Set up the finite set of 4-point lines F and filter out bad lines sharing a block.
  let F := (four_lines_finite U).toFinset
  have hF_mem : ∀ L, L ∈ F ↔ L ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
    fun _ => Set.Finite.mem_toFinset _
  have hF_card : (F.card : ℝ) = ((linesWithPointsFor 4 (U : Set ℝ²)).ncard : ℝ) := by
    rw [Set.ncard_eq_toFinset_card _ (four_lines_finite U)]
  let Fbad := F.filter (fun L =>
    ∃ p ∈ U, ∃ q ∈ U, p ≠ q ∧ p ∈ L ∧ q ∈ L ∧ β (p 0) = β (q 0))
  let Fgood := F \ Fbad
  -- Bound Fbad.card ≤ M * (n / M + 4) ^ 2 by charging each bad line to a same-block pair.
  have hFbad_card : Fbad.card ≤ M * (n / M + 4) ^ 2 := by
    let P_same := (U ×ˢ U).filter (fun pq => pq.1 ≠ pq.2 ∧ β (pq.1 0) = β (pq.2 0))
    have hFbad_le_P : Fbad.card ≤ P_same.card := by
      have hsub : Fbad ⊆ P_same.image (fun pq => line[ℝ, pq.1, pq.2]) := by
        intro L hL
        rcases Finset.mem_filter.mp hL with ⟨hLF, p, hpU, q, hqU, hpq, hpL, hqL, hβeq⟩
        refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hpU, hqU⟩, hpq, hβeq⟩, ?_⟩
        exact (line_eq_of_two_mem ((hF_mem L).mp hLF) hpq hpL hqL).symm
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hP_le : P_same.card ≤ ∑ j : Fin M, (U.filter (fun p => β (p 0) = j)).card ^ 2 := by
      have hsub : P_same ⊆ Finset.univ.biUnion (fun j : Fin M =>
          (U.filter (fun p => β (p 0) = j)) ×ˢ (U.filter (fun p => β (p 0) = j))) := by
        intro pq hpq
        rcases Finset.mem_filter.mp hpq with ⟨hprod, _, hβeq⟩
        rcases Finset.mem_product.mp hprod with ⟨hpU, hqU⟩
        exact Finset.mem_biUnion.mpr ⟨β (pq.1 0), Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hpU, rfl⟩,
            Finset.mem_filter.mpr ⟨hqU, hβeq.symm⟩⟩⟩
      calc P_same.card
          ≤ (Finset.univ.biUnion (fun j : Fin M =>
              (U.filter (fun p => β (p 0) = j)) ×ˢ (U.filter (fun p => β (p 0) = j)))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ j : Fin M, ((U.filter (fun p => β (p 0) = j)) ×ˢ
              (U.filter (fun p => β (p 0) = j))).card := Finset.card_biUnion_le
        _ = ∑ j : Fin M, (U.filter (fun p => β (p 0) = j)).card ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.card_product, sq]
    calc Fbad.card
        ≤ P_same.card := hFbad_le_P
      _ ≤ ∑ j : Fin M, (U.filter (fun p => β (p 0) = j)).card ^ 2 := hP_le
      _ ≤ ∑ _j : Fin M, (n / M + 4) ^ 2 :=
          Finset.sum_le_sum fun j _ => Nat.pow_le_pow_left (hfiber_le j) 2
      _ = M * (n / M + 4) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  -- Show (Fgood.card : ℝ) ≥ (δ / 2) * n ^ 2.
  have hFgood_ge : δ / 2 * (n : ℝ) ^ 2 ≤ (Fgood.card : ℝ) := by
    have hFbad_real : (Fbad.card : ℝ) ≤ δ / 2 * (n : ℝ) ^ 2 := by
      have hcast : (Fbad.card : ℝ) ≤ (M : ℝ) * (((n / M : ℕ) : ℝ) + 4) ^ 2 := by
        exact_mod_cast hFbad_card
      have hdiv_le : ((n / M : ℕ) : ℝ) ≤ (n : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (M : ℝ))]
        exact_mod_cast Nat.div_mul_le_self n M
      have hsq : (((n / M : ℕ) : ℝ) + 4) ^ 2 ≤ ((n : ℝ) / (M : ℝ) + 4) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ ((n / M : ℕ) : ℝ) by positivity]
      have h1 : (Fbad.card : ℝ) ≤ (M : ℝ) * ((n : ℝ) / (M : ℝ) + 4) ^ 2 :=
        hcast.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
      have hM_ne : (M : ℝ) ≠ 0 := by positivity
      have hexpand : (M : ℝ) * ((n : ℝ) / (M : ℝ) + 4) ^ 2 =
          (n : ℝ) ^ 2 / (M : ℝ) + 8 * (n : ℝ) + 16 * (M : ℝ) := by
        field_simp [hM_ne]
        ring
      rw [hexpand] at h1
      have ht1 : (n : ℝ) ^ 2 / (M : ℝ) ≤ δ / 4 * (n : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (M : ℝ))]
        have hM4' : 4 ≤ (M : ℝ) * δ := (div_le_iff₀ hδ).mp hM_real
        nlinarith [sq_nonneg (n : ℝ)]
      have hδn : 128 * (M : ℝ) ≤ (n : ℝ) * δ := (div_le_iff₀ hδ).mp hn_ge
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
      have ht2 : 8 * (n : ℝ) ≤ δ / 8 * (n : ℝ) ^ 2 := by nlinarith
      have ht3 : 16 * (M : ℝ) ≤ δ / 8 * (n : ℝ) ^ 2 := by nlinarith
      linarith
    have hsub : Fbad ⊆ F := Finset.filter_subset _ _
    have hcard_sdiff : Fgood.card = F.card - Fbad.card := Finset.card_sdiff_of_subset hsub
    have hcard_le : Fbad.card ≤ F.card := Finset.card_le_card hsub
    have hR : (Fgood.card : ℝ) = (F.card : ℝ) - (Fbad.card : ℝ) := by
      rw [hcard_sdiff, Nat.cast_sub hcard_le]
    rw [hR, hF_card]
    linarith
  -- Every line L ∈ Fgood has 4 points in U with 4 strictly increasing blocks b0 < b1 < b2 < b3.
  let Q : Finset (Fin M × Fin M × Fin M × Fin M) :=
    Finset.univ.filter (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2)
  let Ft : (Fin M × Fin M × Fin M × Fin M) → Finset (AffineSubspace ℝ ℝ²) := fun t =>
    Fgood.filter (fun L =>
      (∃ p ∈ U, p ∈ L ∧ β (p 0) = t.1) ∧
      (∃ p ∈ U, p ∈ L ∧ β (p 0) = t.2.1) ∧
      (∃ p ∈ U, p ∈ L ∧ β (p 0) = t.2.2.1) ∧
      (∃ p ∈ U, p ∈ L ∧ β (p 0) = t.2.2.2))
  have hcover : Fgood ⊆ Q.biUnion Ft := by
    intro L hL
    have hLF : L ∈ F := (Finset.mem_sdiff.mp hL).1
    have hnotbad : L ∉ Fbad := (Finset.mem_sdiff.mp hL).2
    have h4pts : (U.filter (fun p => p ∈ L)).card = 4 :=
      four_points ((hF_mem L).mp hLF)
    have hinj : Set.InjOn (fun p : ℝ² => β (p 0)) (U.filter (fun p => p ∈ L)) := by
      intro p hp q hq hβeq
      by_contra hpq
      apply hnotbad
      exact Finset.mem_filter.mpr ⟨hLF, p, (Finset.mem_filter.mp hp).1,
        q, (Finset.mem_filter.mp hq).1, hpq, (Finset.mem_filter.mp hp).2,
        (Finset.mem_filter.mp hq).2, hβeq⟩
    let Bset : Finset (Fin M) := (U.filter (fun p => p ∈ L)).image (fun p => β (p 0))
    have hBcard : Bset.card = 4 := by
      rw [Finset.card_image_of_injOn hinj, h4pts]
    let emb : Fin 4 ↪o Fin M := Bset.orderEmbOfFin hBcard
    let t : Fin M × Fin M × Fin M × Fin M := (emb 0, emb 1, emb 2, emb 3)
    have htQ : t ∈ Q := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · exact emb.strictMono (by decide)
      · exact emb.strictMono (by decide)
      · exact emb.strictMono (by decide)
    have hmem_B : ∀ k : Fin 4, ∃ p ∈ U, p ∈ L ∧ β (p 0) = emb k := by
      intro k
      have hk : emb k ∈ Bset := Finset.orderEmbOfFin_mem Bset hBcard k
      rcases Finset.mem_image.mp hk with ⟨p, hp, hpeq⟩
      exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2, hpeq⟩
    exact Finset.mem_biUnion.mpr ⟨t, htQ, Finset.mem_filter.mpr
      ⟨hL, hmem_B 0, hmem_B 1, hmem_B 2, hmem_B 3⟩⟩
  -- Pigeonhole over t ∈ Q.
  have hQ_card_le : Q.card ≤ M ^ 4 := by
    calc Q.card ≤ (Finset.univ : Finset (Fin M × Fin M × Fin M × Fin M)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = M ^ 4 := by
          simp [Fintype.card_prod]
          ring
  have hex_t : ∃ t ∈ Q, κ * (n : ℝ) ^ 2 ≤ ((Ft t).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_le : (Fgood.card : ℝ) ≤ ∑ t ∈ Q, ((Ft t).card : ℝ) := by
      have h1 : Fgood.card ≤ ∑ t ∈ Q, (Ft t).card :=
        (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      exact_mod_cast h1
    by_cases hQne : Q.Nonempty
    · have hstrict : ∑ t ∈ Q, ((Ft t).card : ℝ) < ∑ _t ∈ Q, (κ * (n : ℝ) ^ 2) :=
        Finset.sum_lt_sum_of_nonempty hQne hall
      rw [Finset.sum_const, nsmul_eq_mul] at hstrict
      have hQleR : (Q.card : ℝ) ≤ (M : ℝ) ^ 4 := by exact_mod_cast hQ_card_le
      have hprod_le : (Q.card : ℝ) * (κ * (n : ℝ) ^ 2) ≤ δ / 2 * (n : ℝ) ^ 2 := by
        have hκeq : (M : ℝ) ^ 4 * (κ * (n : ℝ) ^ 2) = δ / 2 * (n : ℝ) ^ 2 := by
          dsimp only [κ]
          have hM4ne : (M : ℝ) ^ 4 ≠ 0 := by positivity
          field_simp [hM4ne]
        nlinarith [show 0 ≤ κ * (n : ℝ) ^ 2 by positivity]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hQne] at hsum_le
      simp only [Finset.sum_empty] at hsum_le
      have hpos : 0 < δ / 2 * (n : ℝ) ^ 2 := by positivity
      linarith
  obtain ⟨⟨b0, b1, b2, b3⟩, htQ, hFt_ge⟩ := hex_t
  rcases (Finset.mem_filter.mp htQ).2 with ⟨hb01, hb12, hb23⟩
  -- Merge blocks into a monotone 4-colouring χ : ℝ → Fin 4.
  let merge : Fin M → Fin 4 := fun b =>
    if b ≤ b0 then 0 else if b ≤ b1 then 1 else if b ≤ b2 then 2 else 3
  have hmerge_mono : Monotone merge := by
    intro x y hxy
    dsimp only [merge]
    split_ifs <;> first | exact le_rfl | decide | omega
  have hmb0 : merge b0 = 0 := by simp [merge]
  have hmb1 : merge b1 = 1 := by simp [merge, not_le.mpr hb01]
  have hmb2 : merge b2 = 2 := by
    simp [merge, not_le.mpr (lt_trans hb01 hb12), not_le.mpr hb12]
  have hmb3 : merge b3 = 3 := by
    simp [merge, not_le.mpr (lt_trans (lt_trans hb01 hb12) hb23),
      not_le.mpr (lt_trans hb12 hb23), not_le.mpr hb23]
  let χ : ℝ → Fin 4 := fun x => merge (β x)
  have hχ_mono : Monotone χ := hmerge_mono.comp hβ_mono
  -- For each L ∈ Ft (b0, b1, b2, b3), extract its unique points in blocks b0, b1, b2.
  let pick : AffineSubspace ℝ ℝ² → Fin M → U := fun L b =>
    if h : ∃ p : U, p.val ∈ L ∧ β (p.val 0) = b then Classical.choose h
    else ⟨(Finset.card_pos.mp hn_pos).choose, (Finset.card_pos.mp hn_pos).choose_spec⟩
  have hpick_spec : ∀ L ∈ Ft (b0, b1, b2, b3), ∀ b ∈ ({b0, b1, b2, b3} : Finset (Fin M)),
      (pick L b).val ∈ L ∧ β ((pick L b).val 0) = b := by
    intro L hL b hb
    rcases (Finset.mem_filter.mp hL).2 with ⟨h0, h1, h2, h3⟩
    have hex : ∃ p : U, p.val ∈ L ∧ β (p.val 0) = b := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · rcases h0 with ⟨p, hpU, hpL, hpb⟩; exact ⟨⟨p, hpU⟩, hpL, hpb⟩
      · rcases h1 with ⟨p, hpU, hpL, hpb⟩; exact ⟨⟨p, hpU⟩, hpL, hpb⟩
      · rcases h2 with ⟨p, hpU, hpL, hpb⟩; exact ⟨⟨p, hpU⟩, hpL, hpb⟩
      · rcases h3 with ⟨p, hpU, hpL, hpb⟩; exact ⟨⟨p, hpU⟩, hpL, hpb⟩
    dsimp only [pick]
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  let triOf : AffineSubspace ℝ ℝ² → U × U × U := fun L =>
    (pick L b0, pick L b1, pick L b2)
  let T : Finset (U × U × U) := (Ft (b0, b1, b2, b3)).image triOf
  -- Uniqueness of point per block on any line in Fgood.
  have huniq_pt : ∀ L ∈ Fgood, ∀ p q : U, p.val ∈ L → q.val ∈ L → β (p.val 0) = β (q.val 0) → p = q := by
    intro L hL p q hpL hqL hβeq
    apply Subtype.ext
    by_contra hpq
    exact (Finset.mem_sdiff.mp hL).2 (Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp hL).1, p.val, p.property, q.val, q.property, hpq, hpL, hqL, hβeq⟩)
  -- Injectivity of triOf on Ft (b0, b1, b2, b3).
  have htri_inj : Set.InjOn triOf (Ft (b0, b1, b2, b3)) := by
    intro L1 hL1 L2 hL2 heq
    have h10 := hpick_spec L1 hL1 b0 (by simp)
    have h11 := hpick_spec L1 hL1 b1 (by simp)
    have h20 := hpick_spec L2 hL2 b0 (by simp)
    have h21 := hpick_spec L2 hL2 b1 (by simp)
    have ha : pick L1 b0 = pick L2 b0 := (Prod.mk.inj heq).1
    have hb : pick L1 b1 = pick L2 b1 := (Prod.mk.inj (Prod.mk.inj heq).2).1
    have hne : (pick L1 b0).val ≠ (pick L1 b1).val := by
      intro h
      have hβ : b0 = b1 := by rw [← h10.2, h, h11.2]
      exact ne_of_lt hb01 hβ
    have hL1F : L1 ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
      (hF_mem L1).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hL1).1).1
    have hL2F : L2 ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
      (hF_mem L2).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hL2).1).1
    rw [line_eq_of_two_mem hL1F hne h10.1 h11.1,
      line_eq_of_two_mem hL2F hne (ha ▸ h20.1) (hb ▸ h21.1)]
  have hT_card : κ * (n : ℝ) ^ 2 ≤ (T.card : ℝ) := by
    rw [Finset.card_image_of_injOn htri_inj]
    exact hFt_ge
  -- ExplicitDisjoint T.
  have hdisj : ExplicitDisjoint T := by
    refine ⟨?_, ?_, ?_⟩
    · intro a b c a' habc ha'bc
      rcases Finset.mem_image.mp habc with ⟨L1, hL1, h1eq⟩
      rcases Finset.mem_image.mp ha'bc with ⟨L2, hL2, h2eq⟩
      have hb1_eq : pick L1 b1 = b := (Prod.mk.inj (Prod.mk.inj h1eq).2).1
      have hc1_eq : pick L1 b2 = c := (Prod.mk.inj (Prod.mk.inj h1eq).2).2
      have hb2_eq : pick L2 b1 = b := (Prod.mk.inj (Prod.mk.inj h2eq).2).1
      have hc2_eq : pick L2 b2 = c := (Prod.mk.inj (Prod.mk.inj h2eq).2).2
      have ha1_eq : pick L1 b0 = a := (Prod.mk.inj h1eq).1
      have ha2_eq : pick L2 b0 = a' := (Prod.mk.inj h2eq).1
      have h11 := hpick_spec L1 hL1 b1 (by simp)
      have h12 := hpick_spec L1 hL1 b2 (by simp)
      have h21 := hpick_spec L2 hL2 b1 (by simp)
      have h22 := hpick_spec L2 hL2 b2 (by simp)
      have hne : b.val ≠ c.val := by
        intro h
        have : b1 = b2 := by rw [← h11.2, hb1_eq, h, ← hc1_eq, h12.2]
        exact ne_of_lt hb12 this
      have hL1F : L1 ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
        (hF_mem L1).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hL1).1).1
      have hL2F : L2 ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
        (hF_mem L2).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hL2).1).1
      have hLeq : L1 = L2 := by
        rw [line_eq_of_two_mem hL1F hne (hb1_eq ▸ h11.1) (hc1_eq ▸ h12.1),
          line_eq_of_two_mem hL2F hne (hb2_eq ▸ h21.1) (hc2_eq ▸ h22.1)]
      rw [← ha1_eq, ← ha2_eq, hLeq]
    · intro a b c b' habc hab'c
      rcases Finset.mem_image.mp habc with ⟨L1, hL1, h1eq⟩
      rcases Finset.mem_image.mp hab'c with ⟨L2, hL2, h2eq⟩
      have ha1_eq : pick L1 b0 = a := (Prod.mk.inj h1eq).1
      have hc1_eq : pick L1 b2 = c := (Prod.mk.inj (Prod.mk.inj h1eq).2).2
      have ha2_eq : pick L2 b0 = a := (Prod.mk.inj h2eq).1
      have hc2_eq : pick L2 b2 = c := (Prod.mk.inj (Prod.mk.inj h2eq).2).2
      have hb1_eq : pick L1 b1 = b := (Prod.mk.inj (Prod.mk.inj h1eq).2).1
      have hb2_eq : pick L2 b1 = b' := (Prod.mk.inj (Prod.mk.inj h2eq).2).1
      have h10 := hpick_spec L1 hL1 b0 (by simp)
      have h12 := hpick_spec L1 hL1 b2 (by simp)
      have h20 := hpick_spec L2 hL2 b0 (by simp)
      have h22 := hpick_spec L2 hL2 b2 (by simp)
      have hne : a.val ≠ c.val := by
        intro h
        have : b0 = b2 := by rw [← h10.2, ha1_eq, h, ← hc1_eq, h12.2]
        exact ne_of_lt (lt_trans hb01 hb12) this
      have hL1F : L1 ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
        (hF_mem L1).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hL1).1).1
      have hL2F : L2 ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
        (hF_mem L2).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hL2).1).1
      have hLeq : L1 = L2 := by
        rw [line_eq_of_two_mem hL1F hne (ha1_eq ▸ h10.1) (hc1_eq ▸ h12.1),
          line_eq_of_two_mem hL2F hne (ha2_eq ▸ h20.1) (hc2_eq ▸ h22.1)]
      rw [← hb1_eq, ← hb2_eq, hLeq]
    · intro a b c c' habc habc'
      rcases Finset.mem_image.mp habc with ⟨L1, hL1, h1eq⟩
      rcases Finset.mem_image.mp habc' with ⟨L2, hL2, h2eq⟩
      have ha1_eq : pick L1 b0 = a := (Prod.mk.inj h1eq).1
      have hb1_eq : pick L1 b1 = b := (Prod.mk.inj (Prod.mk.inj h1eq).2).1
      have ha2_eq : pick L2 b0 = a := (Prod.mk.inj h2eq).1
      have hb2_eq : pick L2 b1 = b := (Prod.mk.inj (Prod.mk.inj h2eq).2).1
      have hc1_eq : pick L1 b2 = c := (Prod.mk.inj (Prod.mk.inj h1eq).2).2
      have hc2_eq : pick L2 b2 = c' := (Prod.mk.inj (Prod.mk.inj h2eq).2).2
      have h10 := hpick_spec L1 hL1 b0 (by simp)
      have h11 := hpick_spec L1 hL1 b1 (by simp)
      have h20 := hpick_spec L2 hL2 b0 (by simp)
      have h21 := hpick_spec L2 hL2 b1 (by simp)
      have hne : a.val ≠ b.val := by
        intro h
        have : b0 = b1 := by rw [← h10.2, ha1_eq, h, ← hb1_eq, h11.2]
        exact ne_of_lt hb01 this
      have hL1F : L1 ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
        (hF_mem L1).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hL1).1).1
      have hL2F : L2 ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
        (hF_mem L2).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hL2).1).1
      have hLeq : L1 = L2 := by
        rw [line_eq_of_two_mem hL1F hne (ha1_eq ▸ h10.1) (hb1_eq ▸ h11.1),
          line_eq_of_two_mem hL2F hne (ha2_eq ▸ h20.1) (hb2_eq ▸ h21.1)]
      rw [← hc1_eq, ← hc2_eq, hLeq]
  refine ⟨χ, hχ_mono, T, hT_card, hdisj, ?_⟩
  intro a b c habc
  rcases Finset.mem_image.mp habc with ⟨L, hL, hLeq⟩
  have ha_eq : pick L b0 = a := (Prod.mk.inj hLeq).1
  have hb_eq : pick L b1 = b := (Prod.mk.inj (Prod.mk.inj hLeq).2).1
  have hc_eq : pick L b2 = c := (Prod.mk.inj (Prod.mk.inj hLeq).2).2
  have h0 := hpick_spec L hL b0 (by simp)
  have h1 := hpick_spec L hL b1 (by simp)
  have h2 := hpick_spec L hL b2 (by simp)
  have h3 := hpick_spec L hL b3 (by simp)
  refine ⟨by simp only [χ, ← ha_eq, h0.2, hmb0],
    by simp only [χ, ← hb_eq, h1.2, hmb1],
    by simp only [χ, ← hc_eq, h2.2, hmb2],
    L, (hF_mem L).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hL).1).1,
    ha_eq ▸ h0.1, hb_eq ▸ h1.1, hc_eq ▸ h2.1, ?_⟩
  intro i
  fin_cases i
  · exact ⟨pick L b0, by simp only [χ, h0.2, hmb0]; rfl, h0.1⟩
  · exact ⟨pick L b1, by simp only [χ, h1.2, hmb1]; rfl, h1.1⟩
  · exact ⟨pick L b2, by simp only [χ, h2.2, hmb2]; rfl, h2.1⟩
  · exact ⟨pick L b3, by simp only [χ, h3.2, hmb3]; rfl, h3.1⟩
