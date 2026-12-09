import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3_H2_R3

/-!
# Proof of Erdos101.erdos_101.R4.H2.R3.H2.R3.H1

Three common cuts in a dense ordered 4-tuple relation: rank-bucket `V` into `B`
blocks via `β(r) = min (B - 1) (rank r * B / n)`. Within every block `Fj`, the
strictly non-maximal elements `Lj = {v ∈ Fj | x v < max_{Fj} x}` satisfy
`|Lj| ≤ n / B`, so the total number of strictly increasing same-block pairs
`(a, b)` is `≤ ∑_j |Lj| * |Fj| ≤ (n / B) * ∑_j |Fj| = (n / B) * n ≤ n^2 / B`.
Charging each bad quadruple to one of its three injective adjacent projections
leaves at least `(ε / 2) * n^2` quadruples, and pigeonhole over ordered 4-tuples
of blocks yields the three strict cuts `s < t < u`.
-/

open EuclideanGeometry
open scoped Classical

set_option maxHeartbeats 400000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R3.H1 := by
  intro ε hε
  obtain ⟨B, hB_eq⟩ : ∃ B : ℕ, B = Nat.ceil (6 / ε) + 4 := ⟨_, rfl⟩
  have hB_pos : 0 < B := by omega
  have hB_real : (6 : ℝ) / ε ≤ (B : ℝ) := by
    have h1 : 6 / ε ≤ (Nat.ceil (6 / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (6 / ε) : ℝ) ≤ (B : ℝ) := by
      exact_mod_cast (show Nat.ceil (6 / ε) ≤ B by omega)
    linarith
  let δ : ℝ := ε / (2 * (B : ℝ) ^ 4)
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, 1, ?_⟩
  intro α V x Q hN hQdense hQmem hinj1 hinj2 hinj3
  let n : ℕ := V.card
  have hn_pos : 0 < n := by omega
  -- Rank-based monotone block assignment β : ℝ → Fin B.
  let rank : ℝ → ℕ := fun r => (V.filter (fun v => x v < r)).card
  have hrank_mono : Monotone rank := fun r1 r2 hr =>
    Finset.card_le_card fun _ hv =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, lt_of_lt_of_le (Finset.mem_filter.mp hv).2 hr⟩
  have hrank_le : ∀ r : ℝ, rank r ≤ n := fun r => Finset.card_filter_le _ _
  let β : ℝ → Fin B := fun r => ⟨min (B - 1) (rank r * B / n), by omega⟩
  have hβ_mono : Monotone β := by
    intro r1 r2 hr
    show min (B - 1) (rank r1 * B / n) ≤ min (B - 1) (rank r2 * B / n)
    exact min_le_min_left _ (Nat.div_le_div_right (Nat.mul_le_mul_right B (hrank_mono hr)))
  -- Bound the number of strictly increasing same-block pairs P_same by (n / B) * n.
  let P_same : Finset (α × α) :=
    (V ×ˢ V).filter (fun ab => x ab.1 < x ab.2 ∧ β (x ab.1) = β (x ab.2))
  have hP_same_card : P_same.card ≤ (n / B) * n := by
    let Fj : Fin B → Finset α := fun j => V.filter (fun v => β (x v) = j)
    let Pj : Fin B → Finset (α × α) := fun j =>
      (Fj j ×ˢ Fj j).filter (fun ab => x ab.1 < x ab.2)
    have hP_sub : P_same ⊆ Finset.univ.biUnion Pj := by
      intro ab hab
      rcases Finset.mem_filter.mp hab with ⟨hprod, hlt, hβeq⟩
      rcases Finset.mem_product.mp hprod with ⟨ha, hb⟩
      exact Finset.mem_biUnion.mpr ⟨β (x ab.1), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨ha, rfl⟩, Finset.mem_filter.mpr ⟨hb, hβeq.symm⟩⟩, hlt⟩⟩
    have hPj_le : ∀ j : Fin B, (Pj j).card ≤ (n / B) * (Fj j).card := by
      intro j
      by_cases hne : (Fj j).Nonempty
      · obtain ⟨vmin, hvmin_mem, hvmin_le⟩ := Finset.exists_min_image (Fj j) x hne
        obtain ⟨vmax, hvmax_mem, hvmax_ge⟩ := Finset.exists_max_image (Fj j) x hne
        let Lj := (Fj j).filter (fun v => x v < x vmax)
        have hPj_sub : Pj j ⊆ Lj ×ˢ Fj j := by
          intro ab hab
          rcases Finset.mem_filter.mp hab with ⟨hprod, hlt⟩
          rcases Finset.mem_product.mp hprod with ⟨ha, hb⟩
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ha, lt_of_lt_of_le hlt (hvmax_ge ab.2 hb)⟩, hb⟩
        have hLj_sub : Lj ⊆ (V.filter (fun v => x v < x vmax)) \ (V.filter (fun v => x v < x vmin)) := by
          intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hvFj, hlt⟩
          have hvV : v ∈ V := (Finset.mem_filter.mp hvFj).1
          have hge : x vmin ≤ x v := hvmin_le v hvFj
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hvV, hlt⟩,
            by simp [Finset.mem_filter, not_lt.mpr hge]⟩
        have hsub_lt : V.filter (fun v => x v < x vmin) ⊆ V.filter (fun v => x v < x vmax) :=
          fun _ hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,
            lt_of_lt_of_le (Finset.mem_filter.mp hv).2 (hvmax_ge vmin hvmin_mem)⟩
        have hLj_le_diff : Lj.card ≤ rank (x vmax) - rank (x vmin) := by
          have h1 := Finset.card_le_card hLj_sub
          rw [Finset.card_sdiff_of_subset hsub_lt] at h1
          exact h1
        have hjmin : min (B - 1) (rank (x vmin) * B / n) = j.val :=
          congrArg Fin.val (Finset.mem_filter.mp hvmin_mem).2
        have hjmax : min (B - 1) (rank (x vmax) * B / n) = j.val :=
          congrArg Fin.val (Finset.mem_filter.mp hvmax_mem).2
        have hdiff_le : rank (x vmax) - rank (x vmin) ≤ n / B := by
          have hrmax_le : rank (x vmax) ≤ n := hrank_le (x vmax)
          have hr_le : rank (x vmin) ≤ rank (x vmax) := hrank_mono (hvmax_ge vmin hvmin_mem)
          by_cases hjm : j.val < B - 1
          · have hdiv_min : rank (x vmin) * B / n = j.val := by omega
            have hdiv_max : rank (x vmax) * B / n = j.val := by omega
            have hlow : j.val * n ≤ rank (x vmin) * B := by
              have := Nat.div_mul_le_self (rank (x vmin) * B) n
              rw [hdiv_min] at this; exact this
            have hhigh : rank (x vmax) * B < (j.val + 1) * n := by
              have := Nat.lt_div_mul_add (a := rank (x vmax) * B) hn_pos
              rw [hdiv_max] at this; linarith
            have hmul : (rank (x vmax) - rank (x vmin)) * B ≤ n := by
              rw [Nat.sub_mul]
              have hstep : (j.val + 1) * n = j.val * n + n := by ring
              exact Nat.sub_le_of_le_add (by linarith)
            exact (Nat.le_div_iff_mul_le hB_pos).mpr hmul
          · have hj_eq : j.val = B - 1 := by omega
            have hdiv_min : B - 1 ≤ rank (x vmin) * B / n := by omega
            have hlow : (B - 1) * n ≤ rank (x vmin) * B := by
              have h1 := Nat.mul_le_mul_right n hdiv_min
              have h2 := Nat.div_mul_le_self (rank (x vmin) * B) n
              omega
            have hmul : (rank (x vmax) - rank (x vmin)) * B ≤ n := by
              rw [Nat.sub_mul]
              have h1 : rank (x vmax) * B ≤ n * B := Nat.mul_le_mul_right B hrmax_le
              have h2 : (B - 1) * n + n = n * B := by
                have hB1 : B - 1 + 1 = B := by omega
                calc (B - 1) * n + n = (B - 1 + 1) * n := by ring
                  _ = B * n := by rw [hB1]
                  _ = n * B := mul_comm B n
              exact Nat.sub_le_of_le_add (by linarith)
            exact (Nat.le_div_iff_mul_le hB_pos).mpr hmul
        calc (Pj j).card ≤ (Lj ×ˢ Fj j).card := Finset.card_le_card hPj_sub
          _ = Lj.card * (Fj j).card := Finset.card_product _ _
          _ ≤ (n / B) * (Fj j).card := Nat.mul_le_mul_right _ (hLj_le_diff.trans hdiff_le)
      · have hemp : Fj j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        simp [Pj, hemp]
    have hsum_Fj : ∑ j : Fin B, (Fj j).card = n := by
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin B)) Fj := by
        intro i _ j _ hij
        refine Finset.disjoint_left.mpr fun v hvi hvj => hij ?_
        rw [← (Finset.mem_filter.mp hvi).2, (Finset.mem_filter.mp hvj).2]
      rw [← Finset.card_biUnion hdisj]
      congr 1
      ext v
      simp [Fj]
    calc P_same.card
        ≤ (Finset.univ.biUnion Pj).card := Finset.card_le_card hP_sub
      _ ≤ ∑ j : Fin B, (Pj j).card := Finset.card_biUnion_le
      _ ≤ ∑ j : Fin B, (n / B) * (Fj j).card := Finset.sum_le_sum fun j _ => hPj_le j
      _ = (n / B) * ∑ j : Fin B, (Fj j).card := (Finset.mul_sum _ _ _).symm
      _ = (n / B) * n := by rw [hsum_Fj]
  -- Split Qbad into the 3 adjacent same-block sets, each bounded by P_same.card.
  let Qbad1 := Q.filter (fun q => β (x q.1) = β (x q.2.1))
  let Qbad2 := Q.filter (fun q => β (x q.2.1) = β (x q.2.2.1))
  let Qbad3 := Q.filter (fun q => β (x q.2.2.1) = β (x q.2.2.2))
  let Qbad := Qbad1 ∪ Qbad2 ∪ Qbad3
  let Qgood := Q \ Qbad
  have hQbad1_le : Qbad1.card ≤ P_same.card := by
    have hinj : Set.InjOn (fun q : α × α × α × α => (q.1, q.2.1)) (Qbad1 : Set _) :=
      hinj1.mono (Finset.filter_subset _ _)
    rw [← Finset.card_image_of_injOn hinj]
    refine Finset.card_le_card (Finset.image_subset_iff.mpr fun q hq => ?_)
    rcases Finset.mem_filter.mp hq with ⟨hqQ, hβeq⟩
    have hm := hQmem q hqQ
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm.1, hm.2.1⟩, hm.2.2.2.2.1, hβeq⟩
  have hQbad2_le : Qbad2.card ≤ P_same.card := by
    have hinj : Set.InjOn (fun q : α × α × α × α => (q.2.1, q.2.2.1)) (Qbad2 : Set _) :=
      hinj2.mono (Finset.filter_subset _ _)
    rw [← Finset.card_image_of_injOn hinj]
    refine Finset.card_le_card (Finset.image_subset_iff.mpr fun q hq => ?_)
    rcases Finset.mem_filter.mp hq with ⟨hqQ, hβeq⟩
    have hm := hQmem q hqQ
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm.2.1, hm.2.2.1⟩, hm.2.2.2.2.2.1, hβeq⟩
  have hQbad3_le : Qbad3.card ≤ P_same.card := by
    have hinj : Set.InjOn (fun q : α × α × α × α => (q.2.2.1, q.2.2.2)) (Qbad3 : Set _) :=
      hinj3.mono (Finset.filter_subset _ _)
    rw [← Finset.card_image_of_injOn hinj]
    refine Finset.card_le_card (Finset.image_subset_iff.mpr fun q hq => ?_)
    rcases Finset.mem_filter.mp hq with ⟨hqQ, hβeq⟩
    have hm := hQmem q hqQ
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm.2.2.1, hm.2.2.2.1⟩, hm.2.2.2.2.2.2, hβeq⟩
  have hQbad_le : Qbad.card ≤ 3 * ((n / B) * n) := by
    have h1 := Finset.card_union_le (Qbad1 ∪ Qbad2) Qbad3
    have h2 := Finset.card_union_le Qbad1 Qbad2
    dsimp only [Qbad]
    omega
  have hQgood_ge : ε / 2 * (n : ℝ) ^ 2 ≤ (Qgood.card : ℝ) := by
    have hQbad_real : (Qbad.card : ℝ) ≤ ε / 2 * (n : ℝ) ^ 2 := by
      have hcast : (Qbad.card : ℝ) ≤ 3 * (((n / B : ℕ) : ℝ) * (n : ℝ)) := by exact_mod_cast hQbad_le
      have hdiv_le : ((n / B : ℕ) : ℝ) ≤ (n : ℝ) / (B : ℝ) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (B : ℝ))]
        exact_mod_cast Nat.div_mul_le_self n B
      have h1 : (Qbad.card : ℝ) ≤ 3 * ((n : ℝ) / (B : ℝ) * (n : ℝ)) := by
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
      have hB6 : 6 ≤ (B : ℝ) * ε := (div_le_iff₀ hε).mp hB_real
      have h2 : 3 * ((n : ℝ) / (B : ℝ) * (n : ℝ)) ≤ ε / 2 * (n : ℝ) ^ 2 := by
        have hBposR : (0 : ℝ) < (B : ℝ) := by positivity
        have heq : 3 * ((n : ℝ) / (B : ℝ) * (n : ℝ)) = 3 * (n : ℝ) ^ 2 / (B : ℝ) := by ring
        rw [heq, div_le_iff₀ hBposR]
        nlinarith [sq_nonneg (n : ℝ)]
      linarith
    have hsub : Qbad ⊆ Q :=
      Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (Finset.filter_subset _ _)
    have hcard_sdiff : Qgood.card = Q.card - Qbad.card := Finset.card_sdiff_of_subset hsub
    have hcard_le : Qbad.card ≤ Q.card := Finset.card_le_card hsub
    have hR : (Qgood.card : ℝ) = (Q.card : ℝ) - (Qbad.card : ℝ) := by
      rw [hcard_sdiff, Nat.cast_sub hcard_le]
    linarith
  -- Pigeonhole over ordered 4-tuples of blocks (b0 < b1 < b2 < b3).
  let Tuples : Finset (Fin B × Fin B × Fin B × Fin B) :=
    Finset.univ.filter (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2)
  let Qt : (Fin B × Fin B × Fin B × Fin B) → Finset (α × α × α × α) := fun t =>
    Qgood.filter (fun q =>
      β (x q.1) = t.1 ∧ β (x q.2.1) = t.2.1 ∧ β (x q.2.2.1) = t.2.2.1 ∧ β (x q.2.2.2) = t.2.2.2)
  have hcover : Qgood ⊆ Tuples.biUnion Qt := by
    intro q hq
    have hqQ : q ∈ Q := (Finset.mem_sdiff.mp hq).1
    have hnotbad : q ∉ Qbad := (Finset.mem_sdiff.mp hq).2
    have hm := hQmem q hqQ
    have hle1 : β (x q.1) ≤ β (x q.2.1) := hβ_mono (le_of_lt hm.2.2.2.2.1)
    have hle2 : β (x q.2.1) ≤ β (x q.2.2.1) := hβ_mono (le_of_lt hm.2.2.2.2.2.1)
    have hle3 : β (x q.2.2.1) ≤ β (x q.2.2.2) := hβ_mono (le_of_lt hm.2.2.2.2.2.2)
    have hne1 : β (x q.1) ≠ β (x q.2.1) := fun h =>
      hnotbad (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqQ, h⟩)))
    have hne2 : β (x q.2.1) ≠ β (x q.2.2.1) := fun h =>
      hnotbad (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqQ, h⟩)))
    have hne3 : β (x q.2.2.1) ≠ β (x q.2.2.2) := fun h =>
      hnotbad (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqQ, h⟩))
    let t := (β (x q.1), β (x q.2.1), β (x q.2.2.1), β (x q.2.2.2))
    exact Finset.mem_biUnion.mpr ⟨t,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_ne hle1 hne1, lt_of_le_of_ne hle2 hne2, lt_of_le_of_ne hle3 hne3⟩,
      Finset.mem_filter.mpr ⟨hq, rfl, rfl, rfl, rfl⟩⟩
  have hTup_card : Tuples.card ≤ B ^ 4 := by
    calc Tuples.card ≤ (Finset.univ : Finset (Fin B × Fin B × Fin B × Fin B)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = B ^ 4 := by simp [Fintype.card_prod]; ring
  have hex_t : ∃ t ∈ Tuples, δ * (n : ℝ) ^ 2 ≤ ((Qt t).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_le : (Qgood.card : ℝ) ≤ ∑ t ∈ Tuples, ((Qt t).card : ℝ) := by
      have h1 : Qgood.card ≤ ∑ t ∈ Tuples, (Qt t).card :=
        (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      exact_mod_cast h1
    by_cases hTne : Tuples.Nonempty
    · have hstrict : ∑ t ∈ Tuples, ((Qt t).card : ℝ) < ∑ _t ∈ Tuples, (δ * (n : ℝ) ^ 2) :=
        Finset.sum_lt_sum_of_nonempty hTne hall
      rw [Finset.sum_const, nsmul_eq_mul] at hstrict
      have hTleR : (Tuples.card : ℝ) ≤ (B : ℝ) ^ 4 := by exact_mod_cast hTup_card
      have hprod : (Tuples.card : ℝ) * (δ * (n : ℝ) ^ 2) ≤ ε / 2 * (n : ℝ) ^ 2 := by
        have hδeq : (B : ℝ) ^ 4 * (δ * (n : ℝ) ^ 2) = ε / 2 * (n : ℝ) ^ 2 := by
          dsimp only [δ]
          have hB4ne : (B : ℝ) ^ 4 ≠ 0 := by positivity
          field_simp [hB4ne]
        calc (Tuples.card : ℝ) * (δ * (n : ℝ) ^ 2)
            ≤ (B : ℝ) ^ 4 * (δ * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hTleR (by positivity)
          _ = ε / 2 * (n : ℝ) ^ 2 := hδeq
      linarith only [hQgood_ge, hsum_le, hstrict, hprod]
    · have hTe : Tuples = ∅ := Finset.not_nonempty_iff_eq_empty.mp hTne
      have h0 : ∑ t ∈ Tuples, ((Qt t).card : ℝ) = 0 := by rw [hTe]; exact Finset.sum_empty
      have hpos : 0 < ε / 2 * (n : ℝ) ^ 2 := by positivity
      linarith only [hQgood_ge, hsum_le, h0, hpos]
  obtain ⟨⟨b0, b1, b2, b3⟩, htMem, hQt_ge⟩ := hex_t
  rcases (Finset.mem_filter.mp htMem).2 with ⟨hb01, hb12, hb23⟩
  let F := Qt (b0, b1, b2, b3)
  have hF_sub : F ⊆ Q := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hF_ne : F.Nonempty := by
    refine Finset.card_pos.mp ?_
    have hpos : (0 : ℝ) < (F.card : ℝ) := lt_of_lt_of_le (by positivity) hQt_ge
    exact_mod_cast hpos
  let S0 := F.image (fun q => x q.1)
  let S1 := F.image (fun q => x q.2.1)
  let S2 := F.image (fun q => x q.2.2.1)
  let S3 := F.image (fun q => x q.2.2.2)
  have hS0_ne : S0.Nonempty := hF_ne.image _
  have hS1_ne : S1.Nonempty := hF_ne.image _
  have hS2_ne : S2.Nonempty := hF_ne.image _
  have hS3_ne : S3.Nonempty := hF_ne.image _
  let s : ℝ := (S0.max' hS0_ne + S1.min' hS1_ne) / 2
  let t : ℝ := (S1.max' hS1_ne + S2.min' hS2_ne) / 2
  let u : ℝ := (S2.max' hS2_ne + S3.min' hS3_ne) / 2
  have hlt_blocks : ∀ r1 r2 : ℝ, β r1 < β r2 → r1 < r2 := by
    intro r1 r2 hlt; by_contra hle; push Not at hle; exact not_lt_of_ge (hβ_mono hle) hlt
  have h01 : S0.max' hS0_ne < S1.min' hS1_ne := by
    rcases Finset.mem_image.mp (Finset.max'_mem S0 hS0_ne) with ⟨q0, hq0, h0eq⟩
    rcases Finset.mem_image.mp (Finset.min'_mem S1 hS1_ne) with ⟨q1, hq1, h1eq⟩
    rw [← h0eq, ← h1eq]
    exact hlt_blocks _ _ (by rw [(Finset.mem_filter.mp hq0).2.1, (Finset.mem_filter.mp hq1).2.2.1]; exact hb01)
  have h12 : S1.max' hS1_ne < S2.min' hS2_ne := by
    rcases Finset.mem_image.mp (Finset.max'_mem S1 hS1_ne) with ⟨q1, hq1, h1eq⟩
    rcases Finset.mem_image.mp (Finset.min'_mem S2 hS2_ne) with ⟨q2, hq2, h2eq⟩
    rw [← h1eq, ← h2eq]
    exact hlt_blocks _ _ (by rw [(Finset.mem_filter.mp hq1).2.2.1, (Finset.mem_filter.mp hq2).2.2.2.1]; exact hb12)
  have h23 : S2.max' hS2_ne < S3.min' hS3_ne := by
    rcases Finset.mem_image.mp (Finset.max'_mem S2 hS2_ne) with ⟨q2, hq2, h2eq⟩
    rcases Finset.mem_image.mp (Finset.min'_mem S3 hS3_ne) with ⟨q3, hq3, h3eq⟩
    rw [← h2eq, ← h3eq]
    exact hlt_blocks _ _ (by rw [(Finset.mem_filter.mp hq2).2.2.2.1, (Finset.mem_filter.mp hq3).2.2.2.2]; exact hb23)
  refine ⟨s, t, u, F, hF_sub, hQt_ge, fun q hq => ?_⟩
  have h0 : x q.1 ≤ S0.max' hS0_ne := Finset.le_max' S0 _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  have h1l : S1.min' hS1_ne ≤ x q.2.1 := Finset.min'_le S1 _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  have h1u : x q.2.1 ≤ S1.max' hS1_ne := Finset.le_max' S1 _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  have h2l : S2.min' hS2_ne ≤ x q.2.2.1 := Finset.min'_le S2 _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  have h2u : x q.2.2.1 ≤ S2.max' hS2_ne := Finset.le_max' S2 _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  have h3l : S3.min' hS3_ne ≤ x q.2.2.2 := Finset.min'_le S3 _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  exact ⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith,
    by dsimp only [t]; linarith, by dsimp only [t]; linarith,
    by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩
