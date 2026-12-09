import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3_H2_R2_H2_R1

/-!
# Proof of Erdos101.erdos_101.R4.H2.R3.H2.R2.H2.R1.H1

Quantile bucketing along the first coordinate using vertical fiber size ≤ 4
from `NonCollinearFor 5`.
-/

open EuclideanGeometry Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R2_H2_R1.H1 := by
  classical
  intro ρ hρ
  let K : ℕ := max 2 ⌈4 / ρ⌉₊
  have hK2 : 2 ≤ K := le_max_left _ _
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK_ge : 4 / ρ ≤ (K : ℝ) :=
    (Nat.le_ceil (4 / ρ)).trans (by exact_mod_cast le_max_right 2 ⌈4 / ρ⌉₊)
  let δ : ℝ := ρ / (2 * (K : ℝ))
  have hδ : 0 < δ := by positivity
  let N : ℕ := max 1 ⌈16 / ρ⌉₊
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN_ge : 16 / ρ ≤ (N : ℝ) :=
    (Nat.le_ceil (16 / ρ)).trans (by exact_mod_cast le_max_right 1 ⌈16 / ρ⌉₊)
  refine ⟨δ, hδ, N, ?_⟩
  intro V Q hNV hnc hQmem hQinj hQcard
  have hV_pos : 0 < V.card := by omega
  have hV_ne : V.Nonempty := Finset.card_pos.mp hV_pos
  have hVR_pos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hV_pos
  -- Step 1: Every vertical line contains at most 4 points of V.
  have hvert : ∀ x : ℝ, (V.filter (fun p => p 0 = x)).card ≤ 4 := by
    intro x
    by_contra hgt
    push_neg at hgt
    obtain ⟨S, hSsub, hScard⟩ :=
      Finset.exists_subset_card_eq (by omega : 5 ≤ (V.filter (fun p => p 0 = x)).card)
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p₀, hp₀⟩ := hSne
    have hp₀x : p₀ 0 = x := (Finset.mem_filter.mp (hSsub hp₀)).2
    let v : ℝ² := WithLp.toLp 2 ![0, 1]
    have hcol : Collinear ℝ (S : Set ℝ²) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨p₀, v, ?_⟩
      intro p hp
      have hpx : p 0 = x := (Finset.mem_filter.mp (hSsub (Finset.mem_coe.mp hp))).2
      refine ⟨p 1 - p₀ 1, ?_⟩
      ext i
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v]
      match i with
      | 0 => simp [hpx, hp₀x]
      | 1 => simp
    have hSV : (S : Set ℝ²) ⊆ (V : Set ℝ²) := by
      exact_mod_cast hSsub.trans (Finset.filter_subset _ V)
    exact hnc (S : Set ℝ²) hSV S.finite_toSet (by rw [Set.ncard_coe_finset, hScard]) hcol
  -- Step 2: Quantile thresholds c(k) for k ∈ Ico 1 K.
  let X : Finset ℝ := V.image (fun p => p 0)
  have hXne : X.Nonempty := hV_ne.image _
  let Sset : ℕ → Finset ℝ := fun k =>
    X.filter (fun x => k * V.card ≤ K * (V.filter (fun p => p 0 ≤ x)).card)
  have hSset_ne : ∀ k ∈ Finset.Ico 1 K, (Sset k).Nonempty := by
    intro k hk
    have hklt : k < K := (Finset.mem_Ico.mp hk).2
    refine ⟨X.max' hXne, Finset.mem_filter.mpr ⟨Finset.max'_mem X hXne, ?_⟩⟩
    have hall : V.filter (fun p => p 0 ≤ X.max' hXne) = V := by
      rw [Finset.filter_eq_self]
      intro p hp
      exact Finset.le_max' X (p 0) (Finset.mem_image_of_mem _ hp)
    rw [hall]
    exact Nat.mul_le_mul_right V.card (by omega)
  let c : ℕ → ℝ := fun k =>
    if hk : k ∈ Finset.Ico 1 K then (Sset k).min' (hSset_ne k hk) else 0
  have hc_mem : ∀ k ∈ Finset.Ico 1 K, c k ∈ X := by
    intro k hk
    dsimp only [c]
    rw [dif_pos hk]
    exact (Finset.mem_filter.mp (Finset.min'_mem (Sset k) (hSset_ne k hk))).1
  have hc_ge : ∀ k ∈ Finset.Ico 1 K,
      k * V.card ≤ K * (V.filter (fun p => p 0 ≤ c k)).card := by
    intro k hk
    have hck : c k = (Sset k).min' (hSset_ne k hk) := dif_pos hk
    have hmem := (Finset.mem_filter.mp (Finset.min'_mem (Sset k) (hSset_ne k hk))).2
    have hfilt : V.filter (fun p => p 0 ≤ c k) = V.filter (fun p => p 0 ≤ (Sset k).min' (hSset_ne k hk)) := by
      ext p; simp [hck]
    rwa [hfilt]
  have hc_lt : ∀ k ∈ Finset.Ico 1 K,
      K * (V.filter (fun p => p 0 < c k)).card < k * V.card := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    by_cases hlt_ne : (V.filter (fun p => p 0 < c k)).Nonempty
    · let Xlt := (V.filter (fun p => p 0 < c k)).image (fun p => p 0)
      have hXlt_ne : Xlt.Nonempty := hlt_ne.image _
      let xm := Xlt.max' hXlt_ne
      have hxm_mem : xm ∈ Xlt := Finset.max'_mem Xlt hXlt_ne
      rcases Finset.mem_image.mp hxm_mem with ⟨pm, hpm, hpm_eq⟩
      have hpmV : pm ∈ V := (Finset.mem_filter.mp hpm).1
      have hxm_X : xm ∈ X := hpm_eq ▸ Finset.mem_image_of_mem _ hpmV
      have hxm_lt : xm < c k := hpm_eq ▸ (Finset.mem_filter.mp hpm).2
      have hxm_not : xm ∉ Sset k := by
        intro hmem
        have hle : c k ≤ xm := by
          dsimp only [c]
          rw [dif_pos hk]
          exact Finset.min'_le (Sset k) xm hmem
        linarith
      have hlt_eq : V.filter (fun p => p 0 < c k) = V.filter (fun p => p 0 ≤ xm) := by
        ext p
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hpV, hplt⟩
          exact ⟨hpV, Finset.le_max' Xlt (p 0) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hpV, hplt⟩))⟩
        · rintro ⟨hpV, hple⟩
          exact ⟨hpV, lt_of_le_of_lt hple hxm_lt⟩
      rw [hlt_eq]
      by_contra hge
      push_neg at hge
      exact hxm_not (Finset.mem_filter.mpr ⟨hxm_X, hge⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hlt_ne, Finset.card_empty, mul_zero]
      exact Nat.mul_pos (by omega) hV_pos
  have hc_le : ∀ k ∈ Finset.Ico 1 K,
      ((V.filter (fun p => p 0 ≤ c k)).card : ℝ) ≤ (k : ℝ) * (V.card : ℝ) / (K : ℝ) + 4 := by
    intro k hk
    have hsplit : (V.filter (fun p => p 0 ≤ c k)).card =
        (V.filter (fun p => p 0 < c k)).card + (V.filter (fun p => p 0 = c k)).card := by
      have hunion : V.filter (fun p => p 0 ≤ c k) =
          V.filter (fun p => p 0 < c k) ∪ V.filter (fun p => p 0 = c k) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hpV, hle⟩
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact Or.inl ⟨hpV, hlt⟩
          · exact Or.inr ⟨hpV, heq⟩
        · rintro (⟨hpV, hlt⟩ | ⟨hpV, heq⟩)
          · exact ⟨hpV, le_of_lt hlt⟩
          · exact ⟨hpV, le_of_eq heq⟩
      have hdisj : Disjoint (V.filter (fun p => p 0 < c k)) (V.filter (fun p => p 0 = c k)) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        linarith [(Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp2).2]
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hlt_R : (K : ℝ) * ((V.filter (fun p => p 0 < c k)).card : ℝ) ≤ (k : ℝ) * (V.card : ℝ) := by
      exact_mod_cast le_of_lt (hc_lt k hk)
    have hlt_div : ((V.filter (fun p => p 0 < c k)).card : ℝ) ≤ (k : ℝ) * (V.card : ℝ) / (K : ℝ) := by
      rw [le_div_iff₀ hK_pos]; linarith
    have heq4 : ((V.filter (fun p => p 0 = c k)).card : ℝ) ≤ 4 := by
      exact_mod_cast hvert (c k)
    rw [hsplit, Nat.cast_add]
    linarith
  have hc_mono : ∀ k₁ ∈ Finset.Ico 1 K, ∀ k₂ ∈ Finset.Ico 1 K, k₁ ≤ k₂ → c k₁ ≤ c k₂ := by
    intro k₁ hk₁ k₂ hk₂ hle
    dsimp only [c]
    rw [dif_pos hk₁, dif_pos hk₂]
    apply Finset.min'_le
    have hmem2 := Finset.min'_mem (Sset k₂) (hSset_ne k₂ hk₂)
    obtain ⟨hxX, hge2⟩ := Finset.mem_filter.mp hmem2
    exact Finset.mem_filter.mpr ⟨hxX, le_trans (Nat.mul_le_mul_right V.card hle) hge2⟩
  -- Step 3: Tiny shift ε > 0 smaller than every positive gap in X.
  let gaps : Finset ℝ :=
    ((X ×ˢ X).filter (fun ab => ab.1 < ab.2)).image (fun ab => ab.2 - ab.1)
  let ε : ℝ := if hg : gaps.Nonempty then gaps.min' hg / 2 else 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    split_ifs with hg
    · have hmem := Finset.min'_mem gaps hg
      rcases Finset.mem_image.mp hmem with ⟨ab, hab, heq⟩
      have hlt : ab.1 < ab.2 := (Finset.mem_filter.mp hab).2
      linarith
    · norm_num
  have hε_gap : ∀ a ∈ X, ∀ b ∈ X, a < b → a + ε < b := by
    intro a ha b hb hab
    have hmem : b - a ∈ gaps :=
      Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩
    have hg : gaps.Nonempty := ⟨b - a, hmem⟩
    have hle : gaps.min' hg ≤ b - a := Finset.min'_le gaps _ hmem
    dsimp only [ε]
    rw [dif_pos hg]
    linarith
  let t : ℕ → ℝ := fun k => c k + ε
  have ht_lt_iff : ∀ k ∈ Finset.Ico 1 K, ∀ p ∈ V, p 0 < t k ↔ p 0 ≤ c k := by
    intro k hk p hp
    dsimp only [t]
    constructor
    · intro hlt
      by_contra hgt
      push_neg at hgt
      have hgap := hε_gap (c k) (hc_mem k hk) (p 0) (Finset.mem_image_of_mem _ hp) hgt
      linarith
    · intro hle
      linarith
  have ht_gt_iff : ∀ k ∈ Finset.Ico 1 K, ∀ p ∈ V, t k < p 0 ↔ c k < p 0 := by
    intro k hk p hp
    dsimp only [t]
    constructor
    · intro hgt; linarith
    · intro hgt
      exact hε_gap (c k) (hc_mem k hk) (p 0) (Finset.mem_image_of_mem _ hp) hgt
  -- Step 4: Partition V into K consecutive blocks B 0, ..., B (K-1).
  let B : Fin K → Finset ℝ² := fun i =>
    if i.val = 0 then V.filter (fun p => p 0 ≤ c 1)
    else if i.val + 1 = K then V.filter (fun p => c (K - 1) < p 0)
    else V.filter (fun p => c i.val < p 0 ∧ p 0 ≤ c (i.val + 1))
  have hB_card : ∀ i : Fin K, ((B i).card : ℝ) ≤ (V.card : ℝ) / (K : ℝ) + 4 := by
    intro i
    dsimp only [B]
    split_ifs with h0 hlast
    · have hle1 := hc_le 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
      simpa using hle1
    · have hkm1 : K - 1 ∈ Finset.Ico 1 K := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hcomp : (V.filter (fun p => c (K - 1) < p 0)).card +
          (V.filter (fun p => p 0 ≤ c (K - 1))).card = V.card := by
        have h := Finset.card_filter_add_card_filter_not (s := V) (p := fun p => p 0 ≤ c (K - 1))
        have hnot : V.filter (fun p => ¬ p 0 ≤ c (K - 1)) = V.filter (fun p => c (K - 1) < p 0) := by
          ext p; simp [not_le]
        rw [hnot] at h
        omega
      have hge := hc_ge (K - 1) hkm1
      have hgeR : ((K - 1 : ℕ) : ℝ) * (V.card : ℝ) ≤ (K : ℝ) * ((V.filter (fun p => p 0 ≤ c (K - 1))).card : ℝ) := by
        exact_mod_cast hge
      have hKsub : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
      rw [hKsub] at hgeR
      have hcompR : ((V.filter (fun p => c (K - 1) < p 0)).card : ℝ) +
          ((V.filter (fun p => p 0 ≤ c (K - 1))).card : ℝ) = (V.card : ℝ) := by
        exact_mod_cast hcomp
      have hmul : (K : ℝ) * ((V.filter (fun p => c (K - 1) < p 0)).card : ℝ) ≤ (V.card : ℝ) := by
        nlinarith
      have hdiv : ((V.filter (fun p => c (K - 1) < p 0)).card : ℝ) ≤ (V.card : ℝ) / (K : ℝ) := by
        rw [le_div_iff₀ hK_pos]; linarith
      linarith
    · have hi1 : i.val ∈ Finset.Ico 1 K := Finset.mem_Ico.mpr ⟨by omega, i.isLt⟩
      have hi2 : i.val + 1 ∈ Finset.Ico 1 K := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hle_c : c i.val ≤ c (i.val + 1) := hc_mono i.val hi1 (i.val + 1) hi2 (by omega)
      have hsplit : (V.filter (fun p => p 0 ≤ c i.val)).card +
          (V.filter (fun p => c i.val < p 0 ∧ p 0 ≤ c (i.val + 1))).card =
          (V.filter (fun p => p 0 ≤ c (i.val + 1))).card := by
        have hunion : V.filter (fun p => p 0 ≤ c (i.val + 1)) =
            V.filter (fun p => p 0 ≤ c i.val) ∪
            V.filter (fun p => c i.val < p 0 ∧ p 0 ≤ c (i.val + 1)) := by
          ext p; simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hpV, hle2⟩
            by_cases hle1 : p 0 ≤ c i.val
            · exact Or.inl ⟨hpV, hle1⟩
            · exact Or.inr ⟨hpV, lt_of_not_ge hle1, hle2⟩
          · rintro (⟨hpV, hle1⟩ | ⟨hpV, _, hle2⟩)
            · exact ⟨hpV, le_trans hle1 hle_c⟩
            · exact ⟨hpV, hle2⟩
        have hdisj : Disjoint (V.filter (fun p => p 0 ≤ c i.val))
            (V.filter (fun p => c i.val < p 0 ∧ p 0 ≤ c (i.val + 1))) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          linarith [(Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp2).2.1]
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hge1 : (i.val : ℝ) * (V.card : ℝ) / (K : ℝ) ≤ ((V.filter (fun p => p 0 ≤ c i.val)).card : ℝ) := by
        rw [div_le_iff₀ hK_pos]
        have : (i.val : ℝ) * (V.card : ℝ) ≤ (K : ℝ) * ((V.filter (fun p => p 0 ≤ c i.val)).card : ℝ) := by
          exact_mod_cast hc_ge i.val hi1
        linarith
      have hle2 := hc_le (i.val + 1) hi2
      have hsplitR : ((V.filter (fun p => p 0 ≤ c i.val)).card : ℝ) +
          ((V.filter (fun p => c i.val < p 0 ∧ p 0 ≤ c (i.val + 1))).card : ℝ) =
          ((V.filter (fun p => p 0 ≤ c (i.val + 1))).card : ℝ) := by
        exact_mod_cast hsplit
      rw [Nat.cast_add, Nat.cast_one] at hle2
      have hdiff : ((i.val : ℝ) + 1) * (V.card : ℝ) / (K : ℝ) - (i.val : ℝ) * (V.card : ℝ) / (K : ℝ) =
          (V.card : ℝ) / (K : ℝ) := by ring
      linarith
  have hB_disj_lt : ∀ i j : Fin K, i.val < j.val → Disjoint (B i) (B j) := by
    intro i j hlt
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have hpi_upper : p 0 ≤ c (i.val + 1) := by
      dsimp only [B] at hpi
      split_ifs at hpi with h0 hlast
      · rw [h0]; exact (Finset.mem_filter.mp hpi).2
      · omega
      · exact (Finset.mem_filter.mp hpi).2.2
    have hpj_lower : c j.val < p 0 := by
      dsimp only [B] at hpj
      split_ifs at hpj with h0 hlast
      · omega
      · have : j.val = K - 1 := by omega
        rw [this]; exact (Finset.mem_filter.mp hpj).2
      · exact (Finset.mem_filter.mp hpj).2.1
    have hmono := hc_mono (i.val + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      j.val (Finset.mem_Ico.mpr ⟨by omega, j.isLt⟩) (by omega)
    linarith
  have hB_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin K)) B := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hB_disj_lt i j hlt
    · exact (hB_disj_lt j i hgt).symm
  have hB_sum_le : ∑ i : Fin K, (B i).card ≤ V.card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij => hB_disj (by simp) (by simp) hij)]
    apply Finset.card_le_card
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
    dsimp only [B] at hpi
    split_ifs at hpi <;> exact (Finset.mem_filter.mp hpi).1
  -- Step 5: Split Q into cut vs uncut pairs.
  let isCut : ℝ² × ℝ² × ℝ² × ℝ² → Prop :=
    fun q => ∃ k ∈ Finset.Ico 1 K, q.2.1 0 < t k ∧ t k < q.2.2.1 0
  let Qcut : Finset (ℝ² × ℝ² × ℝ² × ℝ²) := Q.filter isCut
  let Quncut : Finset (ℝ² × ℝ² × ℝ² × ℝ²) := Q.filter (fun q => ¬ isCut q)
  have hQ_split : Qcut.card + Quncut.card = Q.card :=
    Finset.card_filter_add_card_filter_not (s := Q) (p := isCut)
  have hQuncut_sub : Quncut ⊆ Finset.univ.biUnion (fun i : Fin K =>
      Q.filter (fun q => q.2.1 ∈ B i ∧ q.2.2.1 ∈ B i)) := by
    intro q hq
    obtain ⟨hqQ, hnocut⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp1V, hp2V, hlt12⟩ := hQmem q hqQ
    have hsame : ∀ k ∈ Finset.Ico 1 K, q.2.1 0 ≤ c k ↔ q.2.2.1 0 ≤ c k := by
      intro k hk
      constructor
      · intro h1le
        by_contra h2gt
        push_neg at h2gt
        exact hnocut ⟨k, hk, (ht_lt_iff k hk q.2.1 hp1V).mpr h1le, (ht_gt_iff k hk q.2.2.1 hp2V).mpr h2gt⟩
      · intro h2le; linarith
    let idx := ((Finset.Ico 1 K).filter (fun j => c j < q.2.1 0)).card
    have hidx_lt : idx < K := by
      have hle : idx ≤ (Finset.Ico 1 K).card := Finset.card_filter_le _ _
      rw [Nat.card_Ico] at hle
      omega
    have hprefix : (Finset.Ico 1 K).filter (fun j => c j < q.2.1 0) = Finset.Ico 1 (1 + idx) := by
      have hcard_eq : ((Finset.Ico 1 K).filter (fun j => c j < q.2.1 0)).card = (Finset.Ico 1 (1 + idx)).card := by
        rw [Nat.card_Ico]; omega
      apply Finset.eq_of_subset_of_card_le _ (le_of_eq hcard_eq.symm)
      intro j hj
      by_contra hnot
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1
      have hjK : j < K := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
      have hj_ge : 1 + idx ≤ j := by
        simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hnot
        omega
      have hsub : Finset.Ico 1 (j + 1) ⊆ (Finset.Ico 1 K).filter (fun m => c m < q.2.1 0) := by
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
        have hmj : m ≤ j := by have := (Finset.mem_Ico.mp hm).2; omega
        have hmK : m < K := by omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm1, hmK⟩, ?_⟩
        exact lt_of_le_of_lt (hc_mono m (Finset.mem_Ico.mpr ⟨hm1, hmK⟩) j (Finset.mem_Ico.mpr ⟨hj1, hjK⟩) hmj)
          (Finset.mem_filter.mp hj).2
      have hle := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hle
      dsimp only [idx] at hj_ge
      omega
    refine Finset.mem_biUnion.mpr ⟨⟨idx, hidx_lt⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hqQ, ?_, ?_⟩⟩
    · dsimp only [B]
      split_ifs with h0 hlast
      · refine Finset.mem_filter.mpr ⟨hp1V, ?_⟩
        by_contra hgt; push_neg at hgt
        have hmem : 1 ∈ (Finset.Ico 1 K).filter (fun j => c j < q.2.1 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hgt⟩
        rw [hprefix, h0] at hmem
        simp at hmem
      · refine Finset.mem_filter.mpr ⟨hp1V, ?_⟩
        have hmem : K - 1 ∈ Finset.Ico 1 (1 + idx) := by
          rw [Finset.mem_Ico]; omega
        rw [← hprefix] at hmem
        exact (Finset.mem_filter.mp hmem).2
      · refine Finset.mem_filter.mpr ⟨hp1V, ?_, ?_⟩
        · have hmem : idx ∈ Finset.Ico 1 (1 + idx) := by
            rw [Finset.mem_Ico]; omega
          rw [← hprefix] at hmem
          exact (Finset.mem_filter.mp hmem).2
        · by_contra hgt; push_neg at hgt
          have hmem : idx + 1 ∈ (Finset.Ico 1 K).filter (fun j => c j < q.2.1 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hgt⟩
          rw [hprefix, Finset.mem_Ico] at hmem
          omega
    · dsimp only [B]
      split_ifs with h0 hlast
      · refine Finset.mem_filter.mpr ⟨hp2V, (hsame 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)).mp ?_⟩
        by_contra hgt; push_neg at hgt
        have hmem : 1 ∈ (Finset.Ico 1 K).filter (fun j => c j < q.2.1 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hgt⟩
        rw [hprefix, h0] at hmem
        simp at hmem
      · refine Finset.mem_filter.mpr ⟨hp2V, ?_⟩
        have hmem : K - 1 ∈ Finset.Ico 1 (1 + idx) := by
          rw [Finset.mem_Ico]; omega
        rw [← hprefix] at hmem
        exact lt_trans (Finset.mem_filter.mp hmem).2 hlt12
      · refine Finset.mem_filter.mpr ⟨hp2V, ?_, ?_⟩
        · have hmem : idx ∈ Finset.Ico 1 (1 + idx) := by
            rw [Finset.mem_Ico]; omega
          rw [← hprefix] at hmem
          exact lt_trans (Finset.mem_filter.mp hmem).2 hlt12
        · refine (hsame (idx + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).mp ?_
          by_contra hgt; push_neg at hgt
          have hmem : idx + 1 ∈ (Finset.Ico 1 K).filter (fun j => c j < q.2.1 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hgt⟩
          rw [hprefix, Finset.mem_Ico] at hmem
          omega
  -- Step 6: Bound Quncut.card ≤ (ρ / 2) * V.card^2.
  have hQuncut_le : (Quncut.card : ℝ) ≤ (ρ / 2) * (V.card : ℝ) ^ 2 := by
    have hbi : Quncut.card ≤ ∑ i : Fin K, (Q.filter (fun q => q.2.1 ∈ B i ∧ q.2.2.1 ∈ B i)).card :=
      (Finset.card_le_card hQuncut_sub).trans Finset.card_biUnion_le
    have hbi_sq : ∀ i : Fin K,
        (Q.filter (fun q => q.2.1 ∈ B i ∧ q.2.2.1 ∈ B i)).card ≤ (B i).card * (B i).card := by
      intro i
      have hcard_prod : (B i ×ˢ B i).card = (B i).card * (B i).card := Finset.card_product _ _
      rw [← hcard_prod]
      apply Finset.card_le_card_of_injOn (fun q => (q.2.1, q.2.2.1))
      · intro q hq
        have hq' := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr hq'.2)
      · exact hQinj.mono (by exact_mod_cast Finset.filter_subset _ Q)
    have hsum_le : (Quncut.card : ℝ) ≤ ∑ i : Fin K, ((B i).card : ℝ) * ((B i).card : ℝ) := by
      have hnat : Quncut.card ≤ ∑ i : Fin K, (B i).card * (B i).card :=
        hbi.trans (Finset.sum_le_sum (fun i _ => hbi_sq i))
      exact_mod_cast hnat
    have hsum_bound : ∑ i : Fin K, ((B i).card : ℝ) * ((B i).card : ℝ) ≤
        ((V.card : ℝ) / (K : ℝ) + 4) * ∑ i : Fin K, ((B i).card : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (hB_card i) (Nat.cast_nonneg _)
    have hB_sumR : ∑ i : Fin K, ((B i).card : ℝ) ≤ (V.card : ℝ) := by
      exact_mod_cast hB_sum_le
    have h1 : (Quncut.card : ℝ) ≤ ((V.card : ℝ) / (K : ℝ) + 4) * (V.card : ℝ) := by
      have hpos : (0 : ℝ) ≤ (V.card : ℝ) / (K : ℝ) + 4 := by positivity
      exact hsum_le.trans (hsum_bound.trans (mul_le_mul_of_nonneg_left hB_sumR hpos))
    have hinvK : (V.card : ℝ) / (K : ℝ) ≤ (ρ / 4) * (V.card : ℝ) := by
      rw [div_le_iff₀ hK_pos]
      have hρK : 4 ≤ ρ * (K : ℝ) := by
        have := (div_le_iff₀ hρ).mp hK_ge
        linarith
      nlinarith
    have h4le : (4 : ℝ) ≤ (ρ / 4) * (V.card : ℝ) := by
      have hNleV : (N : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hNV
      have hρN : 16 ≤ ρ * (N : ℝ) := by
        have := (div_le_iff₀ hρ).mp hN_ge
        linarith
      nlinarith
    nlinarith
  -- Step 7: Pigeonhole over k ∈ Ico 1 K.
  have hQcut_ge : (ρ / 2) * (V.card : ℝ) ^ 2 ≤ (Qcut.card : ℝ) := by
    have hsplitR : (Qcut.card : ℝ) + (Quncut.card : ℝ) = (Q.card : ℝ) := by
      exact_mod_cast hQ_split
    linarith
  have hQcut_sub : Qcut ⊆ (Finset.Ico 1 K).biUnion (fun k =>
      Q.filter (fun q => q.2.1 0 < t k ∧ t k < q.2.2.1 0)) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqQ, ⟨k, hk, hcut⟩⟩
    exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨hqQ, hcut⟩⟩
  have hQcut_sum : (Qcut.card : ℝ) ≤ ∑ k ∈ Finset.Ico 1 K,
      ((Q.filter (fun q => q.2.1 0 < t k ∧ t k < q.2.2.1 0)).card : ℝ) := by
    have hnat : Qcut.card ≤ ∑ k ∈ Finset.Ico 1 K,
        (Q.filter (fun q => q.2.1 0 < t k ∧ t k < q.2.2.1 0)).card :=
      (Finset.card_le_card hQcut_sub).trans Finset.card_biUnion_le
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr hnat
  by_contra hall
  push Not at hall
  have hstrict : ∑ k ∈ Finset.Ico 1 K,
      ((Q.filter (fun q => q.2.1 0 < t k ∧ t k < q.2.2.1 0)).card : ℝ) <
      ∑ _k ∈ Finset.Ico 1 K, (δ * (V.card : ℝ) ^ 2) := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    · intro k _
      exact hall (t k)
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hstrict
  have hKm1 : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (by omega)
  have hKmul : (K : ℝ) * δ = ρ / 2 := by
    dsimp only [δ]
    rw [div_mul_eq_div_div, mul_div_cancel₀ _ hK_pos.ne']
  have hbound : ((K - 1 : ℕ) : ℝ) * (δ * (V.card : ℝ) ^ 2) ≤ (ρ / 2) * (V.card : ℝ) ^ 2 := by
    have hnn : 0 ≤ δ * (V.card : ℝ) ^ 2 := mul_nonneg hδ.le (sq_nonneg _)
    calc ((K - 1 : ℕ) : ℝ) * (δ * (V.card : ℝ) ^ 2)
        ≤ (K : ℝ) * (δ * (V.card : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hKm1 hnn
      _ = ((K : ℝ) * δ) * (V.card : ℝ) ^ 2 := (mul_assoc _ _ _).symm
      _ = (ρ / 2) * (V.card : ℝ) ^ 2 := by rw [hKmul]
  linarith
