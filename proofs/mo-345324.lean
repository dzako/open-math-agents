import OMAStatements.S_mo_345324

namespace OMA.S_mo_345324.Proof

open OMA.S_mo_345324 Finset Filter
open scoped BigOperators Topology

-- Each edge (x, y) in a cube subgraph crosses at most one coordinate cut A i
private lemma sum_boundary_le_sum_degree {n : ℕ} (V : Finset (Vertex n))
    (E : Vertex n → Vertex n → Bool) (hE : IsCubeSubgraph V E)
    (minBit : Fin n → Bool) :
    ∑ i : Fin n, boundary V E (V.filter fun x => x i = minBit i) ≤ ∑ x ∈ V, degree V E x := by
  -- Express LHS as ∑ x ∈ V, ∑ y ∈ V, if E x y = true then #{i | x i = minBit i ∧ y i ≠ minBit i} else 0
  have hlhs : ∑ i : Fin n, boundary V E (V.filter fun x => x i = minBit i) =
      ∑ x ∈ V, ∑ y ∈ V,
        if E x y = true then (Finset.univ.filter fun i : Fin n => x i = minBit i ∧ y i ≠ minBit i).card else 0 := by
    simp only [boundary]
    -- Rewrite each boundary as a double sum over x ∈ V, y ∈ V
    have h1 : ∀ i : Fin n,
        ∑ x ∈ V.filter (fun x => x i = minBit i),
          ((V \ V.filter (fun x => x i = minBit i)).filter fun y => E x y = true).card =
        ∑ x ∈ V, ∑ y ∈ V,
          if E x y = true ∧ x i = minBit i ∧ y i ≠ minBit i then 1 else 0 := by
      intro i
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x hx => ?_
      by_cases hxi : x i = minBit i
      · rw [if_pos hxi, Finset.card_eq_sum_ones, ← Finset.sum_filter]
        have hfilt : (V \ V.filter (fun z => z i = minBit i)).filter (fun y => E x y = true) =
            V.filter (fun y => E x y = true ∧ x i = minBit i ∧ y i ≠ minBit i) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_sdiff, hxi, true_and]
          tauto
        rw [hfilt, Finset.sum_filter]
      · rw [if_neg hxi]
        symm
        refine Finset.sum_eq_zero fun y _ => by simp [hxi]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : E x y = true
    · simp only [hxy, ↓reduceIte, true_and, Finset.card_eq_sum_ones, Finset.sum_filter]
    · simp [hxy]
  rw [hlhs]
  refine Finset.sum_le_sum fun x _ => ?_
  have hdeg_eq : degree V E x = ∑ y ∈ V, if E x y = true then 1 else 0 := by
    simp only [degree, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hdeg_eq]
  refine Finset.sum_le_sum fun y _ => ?_
  split_ifs with hxy
  · have hdist : hammingDist x y = 1 := (hE.2 x y hxy).2.2
    have hsub : (Finset.univ.filter fun i : Fin n => x i = minBit i ∧ y i ≠ minBit i) ⊆
        (Finset.univ.filter fun i : Fin n => x i ≠ y i) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      intro heq; exact hi.2 (heq ▸ hi.1)
    exact le_trans (Finset.card_le_card hsub) hdist.le
  · exact le_rfl

-- Double counting: ∑ i, #{x ∈ V | x i = minBit i} = ∑ x ∈ V, #{i | x i = minBit i}
private lemma sum_cut_card_eq_sum_wt {n : ℕ} (V : Finset (Vertex n)) (minBit : Fin n → Bool) :
    ∑ i : Fin n, (V.filter fun x => x i = minBit i).card =
      ∑ x ∈ V, (Finset.univ.filter fun i : Fin n => x i = minBit i).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

-- Cardinality bound: #{x ∈ V | wt(x) ≤ M} ≤ (n + 1) ^ M
private lemma card_wt_le_bound {n M : ℕ} (V : Finset (Vertex n)) (minBit : Fin n → Bool) :
    (V.filter fun x => (Finset.univ.filter fun i : Fin n => x i = minBit i).card ≤ M).card ≤
      (n + 1) ^ M := by
  let Vsmall := V.filter fun x => (Finset.univ.filter fun i : Fin n => x i = minBit i).card ≤ M
  let encode : Vsmall → (Fin M → Option (Fin n)) := fun x k =>
    ((Finset.univ.filter fun i : Fin n => x.1 i = minBit i).toList)[k.val]?
  have hinj : Function.Injective encode := by
    intro x y hxy
    apply Subtype.ext
    funext i
    have hx_le : ((Finset.univ.filter fun j : Fin n => x.1 j = minBit j).toList).length ≤ M := by
      rw [Finset.length_toList]; exact (Finset.mem_filter.mp x.2).2
    have hy_le : ((Finset.univ.filter fun j : Fin n => y.1 j = minBit j).toList).length ≤ M := by
      rw [Finset.length_toList]; exact (Finset.mem_filter.mp y.2).2
    have hiff : x.1 i = minBit i ↔ y.1 i = minBit i := by
      have hx_mem : x.1 i = minBit i ↔ ∃ k : Fin M, encode x k = some i := by
        rw [show (x.1 i = minBit i) ↔ i ∈ (Finset.univ.filter fun j : Fin n => x.1 j = minBit j).toList by
          simp [Finset.mem_toList]]
        rw [List.mem_iff_getElem?]
        constructor
        · rintro ⟨m, hm⟩
          have hmlt : m < ((Finset.univ.filter fun j : Fin n => x.1 j = minBit j).toList).length := by
            by_contra hge
            rw [List.getElem?_eq_none (not_lt.mp hge)] at hm
            cases hm
          exact ⟨⟨m, lt_of_lt_of_le hmlt hx_le⟩, hm⟩
        · rintro ⟨k, hk⟩
          exact ⟨k.val, hk⟩
      have hy_mem : y.1 i = minBit i ↔ ∃ k : Fin M, encode y k = some i := by
        rw [show (y.1 i = minBit i) ↔ i ∈ (Finset.univ.filter fun j : Fin n => y.1 j = minBit j).toList by
          simp [Finset.mem_toList]]
        rw [List.mem_iff_getElem?]
        constructor
        · rintro ⟨m, hm⟩
          have hmlt : m < ((Finset.univ.filter fun j : Fin n => y.1 j = minBit j).toList).length := by
            by_contra hge
            rw [List.getElem?_eq_none (not_lt.mp hge)] at hm
            cases hm
          exact ⟨⟨m, lt_of_lt_of_le hmlt hy_le⟩, hm⟩
        · rintro ⟨k, hk⟩
          exact ⟨k.val, hk⟩
      rw [hx_mem, hy_mem, hxy]
    cases hx : x.1 i <;> cases hy : y.1 i <;> cases hm : minBit i <;> simp_all
  have hcard : Fintype.card Vsmall ≤ Fintype.card (Fin M → Option (Fin n)) :=
    Fintype.card_le_of_injective encode hinj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin] at hcard
  exact hcard

-- Main disproof
private lemma disproof_proof : ¬ type_of% @OMA.S_mo_345324.main := by
  rintro ⟨D, h, c, hh_pos, hc_gt1, N, hN⟩
  let M : ℕ := Nat.ceil (2 * (D : ℚ) / h)
  -- For every n ≥ N, c ^ n ≤ 2 * (n + 1) ^ M
  have hbound : ∀ n : ℕ, N ≤ n → (c : ℝ) ^ n ≤ 2 * ((n : ℝ) + 1) ^ M := by
    intro n hn
    obtain ⟨V, E, hE, hVcard, hdeg, hexp⟩ := hN n hn
    -- Choose minority bit for each coordinate i
    let minBit : Fin n → Bool := fun i =>
      if (V.filter fun x => x i = false).card ≤ (V.filter fun x => x i = true).card
      then false else true
    have hA_half : ∀ i : Fin n, 2 * (V.filter fun x => x i = minBit i).card ≤ V.card := by
      intro i
      have hsplit : (V.filter fun x => x i = false).card + (V.filter fun x => x i = true).card = V.card := by
        have h1 := Finset.sum_filter_add_sum_filter_not V (fun x => x i = false) (fun _ => (1 : ℕ))
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
        have heq : V.filter (fun x => ¬ x i = false) = V.filter (fun x => x i = true) := by
          ext x; simp only [Finset.mem_filter]; cases x i <;> simp
        rw [heq] at h1; exact h1
      dsimp only [minBit]
      split_ifs with hle <;> omega
    -- Apply Expands to each coordinate cut A i
    have hcut_exp : ∀ i : Fin n,
        h * ((V.filter fun x => x i = minBit i).card : ℚ) ≤
          (boundary V E (V.filter fun x => x i = minBit i) : ℚ) := by
      intro i
      by_cases hpos : 0 < (V.filter fun x => x i = minBit i).card
      · exact hexp _ (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) hpos (hA_half i)
      · have h0 : (V.filter fun x => x i = minBit i).card = 0 := by omega
        rw [h0]; simp
    -- Sum over i : Fin n
    have hsum_exp : h * (∑ x ∈ V, (Finset.univ.filter fun i : Fin n => x i = minBit i).card : ℚ) ≤
        (D : ℚ) * (V.card : ℚ) := by
      have h1 : h * (∑ i : Fin n, ((V.filter fun x => x i = minBit i).card : ℚ)) ≤
          ∑ i : Fin n, (boundary V E (V.filter fun x => x i = minBit i) : ℚ) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hcut_exp i
      have h2 : ∑ i : Fin n, boundary V E (V.filter fun x => x i = minBit i) ≤ D * V.card := by
        calc ∑ i : Fin n, boundary V E (V.filter fun x => x i = minBit i)
            ≤ ∑ x ∈ V, degree V E x := sum_boundary_le_sum_degree V E hE minBit
          _ ≤ ∑ _x ∈ V, D := Finset.sum_le_sum fun x hx => hdeg x hx
          _ = D * V.card := by simp [mul_comm]
      have h2q : (∑ i : Fin n, (boundary V E (V.filter fun x => x i = minBit i) : ℚ)) ≤
          (D : ℚ) * (V.card : ℚ) := by
        exact_mod_cast h2
      have h3 : (∑ i : Fin n, ((V.filter fun x => x i = minBit i).card : ℚ)) =
          (∑ x ∈ V, ((Finset.univ.filter fun i : Fin n => x i = minBit i).card : ℚ)) := by
        exact_mod_cast sum_cut_card_eq_sum_wt V minBit
      rw [← h3]
      exact le_trans h1 h2q
    -- Markov inequality: at least half of V has wt ≤ M
    let Vsmall := V.filter fun x => (Finset.univ.filter fun i : Fin n => x i = minBit i).card ≤ M
    let Vbig := V.filter fun x => ¬ (Finset.univ.filter fun i : Fin n => x i = minBit i).card ≤ M
    have hVsplit : Vsmall.card + Vbig.card = V.card := by
      have h1 := Finset.sum_filter_add_sum_filter_not V
        (fun x => (Finset.univ.filter fun i : Fin n => x i = minBit i).card ≤ M) (fun _ => (1 : ℕ))
      simpa [Vsmall, Vbig] using h1
    have hbig_le : ((M : ℚ) + 1) * (Vbig.card : ℚ) ≤
        (∑ x ∈ V, ((Finset.univ.filter fun i : Fin n => x i = minBit i).card : ℚ)) := by
      have h1 : (M + 1) * Vbig.card ≤ ∑ x ∈ Vbig, (Finset.univ.filter fun i : Fin n => x i = minBit i).card := by
        calc (M + 1) * Vbig.card
            = ∑ _x ∈ Vbig, (M + 1) := by simp [mul_comm]
          _ ≤ ∑ x ∈ Vbig, (Finset.univ.filter fun i : Fin n => x i = minBit i).card := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hgt := (Finset.mem_filter.mp hx).2
              omega
      have h2 : ∑ x ∈ Vbig, (Finset.univ.filter fun i : Fin n => x i = minBit i).card ≤
          ∑ x ∈ V, (Finset.univ.filter fun i : Fin n => x i = minBit i).card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      exact_mod_cast le_trans h1 h2
    have hM_ge : 2 * (D : ℚ) / h ≤ (M : ℚ) := Nat.le_ceil _
    have hbig_half : 2 * (Vbig.card : ℚ) ≤ (V.card : ℚ) := by
      have h1 : h * ((M : ℚ) + 1) * (Vbig.card : ℚ) ≤ (D : ℚ) * (V.card : ℚ) := by
        have := mul_le_mul_of_nonneg_left hbig_le hh_pos.le
        linarith
      have h2 : 2 * (D : ℚ) ≤ h * (M : ℚ) := by
        have := mul_le_mul_of_nonneg_left hM_ge hh_pos.le
        rwa [mul_div_cancel₀ _ hh_pos.ne'] at this
      have h3 : 2 * (D : ℚ) + h ≤ h * ((M : ℚ) + 1) := by linarith
      have hVbig_nn : (0 : ℚ) ≤ (Vbig.card : ℚ) := Nat.cast_nonneg _
      have hD_nn : (0 : ℚ) ≤ (D : ℚ) := Nat.cast_nonneg _
      have hV_nn : (0 : ℚ) ≤ (V.card : ℚ) := Nat.cast_nonneg _
      by_cases hD0 : D = 0
      · subst hD0
        simp only [Nat.cast_zero, zero_mul] at h1
        have hM1_pos : 0 < h * ((M : ℚ) + 1) := by positivity
        have hVb0 : (Vbig.card : ℚ) = 0 := by nlinarith
        linarith
      · have hD_pos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hD0
        have : 2 * (D : ℚ) * (Vbig.card : ℚ) ≤ (D : ℚ) * (V.card : ℚ) := by nlinarith
        nlinarith
    have hV_le_2small : (V.card : ℚ) ≤ 2 * (Vsmall.card : ℚ) := by
      have hsplit_q : (Vsmall.card : ℚ) + (Vbig.card : ℚ) = (V.card : ℚ) := by exact_mod_cast hVsplit
      linarith
    have hsmall_q : (Vsmall.card : ℚ) ≤ ((n + 1 : ℚ) ^ M) := by
      exact_mod_cast card_wt_le_bound V minBit
    have hq_bound : c ^ n ≤ 2 * ((n + 1 : ℚ) ^ M) := by linarith
    exact_mod_cast hq_bound
  -- Contradiction: (2 * (n + 1)^M) / c^n → 0 as n → ∞ since c > 1
  have hc_real : (1 : ℝ) < (c : ℝ) := by exact_mod_cast hc_gt1
  have htend : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 1) ^ M / (c : ℝ) ^ n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) ^ M) / (c : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt M hc_real
    have hshift : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ M) / (c : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
      h1.comp (tendsto_add_atTop_nat 1)
    have hmul : Tendsto (fun n : ℕ => (2 * (c : ℝ)) * ((((n + 1 : ℕ) : ℝ) ^ M) / (c : ℝ) ^ (n + 1)))
        atTop (𝓝 ((2 * (c : ℝ)) * 0)) := hshift.const_mul (2 * (c : ℝ))
    rw [mul_zero] at hmul
    refine hmul.congr fun n => ?_
    have hc0 : (c : ℝ) ≠ 0 := by linarith
    push_cast
    rw [pow_succ]
    field_simp [hc0]
  have hev : ∀ᶠ n : ℕ in atTop, 2 * ((n : ℝ) + 1) ^ M / (c : ℝ) ^ n < 1 :=
    htend.eventually (gt_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N2, hN2⟩ := hev
  let n0 := max N N2
  have h1 := hbound n0 (le_max_left N N2)
  have h2 := hN2 n0 (le_max_right N N2)
  have hc_pow_pos : 0 < (c : ℝ) ^ n0 := pow_pos (by linarith) n0
  have hge1 : 1 ≤ 2 * ((n0 : ℝ) + 1) ^ M / (c : ℝ) ^ n0 := by
    rw [one_le_div hc_pow_pos]; exact h1
  linarith

end OMA.S_mo_345324.Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345324.main) :=
  OMA.S_mo_345324.Proof.disproof_proof
