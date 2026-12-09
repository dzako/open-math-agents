import OMAStatements.S_mo_424553

namespace OMA_mo_424553

open scoped BigOperators
open Filter Topology OMA.S_mo_424553

private lemma tv_eq_one_sub_overlap {n : ℕ} (p q : Dist n) :
    tv n p q = 1 - overlap n p q := by
  unfold tv overlap
  have hab : ∀ i : Fin n, |p i - q i| = p i + q i - 2 * min (p i) (q i) := by
    intro i
    rcases le_total (p i) (q i) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  simp_rw [hab, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hp : ∑ i : Fin n, p i = 1 := p.2.2
  have hq : ∑ i : Fin n, q i = 1 := q.2.2
  rw [hp, hq]
  ring

private noncomputable def uniformDist {n : ℕ} (S : Finset (Fin n)) (hS : 0 < S.card) : Dist n :=
  ⟨fun i => if i ∈ S then (S.card : ℝ)⁻¹ else 0, by
    refine ⟨fun i => ?_, ?_⟩
    · dsimp only
      split_ifs
      · positivity
      · exact le_rfl
    · simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      have hne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hS)
      exact mul_inv_cancel₀ hne⟩

private lemma heavy_card_le {n : ℕ} (q : Dist n) {t : ℝ} (ht : 0 < t) :
    ((Finset.univ.filter (fun i : Fin n => t ≤ q i)).card : ℝ) ≤ 1 / t := by
  set H := Finset.univ.filter (fun i : Fin n => t ≤ q i)
  have hsum : (H.card : ℝ) * t ≤ ∑ i ∈ H, q i := by
    calc
      (H.card : ℝ) * t = ∑ _i ∈ H, t := by simp
      _ ≤ ∑ i ∈ H, q i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
  have hle1 : ∑ i ∈ H, q i ≤ 1 := by
    calc
      ∑ i ∈ H, q i ≤ ∑ i : Fin n, q i :=
        Finset.sum_le_univ_sum_of_nonneg fun i => q.2.1 i
      _ = 1 := q.2.2
  rw [le_div_iff₀ ht]
  exact le_trans hsum hle1

private lemma inter_card_ge_of_tv_le {n k : ℕ} (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ)
    (S : Finset (Fin n)) (hSc : S.card = k) (q : Dist n)
    (htv : tv n (uniformDist S (hSc ▸ hk)) q ≤ 1 - δ) :
    δ * (k : ℝ) / 2 ≤ ((S ∩ Finset.univ.filter (fun i : Fin n => δ / (2 * k) ≤ q i)).card : ℝ) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  set H := Finset.univ.filter (fun i : Fin n => δ / (2 * k) ≤ q i)
  have hov : δ ≤ overlap n (uniformDist S (hSc ▸ hk)) q := by
    rw [tv_eq_one_sub_overlap] at htv
    linarith
  have hov_eq : overlap n (uniformDist S (hSc ▸ hk)) q =
      ∑ i ∈ S, min ((k : ℝ)⁻¹) (q i) := by
    change ∑ i : Fin n, min (if i ∈ S then (S.card : ℝ)⁻¹ else 0) (q i) =
      ∑ i ∈ S, min ((k : ℝ)⁻¹) (q i)
    have h1 : ∀ i : Fin n,
        min (if i ∈ S then (S.card : ℝ)⁻¹ else 0) (q i) =
          if i ∈ S then min ((k : ℝ)⁻¹) (q i) else 0 := by
      intro i
      by_cases hi : i ∈ S
      · simp [hi, hSc]
      · simp [hi]
    simp_rw [h1]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hov_eq] at hov
  have hsplit : ∑ i ∈ S, min ((k : ℝ)⁻¹) (q i) =
      (∑ i ∈ S ∩ H, min ((k : ℝ)⁻¹) (q i)) + (∑ i ∈ S \ H, min ((k : ℝ)⁻¹) (q i)) := by
    have hun : S ∩ H ∪ S \ H = S := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    rw [← Finset.sum_union disjoint_inf_sdiff, hun]
  have h1 : ∑ i ∈ S ∩ H, min ((k : ℝ)⁻¹) (q i) ≤ ((S ∩ H).card : ℝ) / k := by
    calc
      ∑ i ∈ S ∩ H, min ((k : ℝ)⁻¹) (q i)
          ≤ ∑ _i ∈ S ∩ H, (k : ℝ)⁻¹ := Finset.sum_le_sum fun _ _ => min_le_left _ _
      _ = ((S ∩ H).card : ℝ) / k := by simp [div_eq_mul_inv]
  have h2 : ∑ i ∈ S \ H, min ((k : ℝ)⁻¹) (q i) ≤ δ / 2 := by
    calc
      ∑ i ∈ S \ H, min ((k : ℝ)⁻¹) (q i)
          ≤ ∑ _i ∈ S \ H, (δ / (2 * k)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hnot : ¬ (δ / (2 * k) ≤ q i) := by
              intro hle
              exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
            exact le_trans (min_le_right _ _) (le_of_lt (lt_of_not_ge hnot))
      _ = ((S \ H).card : ℝ) * (δ / (2 * k)) := by simp
      _ ≤ (k : ℝ) * (δ / (2 * k)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hle : (S \ H).card ≤ k := by
              rw [← hSc]
              exact Finset.card_le_card Finset.sdiff_subset
            exact_mod_cast hle
      _ = δ / 2 := by field_simp
  have h3 : δ / 2 ≤ ((S ∩ H).card : ℝ) / k := by linarith
  rw [le_div_iff₀ hkpos] at h3
  linarith

private lemma card_filter_inter_ge_le {n k r : ℕ} (H : Finset (Fin n)) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter
      (fun S => r ≤ (S ∩ H).card)).card ≤ H.card.choose r * (n - r).choose (k - r) := by
  have hsub : ((Finset.univ : Finset (Fin n)).powersetCard k).filter
      (fun S => r ≤ (S ∩ H).card) ⊆
      (H.powersetCard r).biUnion fun T =>
        ((Finset.univ \ T).powersetCard (k - r)).image fun U => T ∪ U := by
    intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    rcases Finset.exists_subset_card_eq hS.2 with ⟨T, hTSH, hTcard⟩
    rw [Finset.mem_biUnion]
    refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hTSH Finset.inter_subset_right, hTcard⟩, ?_⟩
    rw [Finset.mem_image]
    have hTS : T ⊆ S := Finset.Subset.trans hTSH Finset.inter_subset_left
    refine ⟨S \ T, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.union_sdiff_of_subset hTS⟩
    · intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨Finset.mem_univ _, hx.2⟩
    · rw [Finset.card_sdiff_of_subset hTS, hS.1.2, hTcard]
  calc
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => r ≤ (S ∩ H).card)).card
        ≤ ((H.powersetCard r).biUnion fun T =>
            ((Finset.univ \ T).powersetCard (k - r)).image fun U => T ∪ U).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ T ∈ H.powersetCard r,
          (((Finset.univ \ T).powersetCard (k - r)).image fun U => T ∪ U).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ T ∈ H.powersetCard r, ((Finset.univ \ T).powersetCard (k - r)).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = ∑ _T ∈ H.powersetCard r, (n - r).choose (k - r) := by
          refine Finset.sum_congr rfl fun T hT => ?_
          rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ T),
            Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp hT).2]
    _ = H.card.choose r * (n - r).choose (k - r) := by
          simp [Finset.card_powersetCard]

private lemma choose_le_pow (m r : ℕ) : m.choose r ≤ m ^ r := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    cases m with
    | zero => simp
    | succ m =>
      have h1 : (r + 1) * (m + 1).choose (r + 1) = (m + 1) * m.choose r := by
        have h := Nat.add_one_mul_choose_eq m r
        linarith
      have h2 : (m + 1).choose (r + 1) ≤ (m + 1) * m.choose r := by
        calc
          (m + 1).choose (r + 1) ≤ (r + 1) * (m + 1).choose (r + 1) :=
            Nat.le_mul_of_pos_left _ (Nat.succ_pos r)
          _ = (m + 1) * m.choose r := h1
      calc
        (m + 1).choose (r + 1) ≤ (m + 1) * m.choose r := h2
        _ ≤ (m + 1) * m ^ r := Nat.mul_le_mul_left _ (ih m)
        _ ≤ (m + 1) * (m + 1) ^ r :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ m) r)
        _ = (m + 1) ^ (r + 1) := by rw [pow_succ']

private lemma choose_ratio_lower (n k r : ℕ) (hrk : r ≤ k) (hkn : k ≤ n) :
    (n - r) ^ r * (n - r).choose (k - r) ≤ k ^ r * n.choose k := by
  induction r generalizing n k with
  | zero => simp
  | succ r ih =>
    have hn1 : 1 ≤ n := by omega
    have hk1 : 1 ≤ k := by omega
    have hrk' : r ≤ k - 1 := by omega
    have hkn' : k - 1 ≤ n - 1 := by omega
    have hstep : n * (n - 1).choose (k - 1) = k * n.choose k := by
      have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      have hn' : n - 1 + 1 = n := Nat.sub_add_cancel hn1
      have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk1
      rw [hn', hk'] at h
      linarith
    have hsub1 : n - 1 - r = n - (r + 1) := by omega
    have hsub2 : k - 1 - r = k - (r + 1) := by omega
    have hih := ih (n - 1) (k - 1) hrk' hkn'
    rw [hsub1, hsub2] at hih
    calc
      (n - (r + 1)) ^ (r + 1) * (n - (r + 1)).choose (k - (r + 1))
          = (n - (r + 1)) * ((n - (r + 1)) ^ r * (n - (r + 1)).choose (k - (r + 1))) := by
              rw [pow_succ', mul_assoc]
      _ ≤ n * ((k - 1) ^ r * (n - 1).choose (k - 1)) :=
            Nat.mul_le_mul (Nat.sub_le _ _) hih
      _ = (k - 1) ^ r * (n * (n - 1).choose (k - 1)) := by ring
      _ = (k - 1) ^ r * (k * n.choose k) := by rw [hstep]
      _ ≤ k ^ r * (k * n.choose k) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le k 1) r)
      _ = k ^ (r + 1) * n.choose k := by rw [pow_succ]; ring

private lemma tendsto_log_rpow_div_self (p : ℝ) (hp : 0 < p) :
    Tendsto (fun x : ℝ => (Real.log x) ^ p / x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / p)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (one_div_pos.mpr hp)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ => (Real.log x / x ^ (1 / p)) ^ p) atTop (𝓝 ((0 : ℝ) ^ p)) := by
    have hcont : ContinuousAt (fun t : ℝ => t ^ p) 0 :=
      Real.continuousAt_rpow_const 0 p (Or.inr hp.le)
    exact hcont.tendsto.comp h1
  rw [Real.zero_rpow hp.ne'] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx.le
  have hxpos : 0 < x := lt_trans zero_lt_one hx
  rw [Real.div_rpow hlog (Real.rpow_pos_of_pos hxpos _).le,
    ← Real.rpow_mul hxpos.le, one_div_mul_cancel hp.ne', Real.rpow_one]

private theorem main_proof : type_of% @OMA.S_mo_424553.main := by
  intro α hα d
  set r : ℕ := d + 1
  have hr_pos : 0 < r := Nat.succ_pos d
  have hr_real : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  have hlim : Tendsto (fun x : ℝ => (Real.log x) ^ (3 * α * (r : ℝ)) / x) atTop (𝓝 0) :=
    tendsto_log_rpow_div_self (3 * α * r) (by positivity)
  have hlim1 : Tendsto (fun x : ℝ => (Real.log x) ^ α / x) atTop (𝓝 0) :=
    tendsto_log_rpow_div_self α hα
  set B : ℝ := (2 : ℝ) ^ r * ((18 * (r : ℝ) ^ 2) ^ r)
  have hB_pos : 0 < B := by positivity
  have hev1 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (3 * α * (r : ℝ)) / x < 1 / B :=
    hlim.eventually (Iio_mem_nhds (one_div_pos.mpr hB_pos))
  have hev2 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ α / x < 1 / (4 * (r : ℝ)) :=
    hlim1.eventually (Iio_mem_nhds (by positivity))
  have hev : ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ (3 * α * (r : ℝ)) / x < 1 / B ∧
      (Real.log x) ^ α / x < 1 / (4 * (r : ℝ)) ∧
      max 3 (2 * (r : ℝ)) ≤ x := by
    filter_upwards [hev1, hev2, eventually_ge_atTop (max 3 (2 * (r : ℝ)))] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  rcases eventually_atTop.mp hev with ⟨X, hX⟩
  refine ⟨Nat.ceil X + 3, ?_⟩
  intro n hn C hC
  have hn_ge_X : X ≤ (n : ℝ) := by
    have h1 : X ≤ Nat.ceil X := Nat.le_ceil X
    have h2 : (Nat.ceil X : ℝ) ≤ n := by exact_mod_cast (by omega : Nat.ceil X ≤ n)
    linarith
  rcases hX (n : ℝ) hn_ge_X with ⟨hbound1, hbound2, hn_ge_max⟩
  have hn3 : (3 : ℝ) ≤ n := le_trans (le_max_left _ _) hn_ge_max
  have hn2r : 2 * (r : ℝ) ≤ n := le_trans (le_max_right _ _) hn_ge_max
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlog_gt1 : 1 < Real.log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hn_pos]
    have hexp : Real.exp 1 < 3 := by
      linarith [Real.exp_one_lt_d9]
    linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_trans zero_lt_one hlog_gt1
  set δ : ℝ := (Real.log (n : ℝ)) ^ (-α)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hlog_pos _
  have hδ_inv : δ⁻¹ = (Real.log (n : ℝ)) ^ α := by
    simp [δ, Real.rpow_neg hlog_pos.le]
  have hlog_α_gt1 : 1 ≤ (Real.log (n : ℝ)) ^ α :=
    Real.one_le_rpow hlog_gt1.le hα.le
  set k : ℕ := Nat.ceil (2 * (r : ℝ) / δ)
  have hk_ge : 2 * (r : ℝ) / δ ≤ (k : ℝ) := Nat.le_ceil _
  have hk_le : (k : ℝ) ≤ 2 * (r : ℝ) / δ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hk_le_3 : (k : ℝ) ≤ 3 * (r : ℝ) * (Real.log (n : ℝ)) ^ α := by
    have h1 : 2 * (r : ℝ) / δ = 2 * (r : ℝ) * (Real.log (n : ℝ)) ^ α := by
      rw [div_eq_mul_inv, hδ_inv]
    have h2 : (1 : ℝ) ≤ (r : ℝ) * (Real.log (n : ℝ)) ^ α := by
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr_pos
      nlinarith
    linarith
  have hk_ge_r : r ≤ k := by
    have h1 : (r : ℝ) ≤ (k : ℝ) := by
      have h2 : 2 * (r : ℝ) / δ = 2 * (r : ℝ) * (Real.log (n : ℝ)) ^ α := by
        rw [div_eq_mul_inv, hδ_inv]
      nlinarith
    exact_mod_cast h1
  have hk_pos : 0 < k := lt_of_lt_of_le hr_pos hk_ge_r
  have hk_le_n : k ≤ n := by
    have h1 : (k : ℝ) ≤ (n : ℝ) := by
      have h2 : (Real.log (n : ℝ)) ^ α < (n : ℝ) / (4 * (r : ℝ)) := by
        rw [div_lt_iff₀ hn_pos] at hbound2
        have h3 : 1 / (4 * (r : ℝ)) * (n : ℝ) = (n : ℝ) / (4 * (r : ℝ)) := by ring
        linarith
      have h3 : 3 * (r : ℝ) * (Real.log (n : ℝ)) ^ α ≤ 3 * (r : ℝ) * ((n : ℝ) / (4 * (r : ℝ))) :=
        mul_le_mul_of_nonneg_left h2.le (by positivity)
      have h4 : 3 * (r : ℝ) * ((n : ℝ) / (4 * (r : ℝ))) = 3 / 4 * (n : ℝ) := by field_simp
      linarith
    exact_mod_cast h1
  set M : ℕ := Nat.floor (2 * (k : ℝ) / δ)
  have hM_le : (M : ℝ) ≤ 6 * (r : ℝ) * (Real.log (n : ℝ)) ^ (2 * α) := by
    have h1 : (M : ℝ) ≤ 2 * (k : ℝ) / δ := Nat.floor_le (by positivity)
    have h2 : 2 * (k : ℝ) / δ = 2 * (k : ℝ) * (Real.log (n : ℝ)) ^ α := by
      rw [div_eq_mul_inv, hδ_inv]
    have h3 : (Real.log (n : ℝ)) ^ α * (Real.log (n : ℝ)) ^ α = (Real.log (n : ℝ)) ^ (2 * α) := by
      rw [← Real.rpow_add hlog_pos]
      ring_nf
    calc
      (M : ℝ) ≤ 2 * (k : ℝ) * (Real.log (n : ℝ)) ^ α := by linarith
      _ ≤ 2 * (3 * (r : ℝ) * (Real.log (n : ℝ)) ^ α) * (Real.log (n : ℝ)) ^ α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le_3 zero_le_two)
            (Real.rpow_pos_of_pos hlog_pos _).le
      _ = 6 * (r : ℝ) * ((Real.log (n : ℝ)) ^ α * (Real.log (n : ℝ)) ^ α) := by ring
      _ = 6 * (r : ℝ) * (Real.log (n : ℝ)) ^ (2 * α) := by rw [h3]
  -- Counting k-element subsets covered by C
  have hcover_sets :
      (Finset.univ : Finset (Fin n)).powersetCard k ⊆
        C.biUnion fun q =>
          ((Finset.univ : Finset (Fin n)).powersetCard k).filter fun S =>
            r ≤ (S ∩ Finset.univ.filter (fun i : Fin n => δ / (2 * k) ≤ q i)).card := by
    intro S hS
    have hSc : S.card = k := (Finset.mem_powersetCard.mp hS).2
    rcases hC (uniformDist S (hSc ▸ hk_pos)) with ⟨q, hqC, htv⟩
    rw [Finset.mem_biUnion]
    refine ⟨q, hqC, Finset.mem_filter.mpr ⟨hS, ?_⟩⟩
    have hinter := inter_card_ge_of_tv_le hk_pos hδ_pos S hSc q htv
    have hr_le_dk : (r : ℝ) ≤ δ * (k : ℝ) / 2 := by
      have h1 : 2 * (r : ℝ) ≤ (k : ℝ) * δ := (div_le_iff₀ hδ_pos).mp hk_ge
      linarith
    exact_mod_cast le_trans hr_le_dk hinter
  have hcard_choose : n.choose k ≤ C.card * (M ^ r * (n - r).choose (k - r)) := by
    calc
      n.choose k = ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
            simp [Finset.card_powersetCard]
      _ ≤ (C.biUnion fun q =>
            ((Finset.univ : Finset (Fin n)).powersetCard k).filter fun S =>
              r ≤ (S ∩ Finset.univ.filter (fun i : Fin n => δ / (2 * k) ≤ q i)).card).card :=
            Finset.card_le_card hcover_sets
      _ ≤ ∑ q ∈ C,
            (((Finset.univ : Finset (Fin n)).powersetCard k).filter fun S =>
              r ≤ (S ∩ Finset.univ.filter (fun i : Fin n => δ / (2 * k) ≤ q i)).card).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ C, (M ^ r * (n - r).choose (k - r)) := by
            refine Finset.sum_le_sum fun q _ => ?_
            set H := Finset.univ.filter (fun i : Fin n => δ / (2 * k) ≤ q i)
            have hH_le_M : H.card ≤ M := by
              have h1 := heavy_card_le q (by positivity : 0 < δ / (2 * (k : ℝ)))
              have h2 : 1 / (δ / (2 * (k : ℝ))) = 2 * (k : ℝ) / δ := by field_simp
              rw [h2] at h1
              exact Nat.le_floor h1
            calc
              (((Finset.univ : Finset (Fin n)).powersetCard k).filter
                  fun S => r ≤ (S ∩ H).card).card
                  ≤ H.card.choose r * (n - r).choose (k - r) :=
                    card_filter_inter_ge_le H
              _ ≤ H.card ^ r * (n - r).choose (k - r) :=
                    Nat.mul_le_mul_right _ (choose_le_pow _ _)
              _ ≤ M ^ r * (n - r).choose (k - r) :=
                    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hH_le_M r)
      _ = C.card * (M ^ r * (n - r).choose (k - r)) := by simp
  have hmain_nat : (n - r) ^ r ≤ C.card * (k * M) ^ r := by
    have hch_pos : 0 < (n - r).choose (k - r) :=
      Nat.choose_pos (Nat.sub_le_sub_right hk_le_n r)
    have h1 := choose_ratio_lower n k r hk_ge_r hk_le_n
    have h2 : (n - r) ^ r * (n - r).choose (k - r) ≤
        (C.card * (k * M) ^ r) * (n - r).choose (k - r) := by
      calc
        (n - r) ^ r * (n - r).choose (k - r)
            ≤ k ^ r * n.choose k := h1
        _ ≤ k ^ r * (C.card * (M ^ r * (n - r).choose (k - r))) :=
              Nat.mul_le_mul_left _ hcard_choose
        _ = (C.card * (k * M) ^ r) * (n - r).choose (k - r) := by
              rw [mul_pow]; ring
    exact Nat.le_of_mul_le_mul_right h2 hch_pos
  have hM_pos : 0 < M := by
    have h1 : (1 : ℝ) ≤ 2 * (k : ℝ) / δ := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
      have h2 : 2 * (k : ℝ) / δ = 2 * (k : ℝ) * (Real.log (n : ℝ)) ^ α := by
        rw [div_eq_mul_inv, hδ_inv]
      nlinarith
    exact Nat.floor_pos.mpr h1
  have hkM_pos : 0 < (k * M) ^ r := pow_pos (Nat.mul_pos hk_pos hM_pos) r
  -- Now show n^d * (k * M)^r ≤ (n - r)^r in ℝ, hence in ℕ
  have hreal_ineq : (n : ℝ) ^ d * ((k * M : ℕ) : ℝ) ^ r ≤ ((n - r : ℕ) : ℝ) ^ r := by
    have hnr_ge : (n : ℝ) / 2 ≤ ((n - r : ℕ) : ℝ) := by
      have hrn : r ≤ n := le_trans hk_ge_r hk_le_n
      rw [Nat.cast_sub hrn]
      linarith
    have hnr_pow : (n : ℝ) ^ r / (2 : ℝ) ^ r ≤ ((n - r : ℕ) : ℝ) ^ r := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (by positivity) hnr_ge r
    have hkM_le : ((k * M : ℕ) : ℝ) ≤ 18 * (r : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (3 * α) := by
      push_cast
      have h3 : (Real.log (n : ℝ)) ^ α * (Real.log (n : ℝ)) ^ (2 * α) =
          (Real.log (n : ℝ)) ^ (3 * α) := by
        rw [← Real.rpow_add hlog_pos]
        ring_nf
      calc
        (k : ℝ) * (M : ℝ)
            ≤ (3 * (r : ℝ) * (Real.log (n : ℝ)) ^ α) *
                (6 * (r : ℝ) * (Real.log (n : ℝ)) ^ (2 * α)) :=
              mul_le_mul hk_le_3 hM_le (Nat.cast_nonneg M) (by positivity)
        _ = 18 * (r : ℝ) ^ 2 * ((Real.log (n : ℝ)) ^ α * (Real.log (n : ℝ)) ^ (2 * α)) := by ring
        _ = 18 * (r : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (3 * α) := by rw [h3]
    have hkM_pow : ((k * M : ℕ) : ℝ) ^ r ≤
        (18 * (r : ℝ) ^ 2) ^ r * (Real.log (n : ℝ)) ^ (3 * α * (r : ℝ)) := by
      calc
        ((k * M : ℕ) : ℝ) ^ r
            ≤ (18 * (r : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (3 * α)) ^ r :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hkM_le r
        _ = (18 * (r : ℝ) ^ 2) ^ r * ((Real.log (n : ℝ)) ^ (3 * α)) ^ r := mul_pow _ _ r
        _ = (18 * (r : ℝ) ^ 2) ^ r * (Real.log (n : ℝ)) ^ (3 * α * (r : ℝ)) := by
              rw [← Real.rpow_natCast ((Real.log (n : ℝ)) ^ (3 * α)) r,
                ← Real.rpow_mul hlog_pos.le]
    have hlog_lt : (Real.log (n : ℝ)) ^ (3 * α * (r : ℝ)) ≤ (n : ℝ) / B := by
      have h1 : (Real.log (n : ℝ)) ^ (3 * α * (r : ℝ)) < 1 / B * (n : ℝ) :=
        (div_lt_iff₀ hn_pos).mp hbound1
      linarith [show 1 / B * (n : ℝ) = (n : ℝ) / B by ring]
    have hstep1 : ((k * M : ℕ) : ℝ) ^ r ≤ (n : ℝ) / (2 : ℝ) ^ r := by
      calc
        ((k * M : ℕ) : ℝ) ^ r
            ≤ (18 * (r : ℝ) ^ 2) ^ r * (Real.log (n : ℝ)) ^ (3 * α * (r : ℝ)) := hkM_pow
        _ ≤ (18 * (r : ℝ) ^ 2) ^ r * ((n : ℝ) / B) :=
              mul_le_mul_of_nonneg_left hlog_lt (by positivity)
        _ = (n : ℝ) / (2 : ℝ) ^ r := by
              dsimp only [B]
              field_simp
    calc
      (n : ℝ) ^ d * ((k * M : ℕ) : ℝ) ^ r
          ≤ (n : ℝ) ^ d * ((n : ℝ) / (2 : ℝ) ^ r) :=
            mul_le_mul_of_nonneg_left hstep1 (by positivity)
      _ = (n : ℝ) ^ r / (2 : ℝ) ^ r := by
            dsimp only [r]
            rw [pow_succ]
            ring
      _ ≤ ((n - r : ℕ) : ℝ) ^ r := hnr_pow
  have hnat_ineq : n ^ d * (k * M) ^ r ≤ (n - r) ^ r := by
    exact_mod_cast hreal_ineq
  exact Nat.le_of_mul_le_mul_right (le_trans hnat_ineq hmain_nat) hkM_pos

end OMA_mo_424553

theorem OMA.solution : type_of% @OMA.S_mo_424553.main := OMA_mo_424553.main_proof
