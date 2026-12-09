import OMAStatements.S_mo_255240

open Set Finset

namespace OMA.S_mo_255240_Proof

private def l1Mat {n : ℕ} (p : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, |p i j|

private def l1Vec {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, |u i|

private def Tmap {n : ℕ} (x : Fin n → ℝ) (p : Fin n → Fin n → ℝ) :
    (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun i => ∑ j, p i j, fun j => ∑ i, p i j, fun i => ∑ j, p i j * x j)

private def l1Out {n : ℕ} (z : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  l1Vec z.1 + l1Vec z.2.1 + l1Vec z.2.2

private lemma continuous_l1Mat {n : ℕ} : Continuous (l1Mat (n := n)) := by
  unfold l1Mat
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact continuous_abs.comp ((continuous_apply j).comp (continuous_apply i))

private lemma continuous_l1Vec {n : ℕ} : Continuous (l1Vec (n := n)) := by
  unfold l1Vec
  exact continuous_finsetSum _ fun i _ => continuous_abs.comp (continuous_apply i)

private lemma continuous_Tmap {n : ℕ} (x : Fin n → ℝ) : Continuous (Tmap x) := by
  unfold Tmap
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
  · refine continuous_pi fun i => continuous_finsetSum _ fun j _ => ?_
    exact (continuous_apply j).comp (continuous_apply i)
  · refine continuous_pi fun j => continuous_finsetSum _ fun i _ => ?_
    exact (continuous_apply j).comp (continuous_apply i)
  · refine continuous_pi fun i => continuous_finsetSum _ fun j _ => ?_
    exact Continuous.mul ((continuous_apply j).comp (continuous_apply i)) continuous_const

private lemma continuous_l1Out {n : ℕ} : Continuous (l1Out (n := n)) := by
  unfold l1Out
  exact ((continuous_l1Vec.comp continuous_fst).add
    (continuous_l1Vec.comp (continuous_fst.comp continuous_snd))).add
    (continuous_l1Vec.comp (continuous_snd.comp continuous_snd))

private lemma l1Mat_nonneg {n : ℕ} (p : Fin n → Fin n → ℝ) : 0 ≤ l1Mat p :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma l1Mat_eq_zero_iff {n : ℕ} (p : Fin n → Fin n → ℝ) :
    l1Mat p = 0 ↔ p = 0 := by
  constructor
  · intro h
    funext i j
    have hi : ∑ j' : Fin n, |p i j'| = 0 := by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        Finset.sum_nonneg fun l _ => abs_nonneg (p k l))).mp h i (Finset.mem_univ i)
      exact h0
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => abs_nonneg (p i l))).mp
      hi j (Finset.mem_univ j)
    exact abs_eq_zero.mp hj
  · rintro rfl
    simp [l1Mat]

private lemma l1Out_eq_zero_iff {n : ℕ} (z : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) :
    l1Out z = 0 ↔ z = 0 := by
  rcases z with ⟨a, b, m⟩
  have ha : 0 ≤ l1Vec a := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb : 0 ≤ l1Vec b := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hm : 0 ≤ l1Vec m := Finset.sum_nonneg fun _ _ => abs_nonneg _
  constructor
  · intro h
    have ha0 : l1Vec a = 0 := by unfold l1Out at h; linarith
    have hb0 : l1Vec b = 0 := by unfold l1Out at h; linarith
    have hm0 : l1Vec m = 0 := by unfold l1Out at h; linarith
    have hfa : a = 0 := by
      funext i
      exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => abs_nonneg (a k))).mp ha0 i (Finset.mem_univ i))
    have hfb : b = 0 := by
      funext i
      exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => abs_nonneg (b k))).mp hb0 i (Finset.mem_univ i))
    have hfm : m = 0 := by
      funext i
      exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => abs_nonneg (m k))).mp hm0 i (Finset.mem_univ i))
    simp [hfa, hfb, hfm]
  · intro h
    rw [h]
    simp [l1Out, l1Vec]

private lemma Tmap_smul {n : ℕ} (x : Fin n → ℝ) (t : ℝ) (p : Fin n → Fin n → ℝ) :
    Tmap x (t • p) = t • Tmap x p := by
  unfold Tmap
  ext i
  · simp [← Finset.mul_sum]
  · simp [← Finset.mul_sum]
  · simp [mul_assoc, ← Finset.mul_sum]

private lemma Tmap_add {n : ℕ} (x : Fin n → ℝ) (p q : Fin n → Fin n → ℝ) :
    Tmap x (p + q) = Tmap x p + Tmap x q := by
  unfold Tmap
  ext i
  · simp [Finset.sum_add_distrib]
  · simp [Finset.sum_add_distrib]
  · simp [add_mul, Finset.sum_add_distrib]

private lemma Tmap_sub {n : ℕ} (x : Fin n → ℝ) (p q : Fin n → Fin n → ℝ) :
    Tmap x (p - q) = Tmap x p - Tmap x q := by
  unfold Tmap
  ext i
  · simp [Finset.sum_sub_distrib]
  · simp [Finset.sum_sub_distrib]
  · simp [sub_mul, Finset.sum_sub_distrib]

private lemma l1Mat_smul {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (p : Fin n → Fin n → ℝ) :
    l1Mat (t • p) = t * l1Mat p := by
  unfold l1Mat
  simp [abs_mul, abs_of_nonneg ht, ← Finset.mul_sum]

private lemma l1Out_smul {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (z : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) :
    l1Out (t • z) = t * l1Out z := by
  rcases z with ⟨a, b, m⟩
  unfold l1Out l1Vec
  simp [abs_mul, abs_of_nonneg ht, ← Finset.mul_sum, mul_add]

private lemma isCompact_M {n : ℕ} (x α β : Fin n → ℝ) (_hα : OMA.S_mo_255240.IsProb α) :
    IsCompact (OMA.S_mo_255240.M x α β) := by
  have hsub : OMA.S_mo_255240.M x α β ⊆
      Set.pi Set.univ fun i => Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) (α i) := by
    intro p hp i _ j _
    refine ⟨hp.2.2.1 i j, ?_⟩
    rw [← hp.1 i]
    exact Finset.single_le_sum (fun k _ => hp.2.2.1 i k) (Finset.mem_univ j)
  have hbox : IsCompact (Set.pi Set.univ fun i : Fin n =>
      Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) (α i)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hclosed : IsClosed (OMA.S_mo_255240.M x α β) := by
    have heq : OMA.S_mo_255240.M x α β =
        (⋂ i : Fin n, {p | ∑ j, p i j = α i}) ∩
        (⋂ j : Fin n, {p | ∑ i, p i j = β j}) ∩
        (⋂ i : Fin n, ⋂ j : Fin n, {p | 0 ≤ p i j}) ∩
        (⋂ i : Fin n, {p | ∑ j, p i j * x j = α i * x i}) := by
      ext p
      simp [OMA.S_mo_255240.M, and_assoc]
    rw [heq]
    refine (((isClosed_iInter fun i => isClosed_eq
      (continuous_finsetSum _ fun j _ => (continuous_apply j).comp (continuous_apply i))
      continuous_const).inter
      (isClosed_iInter fun j => isClosed_eq
        (continuous_finsetSum _ fun i _ => (continuous_apply j).comp (continuous_apply i))
        continuous_const)).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le continuous_const
        ((continuous_apply j).comp (continuous_apply i)))).inter
      (isClosed_iInter fun i => isClosed_eq
        (continuous_finsetSum _ fun j _ =>
          Continuous.mul ((continuous_apply j).comp (continuous_apply i)) continuous_const)
        continuous_const)
  exact hbox.of_isClosed_subset hclosed hsub

private def cone {n : ℕ} (σ : Fin n → Fin n → Fin 3) : Set (Fin n → Fin n → ℝ) :=
  {v | ∀ i j,
    (σ i j = 0 → v i j = 0) ∧
    (σ i j = 1 → 0 ≤ v i j) ∧
    (σ i j = 2 → v i j ≤ 0)}

private def unitCone {n : ℕ} (σ : Fin n → Fin n → Fin 3) : Set (Fin n → Fin n → ℝ) :=
  cone σ ∩ {v | l1Mat v = 1}

private lemma isCompact_unitCone {n : ℕ} (σ : Fin n → Fin n → Fin 3) :
    IsCompact (unitCone σ) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin n =>
      Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : unitCone σ ⊆ Set.pi Set.univ fun _ : Fin n =>
      Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 1 := by
    intro v hv i _ j _
    have hle : |v i j| ≤ 1 := by
      rw [← hv.2]
      calc |v i j| ≤ ∑ j' : Fin n, |v i j'| :=
            Finset.single_le_sum (fun l _ => abs_nonneg (v i l)) (Finset.mem_univ j)
        _ ≤ ∑ i' : Fin n, ∑ j' : Fin n, |v i' j'| :=
            Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => abs_nonneg (v k l))
              (Finset.mem_univ i)
    exact abs_le.mp hle
  have hclosed_cone : IsClosed (cone σ) := by
    have heq : cone σ = ⋂ i : Fin n, ⋂ j : Fin n,
        {v : Fin n → Fin n → ℝ |
          (σ i j = 0 → v i j = 0) ∧
          (σ i j = 1 → 0 ≤ v i j) ∧
          (σ i j = 2 → v i j ≤ 0)} := by
      ext v
      simp [cone]
    rw [heq]
    refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    have hc : Continuous (fun v : Fin n → Fin n → ℝ => v i j) :=
      (continuous_apply j).comp (continuous_apply i)
    have h1 : IsClosed {v : Fin n → Fin n → ℝ | σ i j = 0 → v i j = 0} := by
      by_cases h : σ i j = 0
      · simp [h]
        exact isClosed_eq hc continuous_const
      · simp [h]
    have h2 : IsClosed {v : Fin n → Fin n → ℝ | σ i j = 1 → 0 ≤ v i j} := by
      by_cases h : σ i j = 1
      · simp [h]
        exact isClosed_le continuous_const hc
      · simp [h]
    have h3 : IsClosed {v : Fin n → Fin n → ℝ | σ i j = 2 → v i j ≤ 0} := by
      by_cases h : σ i j = 2
      · simp [h]
        exact isClosed_le hc continuous_const
      · simp [h]
    exact h1.inter (h2.inter h3)
  have hclosed_u : IsClosed (unitCone σ) :=
    hclosed_cone.inter (isClosed_eq continuous_l1Mat continuous_const)
  exact hbox.of_isClosed_subset hclosed_u hsub

private lemma exists_hoffman_const {n : ℕ} (x : Fin n → ℝ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (σ : Fin n → Fin n → Fin 3),
      (∀ w ∈ cone σ, Tmap x w = 0 → w = 0) →
      ∀ d ∈ cone σ, l1Mat d ≤ H * l1Out (Tmap x d) := by
  classical
  have hper : ∀ σ : Fin n → Fin n → Fin 3,
      ∃ Hσ : ℝ, 0 ≤ Hσ ∧
        ((∀ w ∈ cone σ, Tmap x w = 0 → w = 0) →
          ∀ d ∈ cone σ, l1Mat d ≤ Hσ * l1Out (Tmap x d)) := by
    intro σ
    by_cases hker : ∀ w ∈ cone σ, Tmap x w = 0 → w = 0
    · by_cases hne : (unitCone σ).Nonempty
      · obtain ⟨v0, hv0_mem, hv0_min⟩ :=
          (isCompact_unitCone σ).exists_isMinOn hne (continuous_l1Out.comp (continuous_Tmap x)).continuousOn
        set m : ℝ := l1Out (Tmap x v0)
        have hm_pos : 0 < m := by
          have hm_nn : 0 ≤ m := by
            unfold m l1Out l1Vec
            exact add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (Finset.sum_nonneg fun _ _ => abs_nonneg _))
              (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          rcases lt_or_eq_of_le hm_nn with hpos | heq
          · exact hpos
          · exfalso
            have hT0 : Tmap x v0 = 0 := (l1Out_eq_zero_iff _).mp heq.symm
            have hv0_0 : v0 = 0 := hker v0 hv0_mem.1 hT0
            have h1 : l1Mat v0 = 1 := hv0_mem.2
            rw [hv0_0] at h1
            simp [l1Mat] at h1
        refine ⟨m⁻¹, inv_nonneg.mpr (le_of_lt hm_pos), fun _ d hd => ?_⟩
        by_cases hd0 : l1Mat d = 0
        · rw [hd0]
          exact mul_nonneg (inv_nonneg.mpr (le_of_lt hm_pos)) (by
            unfold l1Out l1Vec
            exact add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (Finset.sum_nonneg fun _ _ => abs_nonneg _))
              (Finset.sum_nonneg fun _ _ => abs_nonneg _))
        · have hd_pos : 0 < l1Mat d := lt_of_le_of_ne (l1Mat_nonneg d) (Ne.symm hd0)
          let u : Fin n → Fin n → ℝ := (l1Mat d)⁻¹ • d
          have hu_cone : u ∈ cone σ := by
            intro i j
            have hinv_nn : 0 ≤ (l1Mat d)⁻¹ := inv_nonneg.mpr (le_of_lt hd_pos)
            refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_⟩
            · simp [u, (hd i j).1 h0]
            · exact mul_nonneg hinv_nn ((hd i j).2.1 h1)
            · exact mul_nonpos_of_nonneg_of_nonpos hinv_nn ((hd i j).2.2 h2)
          have hu_l1 : l1Mat u = 1 := by
            rw [l1Mat_smul (inv_nonneg.mpr (le_of_lt hd_pos)), inv_mul_cancel₀ (ne_of_gt hd_pos)]
          have hm_le : m ≤ l1Out (Tmap x u) := hv0_min ⟨hu_cone, hu_l1⟩
          rw [Tmap_smul, l1Out_smul (inv_nonneg.mpr (le_of_lt hd_pos))] at hm_le
          have h1 : m * l1Mat d ≤ l1Out (Tmap x d) := by
            have := mul_le_mul_of_nonneg_right hm_le (le_of_lt hd_pos)
            rwa [mul_comm ((l1Mat d)⁻¹), mul_assoc, inv_mul_cancel₀ (ne_of_gt hd_pos), mul_one] at this
          have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hm_pos))
          rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hm_pos), one_mul] at h2
      · refine ⟨0, le_rfl, fun _ d hd => ?_⟩
        by_cases hd0 : l1Mat d = 0
        · rw [hd0, zero_mul]
        · exfalso
          have hd_pos : 0 < l1Mat d := lt_of_le_of_ne (l1Mat_nonneg d) (Ne.symm hd0)
          let u : Fin n → Fin n → ℝ := (l1Mat d)⁻¹ • d
          have hu_cone : u ∈ cone σ := by
            intro i j
            have hinv_nn : 0 ≤ (l1Mat d)⁻¹ := inv_nonneg.mpr (le_of_lt hd_pos)
            refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_⟩
            · simp [u, (hd i j).1 h0]
            · exact mul_nonneg hinv_nn ((hd i j).2.1 h1)
            · exact mul_nonpos_of_nonneg_of_nonpos hinv_nn ((hd i j).2.2 h2)
          have hu_l1 : l1Mat u = 1 := by
            rw [l1Mat_smul (inv_nonneg.mpr (le_of_lt hd_pos)), inv_mul_cancel₀ (ne_of_gt hd_pos)]
          exact hne ⟨u, hu_cone, hu_l1⟩
    · exact ⟨0, le_rfl, fun h => absurd h hker⟩
  choose Hσ hHσ_nn hHσ using hper
  let H : ℝ := ∑ σ : Fin n → Fin n → Fin 3, Hσ σ
  refine ⟨H, Finset.sum_nonneg fun σ _ => hHσ_nn σ, fun σ hker d hd => ?_⟩
  have hle : Hσ σ ≤ H :=
    Finset.single_le_sum (fun τ _ => hHσ_nn τ) (Finset.mem_univ σ)
  have hout_nn : 0 ≤ l1Out (Tmap x d) := by
    unfold l1Out l1Vec
    exact add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  exact le_trans (hHσ σ hker d hd) (mul_le_mul_of_nonneg_right hle hout_nn)

private lemma hoffman_projection {n : ℕ} (x : Fin n → ℝ) {H : ℝ}
    (hH : ∀ (σ : Fin n → Fin n → Fin 3),
      (∀ w ∈ cone σ, Tmap x w = 0 → w = 0) →
      ∀ d ∈ cone σ, l1Mat d ≤ H * l1Out (Tmap x d))
    {α β α' β' : Fin n → ℝ}
    (hα' : OMA.S_mo_255240.IsProb α')
    (hne' : (OMA.S_mo_255240.M x α' β').Nonempty)
    {p : Fin n → Fin n → ℝ} (hp : p ∈ OMA.S_mo_255240.M x α β) :
    ∃ q' ∈ OMA.S_mo_255240.M x α' β',
      l1Mat (p - q') ≤ H * l1Out (Tmap x p - Tmap x q') := by
  classical
  have hcont : Continuous (fun q : Fin n → Fin n → ℝ => l1Mat (p - q)) :=
    continuous_l1Mat.comp (continuous_const.sub continuous_id)
  obtain ⟨q', hq'_mem, hq'_min⟩ :=
    (isCompact_M x α' β' hα').exists_isMinOn hne' hcont.continuousOn
  refine ⟨q', hq'_mem, ?_⟩
  set d : Fin n → Fin n → ℝ := p - q'
  let σ : Fin n → Fin n → Fin 3 := fun i j =>
    if d i j = 0 then 0 else if 0 < d i j then 1 else 2
  have hd_cone : d ∈ cone σ := by
    intro i j
    refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_⟩
    · by_contra hne
      by_cases hpos : 0 < d i j
      · simp [σ, hne, hpos] at h0
      · simp [σ, hne, hpos] at h0
    · by_cases hzero : d i j = 0
      · simp [σ, hzero] at h1
      · by_cases hpos : 0 < d i j
        · exact le_of_lt hpos
        · simp [σ, hzero, hpos] at h1
    · by_cases hzero : d i j = 0
      · simp [σ, hzero] at h2
      · by_cases hpos : 0 < d i j
        · simp [σ, hzero, hpos] at h2
        · exact not_lt.mp hpos
  have hker : ∀ w ∈ cone σ, Tmap x w = 0 → w = 0 := by
    intro w hw hTw
    by_contra hw_ne
    have hw_l1_pos : 0 < l1Mat w :=
      lt_of_le_of_ne (l1Mat_nonneg w) (Ne.symm (fun h => hw_ne ((l1Mat_eq_zero_iff w).mp h)))
    let S : Finset (Fin n × Fin n) := Finset.univ.filter (fun ij => d ij.1 ij.2 ≠ 0)
    have hS_ne : S.Nonempty := by
      by_contra hS_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
      have hw0 : w = 0 := by
        funext i j
        have hd0 : d i j = 0 := by
          by_contra hne
          have hmem : (i, j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          rw [hS_empty] at hmem
          exact Finset.notMem_empty _ hmem
        exact (hw i j).1 (by simp [σ, hd0])
      exact hw_ne hw0
    let ratios : Finset ℝ := S.image (fun ij => |d ij.1 ij.2| / (|w ij.1 ij.2| + 1))
    have hrat_ne : ratios.Nonempty := hS_ne.image _
    set t : ℝ := ratios.min' hrat_ne
    have ht_pos : 0 < t := by
      have ht_mem : t ∈ ratios := Finset.min'_mem ratios hrat_ne
      rcases Finset.mem_image.mp ht_mem with ⟨ij, hij, hval⟩
      have hd_ne : d ij.1 ij.2 ≠ 0 := (Finset.mem_filter.mp hij).2
      rw [← hval]
      exact div_pos (abs_pos.mpr hd_ne) (by linarith [abs_nonneg (w ij.1 ij.2)])
    have ht_le : ∀ i j, d i j ≠ 0 → t * |w i j| ≤ |d i j| := by
      intro i j hd_ne
      have hmem : |d i j| / (|w i j| + 1) ∈ ratios :=
        Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_ne⟩, rfl⟩
      have h1 : t ≤ |d i j| / (|w i j| + 1) := Finset.min'_le ratios _ hmem
      have hden : 0 < |w i j| + 1 := by linarith [abs_nonneg (w i j)]
      have h2 : t * (|w i j| + 1) ≤ |d i j| := (le_div_iff₀ hden).mp h1
      linarith
    let q2 : Fin n → Fin n → ℝ := q' + t • w
    have hq2_T : Tmap x q2 = Tmap x q' := by
      rw [Tmap_add, Tmap_smul, hTw, smul_zero, add_zero]
    have hq2_nn : ∀ i j, 0 ≤ q2 i j := by
      intro i j
      show 0 ≤ q' i j + t * w i j
      by_cases hd0 : d i j = 0
      · have hw0 : w i j = 0 := (hw i j).1 (by simp [σ, hd0])
        rw [hw0, mul_zero, add_zero]
        exact hq'_mem.2.2.1 i j
      · by_cases hpos : 0 < d i j
        · have hw_nn : 0 ≤ w i j := (hw i j).2.1 (by simp [σ, hd0, hpos])
          have := mul_nonneg (le_of_lt ht_pos) hw_nn
          linarith [hq'_mem.2.2.1 i j]
        · have hneg : d i j < 0 := lt_of_le_of_ne (not_lt.mp hpos) hd0
          have hw_np : w i j ≤ 0 := (hw i j).2.2 (by simp [σ, hd0, hpos])
          have hbound := ht_le i j hd0
          rw [abs_of_nonpos hw_np, abs_of_neg hneg] at hbound
          have hd_def : d i j = p i j - q' i j := rfl
          linarith [hp.2.2.1 i j]
    have hq2_mem : q2 ∈ OMA.S_mo_255240.M x α' β' := by
      refine ⟨fun i => ?_, fun j => ?_, hq2_nn, fun i => ?_⟩
      · have := congrFun (congrArg Prod.fst hq2_T) i
        simpa [Tmap] using this.trans (hq'_mem.1 i)
      · have := congrFun (congrArg (fun z => z.2.1) hq2_T) j
        simpa [Tmap] using this.trans (hq'_mem.2.1 j)
      · have := congrFun (congrArg (fun z => z.2.2) hq2_T) i
        simpa [Tmap] using this.trans (hq'_mem.2.2.2 i)
    have hpt : ∀ i j, |p i j - q2 i j| = |d i j| - t * |w i j| := by
      intro i j
      have hsub : p i j - q2 i j = d i j - t * w i j := by
        show p i j - (q' i j + t * w i j) = (p i j - q' i j) - t * w i j
        ring
      rw [hsub]
      by_cases hd0 : d i j = 0
      · have hw0 : w i j = 0 := (hw i j).1 (by simp [σ, hd0])
        simp [hd0, hw0]
      · by_cases hpos : 0 < d i j
        · have hw_nn : 0 ≤ w i j := (hw i j).2.1 (by simp [σ, hd0, hpos])
          have hbound := ht_le i j hd0
          rw [abs_of_nonneg hw_nn, abs_of_pos hpos] at hbound ⊢
          rw [abs_of_nonneg (by linarith)]
        · have hneg : d i j < 0 := lt_of_le_of_ne (not_lt.mp hpos) hd0
          have hw_np : w i j ≤ 0 := (hw i j).2.2 (by simp [σ, hd0, hpos])
          have hbound := ht_le i j hd0
          rw [abs_of_nonpos hw_np, abs_of_neg hneg] at hbound ⊢
          rw [abs_of_nonpos (by linarith)]
          ring
    have hl1_eq : l1Mat (p - q2) = l1Mat d - t * l1Mat w := by
      unfold l1Mat
      have h1 : ∀ i : Fin n, ∑ j : Fin n, |p i j - q2 i j| =
          (∑ j : Fin n, |d i j|) - t * (∑ j : Fin n, |w i j|) := by
        intro i
        simp_rw [hpt i, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp_rw [show ∀ i j, (p - q2) i j = p i j - q2 i j from fun _ _ => rfl, h1]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hmin_le : l1Mat d ≤ l1Mat (p - q2) := hq'_min hq2_mem
    have htw_pos : 0 < t * l1Mat w := mul_pos ht_pos hw_l1_pos
    linarith
  have hbound := hH σ hker d hd_cone
  rwa [Tmap_sub] at hbound

private lemma main_proof :
    ∀ (n : ℕ) (x : Fin n → ℝ) (c : Fin n → Fin n → ℝ), Function.Injective x →
      ∃ f : (Fin n → ℝ) × (Fin n → ℝ) → ℝ, Continuous f ∧ (∀ z, 0 ≤ f z) ∧ f (0, 0) = 0 ∧
        ∀ α β α' β' : Fin n → ℝ,
          OMA.S_mo_255240.IsProb α → OMA.S_mo_255240.IsProb β →
          OMA.S_mo_255240.IsProb α' → OMA.S_mo_255240.IsProb β' →
          (OMA.S_mo_255240.M x α β).Nonempty → (OMA.S_mo_255240.M x α' β').Nonempty →
          |OMA.S_mo_255240.P x c α β - OMA.S_mo_255240.P x c α' β'| ≤
            f (α - α', β - β') := by
  intro n x c _
  obtain ⟨H, hH_nn, hH⟩ := exists_hoffman_const x
  let Cmax : ℝ := ∑ i : Fin n, ∑ j : Fin n, |c i j|
  let Xmax : ℝ := ∑ i : Fin n, |x i|
  let L : ℝ := Cmax * H * (1 + Xmax)
  have hCmax_nn : 0 ≤ Cmax :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hXmax_nn : 0 ≤ Xmax := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hL_nn : 0 ≤ L := mul_nonneg (mul_nonneg hCmax_nn hH_nn) (by linarith)
  let f : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun z => L * (l1Vec z.1 + l1Vec z.2)
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · exact continuous_const.mul ((continuous_l1Vec.comp continuous_fst).add
      (continuous_l1Vec.comp continuous_snd))
  · intro z
    exact mul_nonneg hL_nn (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  · simp [f, l1Vec]
  · have hdir : ∀ α β α' β' : Fin n → ℝ,
        OMA.S_mo_255240.IsProb α → OMA.S_mo_255240.IsProb α' →
        (OMA.S_mo_255240.M x α β).Nonempty → (OMA.S_mo_255240.M x α' β').Nonempty →
        OMA.S_mo_255240.P x c α β - OMA.S_mo_255240.P x c α' β' ≤ f (α - α', β - β') := by
      intro α β α' β' hα hα' hne hne'
      let obj : (Fin n → Fin n → ℝ) → ℝ := fun p => ∑ i, ∑ j, p i j * c i j
      have hobj_cont : Continuous obj :=
        continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          Continuous.mul ((continuous_apply j).comp (continuous_apply i)) continuous_const
      obtain ⟨p, hp_mem, hp_max⟩ :=
        (isCompact_M x α β hα).exists_isMaxOn hne hobj_cont.continuousOn
      have hP_eq : OMA.S_mo_255240.P x c α β = obj p := by
        unfold OMA.S_mo_255240.P
        refine le_antisymm ?_ ?_
        · refine csSup_le (hne.image obj) ?_
          rintro _ ⟨r, hr, rfl⟩
          exact hp_max hr
        · refine le_csSup ?_ ⟨p, hp_mem, rfl⟩
          exact ((isCompact_M x α β hα).image hobj_cont).bddAbove
      obtain ⟨q', hq'_mem, hq'_dist⟩ := hoffman_projection x hH hα' hne' hp_mem
      have hobj_q'_le : obj q' ≤ OMA.S_mo_255240.P x c α' β' := by
        unfold OMA.S_mo_255240.P
        refine le_csSup ?_ ⟨q', hq'_mem, rfl⟩
        exact ((isCompact_M x α' β' hα').image hobj_cont).bddAbove
      have hdiff_obj : obj p - obj q' ≤ Cmax * l1Mat (p - q') := by
        have h1 : obj p - obj q' = ∑ i : Fin n, ∑ j : Fin n, (p i j - q' i j) * c i j := by
          unfold obj
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [h1]
        calc
          ∑ i : Fin n, ∑ j : Fin n, (p i j - q' i j) * c i j
              ≤ ∑ i : Fin n, ∑ j : Fin n, |(p i j - q' i j) * c i j| :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le_abs_self _
          _ = ∑ i : Fin n, ∑ j : Fin n, |p i j - q' i j| * |c i j| := by
                simp_rw [abs_mul]
          _ ≤ ∑ i : Fin n, ∑ j : Fin n, |p i j - q' i j| * Cmax := by
                refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                calc |c i j| ≤ ∑ j' : Fin n, |c i j'| :=
                      Finset.single_le_sum (fun l _ => abs_nonneg (c i l)) (Finset.mem_univ j)
                  _ ≤ Cmax :=
                      Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => abs_nonneg (c k l))
                        (Finset.mem_univ i)
          _ = Cmax * l1Mat (p - q') := by
                unfold l1Mat
                simp_rw [mul_comm _ Cmax, ← Finset.mul_sum]
                rfl
      have hTp : Tmap x p = (α, β, fun i => α i * x i) := by
        unfold Tmap
        ext i
        · exact hp_mem.1 i
        · exact hp_mem.2.1 i
        · exact hp_mem.2.2.2 i
      have hTq' : Tmap x q' = (α', β', fun i => α' i * x i) := by
        unfold Tmap
        ext i
        · exact hq'_mem.1 i
        · exact hq'_mem.2.1 i
        · exact hq'_mem.2.2.2 i
      have hTdiff : l1Out (Tmap x p - Tmap x q') ≤ (1 + Xmax) * (l1Vec (α - α') + l1Vec (β - β')) := by
        rw [hTp, hTq']
        unfold l1Out l1Vec
        have h3 : ∑ i : Fin n, |α i * x i - α' i * x i| ≤ Xmax * ∑ i : Fin n, |α i - α' i| := by
          calc
            ∑ i : Fin n, |α i * x i - α' i * x i|
                = ∑ i : Fin n, |α i - α' i| * |x i| := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [← sub_mul, abs_mul]
            _ ≤ ∑ i : Fin n, |α i - α' i| * Xmax := by
                  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                  exact Finset.single_le_sum (fun k _ => abs_nonneg (x k)) (Finset.mem_univ i)
            _ = Xmax * ∑ i : Fin n, |α i - α' i| := by
                  simp_rw [mul_comm _ Xmax, ← Finset.mul_sum]
        have hβ_nn : 0 ≤ ∑ j : Fin n, |β j - β' j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hα_nn : 0 ≤ ∑ i : Fin n, |α i - α' i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        change (∑ i, |α i - α' i|) + (∑ j, |β j - β' j|) + (∑ i, |α i * x i - α' i * x i|) ≤
          (1 + Xmax) * ((∑ i, |α i - α' i|) + (∑ j, |β j - β' j|))
        nlinarith
      calc
        OMA.S_mo_255240.P x c α β - OMA.S_mo_255240.P x c α' β'
            ≤ obj p - obj q' := by linarith
        _ ≤ Cmax * l1Mat (p - q') := hdiff_obj
        _ ≤ Cmax * (H * l1Out (Tmap x p - Tmap x q')) :=
              mul_le_mul_of_nonneg_left hq'_dist hCmax_nn
        _ ≤ Cmax * (H * ((1 + Xmax) * (l1Vec (α - α') + l1Vec (β - β')))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTdiff hH_nn) hCmax_nn
        _ = f (α - α', β - β') := by
              simp only [f, L]
              ring
    intro α β α' β' hα _ hα' _ hne hne'
    rw [abs_le]
    refine ⟨?_, hdir α β α' β' hα hα' hne hne'⟩
    have hsym : f (α' - α, β' - β) = f (α - α', β - β') := by
      simp only [f, l1Vec]
      congr 1
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        change |α' i - α i| = |α i - α' i|
        exact abs_sub_comm _ _
      · refine Finset.sum_congr rfl fun j _ => ?_
        change |β' j - β j| = |β j - β' j|
        exact abs_sub_comm _ _
    have h2 := hdir α' β' α β hα' hα hne' hne
    rw [hsym] at h2
    linarith

end OMA.S_mo_255240_Proof

theorem OMA.solution : type_of% @OMA.S_mo_255240.main :=
  OMA.S_mo_255240_Proof.main_proof
