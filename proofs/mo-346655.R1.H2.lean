import OMAReductions.R_mo_346655_R1

/-!
Proof of `mo-346655.R1.H2`: parametrizes a simple 6-segment polygonal path `p : Fin 7 → Plane`
as a piecewise-linear injective continuous arc `C(unitInterval, Plane)` with the prescribed
endpoints and interior image.
-/

open OMA.S_mo_346655 Set

private abbrev segPt (p : Fin 7 → Plane) (i : Fin 6) (s : ℝ) : Plane :=
  (1 - s) • p i.castSucc + s • p i.succ

private lemma segPt_zero (p : Fin 7 → Plane) (i : Fin 6) : segPt p i 0 = p i.castSucc := by
  simp [segPt]

private lemma segPt_one (p : Fin 7 → Plane) (i : Fin 6) : segPt p i 1 = p i.succ := by
  simp [segPt]

private lemma segPt_mem_openSegment (p : Fin 7 → Plane) (i : Fin 6) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    segPt p i s ∈ openSegment ℝ (p i.castSucc) (p i.succ) :=
  ⟨1 - s, s, by linarith, hs0, by ring, rfl⟩

private lemma openSegment_iff_segPt (p : Fin 7 → Plane) (i : Fin 6) (x : Plane) :
    x ∈ openSegment ℝ (p i.castSucc) (p i.succ) ↔ ∃ s : ℝ, 0 < s ∧ s < 1 ∧ segPt p i s = x := by
  constructor
  · rintro ⟨u, v, hu, hv, huv, rfl⟩
    refine ⟨v, hv, by linarith, ?_⟩
    have hu' : u = 1 - v := by linarith
    simp [segPt, hu']
  · rintro ⟨s, hs0, hs1, rfl⟩
    exact segPt_mem_openSegment p i hs0 hs1

private lemma segPt_injective {p : Fin 7 → Plane} (hp : Function.Injective p) (i : Fin 6) :
    Function.Injective (segPt p i) := by
  intro s₁ s₂ h
  have hne : p i.castSucc ≠ p i.succ := by
    intro heq
    have hi := hp heq
    have hval := congrArg Fin.val hi
    simp at hval
  have h1 : (1 - s₁) * (p i.castSucc).1 + s₁ * (p i.succ).1 =
      (1 - s₂) * (p i.castSucc).1 + s₂ * (p i.succ).1 := congrArg Prod.fst h
  have h2 : (1 - s₁) * (p i.castSucc).2 + s₁ * (p i.succ).2 =
      (1 - s₂) * (p i.castSucc).2 + s₂ * (p i.succ).2 := congrArg Prod.snd h
  by_contra hne_s
  have hdiff : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr hne_s
  have hfst : (s₁ - s₂) * ((p i.succ).1 - (p i.castSucc).1) = 0 := by linarith
  have hsnd : (s₁ - s₂) * ((p i.succ).2 - (p i.castSucc).2) = 0 := by linarith
  have hx : (p i.succ).1 = (p i.castSucc).1 := sub_eq_zero.mp ((mul_eq_zero.mp hfst).resolve_left hdiff)
  have hy : (p i.succ).2 = (p i.castSucc).2 := sub_eq_zero.mp ((mul_eq_zero.mp hsnd).resolve_left hdiff)
  exact hne (Prod.ext hx.symm hy.symm)

private lemma continuous_segPt (p : Fin 7 → Plane) (i : Fin 6) :
    Continuous (fun s : ℝ => segPt p i s) := by
  unfold segPt
  exact ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

private noncomputable def polyMap (p : Fin 7 → Plane) (t : ℝ) : Plane :=
  if t ≤ 1 / 6 then segPt p 0 (6 * t)
  else if t ≤ 2 / 6 then segPt p 1 (6 * t - 1)
  else if t ≤ 3 / 6 then segPt p 2 (6 * t - 2)
  else if t ≤ 4 / 6 then segPt p 3 (6 * t - 3)
  else if t ≤ 5 / 6 then segPt p 4 (6 * t - 4)
  else segPt p 5 (6 * t - 5)

private lemma continuous_polyMap (p : Fin 7 → Plane) : Continuous (polyMap p) := by
  unfold polyMap
  have hc : ∀ (i : Fin 6) (c : ℝ), Continuous (fun t : ℝ => segPt p i (6 * t - c)) := fun i c =>
    (continuous_segPt p i).comp ((continuous_const.mul continuous_id).sub continuous_const)
  have hc0 : Continuous (fun t : ℝ => segPt p 0 (6 * t)) :=
    (continuous_segPt p 0).comp (continuous_const.mul continuous_id)
  have h5 : Continuous (fun t : ℝ => if t ≤ 5 / 6 then segPt p 4 (6 * t - 4) else segPt p 5 (6 * t - 5)) := by
    refine Continuous.if_le (hc 4 4) (hc 5 5) continuous_id continuous_const ?_
    intro t ht
    rw [ht]
    norm_num [segPt_one, segPt_zero]; rfl
  have h4 : Continuous (fun t : ℝ => if t ≤ 4 / 6 then segPt p 3 (6 * t - 3)
      else if t ≤ 5 / 6 then segPt p 4 (6 * t - 4) else segPt p 5 (6 * t - 5)) := by
    refine Continuous.if_le (hc 3 3) h5 continuous_id continuous_const ?_
    intro t ht
    rw [ht]
    have hle : (4 / 6 : ℝ) ≤ 5 / 6 := by norm_num
    rw [if_pos hle]
    norm_num [segPt_one, segPt_zero]; rfl
  have h3 : Continuous (fun t : ℝ => if t ≤ 3 / 6 then segPt p 2 (6 * t - 2)
      else if t ≤ 4 / 6 then segPt p 3 (6 * t - 3)
      else if t ≤ 5 / 6 then segPt p 4 (6 * t - 4) else segPt p 5 (6 * t - 5)) := by
    refine Continuous.if_le (hc 2 2) h4 continuous_id continuous_const ?_
    intro t ht
    rw [ht]
    have hle : (3 / 6 : ℝ) ≤ 4 / 6 := by norm_num
    rw [if_pos hle]
    norm_num [segPt_one, segPt_zero]; rfl
  have h2 : Continuous (fun t : ℝ => if t ≤ 2 / 6 then segPt p 1 (6 * t - 1)
      else if t ≤ 3 / 6 then segPt p 2 (6 * t - 2)
      else if t ≤ 4 / 6 then segPt p 3 (6 * t - 3)
      else if t ≤ 5 / 6 then segPt p 4 (6 * t - 4) else segPt p 5 (6 * t - 5)) := by
    refine Continuous.if_le (hc 1 1) h3 continuous_id continuous_const ?_
    intro t ht
    rw [ht]
    have hle : (2 / 6 : ℝ) ≤ 3 / 6 := by norm_num
    rw [if_pos hle]
    norm_num [segPt_one, segPt_zero]; rfl
  refine Continuous.if_le hc0 h2 continuous_id continuous_const ?_
  intro t ht
  rw [ht]
  have hle : (1 / 6 : ℝ) ≤ 2 / 6 := by norm_num
  rw [if_pos hle]
  norm_num [segPt_one, segPt_zero]

private lemma polyMap_grid (p : Fin 7 → Plane) (k : Fin 7) :
    polyMap p ((k : ℝ) / 6) = p k := by
  fin_cases k <;> simp [polyMap, segPt] <;> norm_num

private lemma polyMap_seg (p : Fin 7 → Plane) (i : Fin 6) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    polyMap p (((i : ℝ) + s) / 6) = segPt p i s := by
  fin_cases i
  · have h1 : ((0 : ℝ) + s) / 6 ≤ 1 / 6 := by linarith
    simp only [polyMap, Nat.cast_zero, if_pos h1]
    congr 1; ring
  · have h1 : ¬ ((1 : ℝ) + s) / 6 ≤ 1 / 6 := by linarith
    have h2 : ((1 : ℝ) + s) / 6 ≤ 2 / 6 := by linarith
    simp only [polyMap, Nat.cast_one, if_neg h1, if_pos h2]
    congr 1; ring
  · have h1 : ¬ ((2 : ℝ) + s) / 6 ≤ 1 / 6 := by linarith
    have h2 : ¬ ((2 : ℝ) + s) / 6 ≤ 2 / 6 := by linarith
    have h3 : ((2 : ℝ) + s) / 6 ≤ 3 / 6 := by linarith
    simp only [polyMap, Nat.cast_ofNat, if_neg h1, if_neg h2, if_pos h3]
    congr 1; ring
  · have h1 : ¬ ((3 : ℝ) + s) / 6 ≤ 1 / 6 := by linarith
    have h2 : ¬ ((3 : ℝ) + s) / 6 ≤ 2 / 6 := by linarith
    have h3 : ¬ ((3 : ℝ) + s) / 6 ≤ 3 / 6 := by linarith
    have h4 : ((3 : ℝ) + s) / 6 ≤ 4 / 6 := by linarith
    simp only [polyMap, Fin.isValue, Nat.cast_ofNat, if_neg h1, if_neg h2, if_neg h3, if_pos h4]
    congr 1; ring
  · have h1 : ¬ ((4 : ℝ) + s) / 6 ≤ 1 / 6 := by linarith
    have h2 : ¬ ((4 : ℝ) + s) / 6 ≤ 2 / 6 := by linarith
    have h3 : ¬ ((4 : ℝ) + s) / 6 ≤ 3 / 6 := by linarith
    have h4 : ¬ ((4 : ℝ) + s) / 6 ≤ 4 / 6 := by linarith
    have h5 : ((4 : ℝ) + s) / 6 ≤ 5 / 6 := by linarith
    simp only [polyMap, Fin.isValue, Nat.cast_ofNat, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
    congr 1; ring
  · have h1 : ¬ ((5 : ℝ) + s) / 6 ≤ 1 / 6 := by linarith
    have h2 : ¬ ((5 : ℝ) + s) / 6 ≤ 2 / 6 := by linarith
    have h3 : ¬ ((5 : ℝ) + s) / 6 ≤ 3 / 6 := by linarith
    have h4 : ¬ ((5 : ℝ) + s) / 6 ≤ 4 / 6 := by linarith
    have h5 : ¬ ((5 : ℝ) + s) / 6 ≤ 5 / 6 := by linarith
    simp only [polyMap, Fin.isValue, Nat.cast_ofNat, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
    congr 1; ring

private lemma polyMap_classify (p : Fin 7 → Plane) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∃ k : Fin 7, t = (k : ℝ) / 6 ∧ polyMap p t = p k) ∨
    (∃ (i : Fin 6) (s : ℝ), 0 < s ∧ s < 1 ∧ t = ((i : ℝ) + s) / 6 ∧ polyMap p t = segPt p i s) := by
  by_cases h0 : t = 0
  · left; exact ⟨0, by simp [h0], by rw [h0]; simpa using polyMap_grid p 0⟩
  have h0' : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
  by_cases h1 : t < 1 / 6
  · right; refine ⟨0, 6 * t, by linarith, by linarith, by simp, ?_⟩
    have := polyMap_seg p 0 (s := 6 * t) (by linarith) (by linarith)
    simpa [show ((0 : ℝ) + 6 * t) / 6 = t by ring] using this
  by_cases h1e : t = 1 / 6
  · left; exact ⟨1, by simp [h1e], by rw [h1e]; simpa using polyMap_grid p 1⟩
  have h1' : 1 / 6 < t := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h1e)
  by_cases h2 : t < 2 / 6
  · right; refine ⟨1, 6 * t - 1, by linarith, by linarith, by simp, ?_⟩
    have := polyMap_seg p 1 (s := 6 * t - 1) (by linarith) (by linarith)
    simpa [show ((1 : ℝ) + (6 * t - 1)) / 6 = t by ring] using this
  by_cases h2e : t = 2 / 6
  · left; exact ⟨2, by simp [h2e], by rw [h2e]; simpa using polyMap_grid p 2⟩
  have h2' : 2 / 6 < t := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h2e)
  by_cases h3 : t < 3 / 6
  · right; refine ⟨2, 6 * t - 2, by linarith, by linarith, by simp, ?_⟩
    have := polyMap_seg p 2 (s := 6 * t - 2) (by linarith) (by linarith)
    simpa [show ((2 : ℝ) + (6 * t - 2)) / 6 = t by ring] using this
  by_cases h3e : t = 3 / 6
  · left; exact ⟨3, by simp [h3e], by rw [h3e]; simpa using polyMap_grid p 3⟩
  have h3' : 3 / 6 < t := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h3e)
  by_cases h4 : t < 4 / 6
  · right; refine ⟨3, 6 * t - 3, by linarith, by linarith, by simp, ?_⟩
    have := polyMap_seg p 3 (s := 6 * t - 3) (by linarith) (by linarith)
    simpa [show ((3 : ℝ) + (6 * t - 3)) / 6 = t by ring] using this
  by_cases h4e : t = 4 / 6
  · left; exact ⟨4, by simp [h4e], by rw [h4e]; simpa using polyMap_grid p 4⟩
  have h4' : 4 / 6 < t := lt_of_le_of_ne (not_lt.mp h4) (Ne.symm h4e)
  by_cases h5 : t < 5 / 6
  · right; refine ⟨4, 6 * t - 4, by linarith, by linarith, by simp, ?_⟩
    have := polyMap_seg p 4 (s := 6 * t - 4) (by linarith) (by linarith)
    simpa [show ((4 : ℝ) + (6 * t - 4)) / 6 = t by ring] using this
  by_cases h5e : t = 5 / 6
  · left; exact ⟨5, by simp [h5e], by rw [h5e]; simpa using polyMap_grid p 5⟩
  have h5' : 5 / 6 < t := lt_of_le_of_ne (not_lt.mp h5) (Ne.symm h5e)
  by_cases h6 : t < 1
  · right; refine ⟨5, 6 * t - 5, by linarith, by linarith, by simp, ?_⟩
    have := polyMap_seg p 5 (s := 6 * t - 5) (by linarith) (by linarith)
    simpa [show ((5 : ℝ) + (6 * t - 5)) / 6 = t by ring] using this
  · left
    have h6e : t = 1 := by linarith
    refine ⟨6, by norm_num [h6e], ?_⟩
    have := polyMap_grid p 6
    norm_num at this
    rw [h6e, this]

theorem OMA.solution : OMA.R_mo_346655_R1.H2 := by
  intro p
  dsimp only
  intro hp hdisj_v hdisj_s
  let arc : C(unitInterval, Plane) :=
    ⟨fun t => polyMap p (t : ℝ), (continuous_polyMap p).comp continuous_subtype_val⟩
  refine ⟨arc, ?_, ?_, ?_, ?_⟩
  · intro t₁ t₂ heq
    apply Subtype.ext
    have h1 := polyMap_classify p t₁.property.1 t₁.property.2
    have h2 := polyMap_classify p t₂.property.1 t₂.property.2
    have hval : polyMap p (t₁ : ℝ) = polyMap p (t₂ : ℝ) := heq
    rcases h1 with ⟨k₁, ht₁, hf₁⟩ | ⟨i₁, s₁, hs10, hs11, ht₁, hf₁⟩ <;>
    rcases h2 with ⟨k₂, ht₂, hf₂⟩ | ⟨i₂, s₂, hs20, hs21, ht₂, hf₂⟩
    · have hk : k₁ = k₂ := hp (hf₁.symm.trans (hval.trans hf₂))
      rw [ht₁, ht₂, hk]
    · exfalso
      have hmem : segPt p i₂ s₂ ∈ openSegment ℝ (p i₂.castSucc) (p i₂.succ) :=
        segPt_mem_openSegment p i₂ hs20 hs21
      have hrange : segPt p i₂ s₂ ∈ Set.range p := ⟨k₁, hf₁.symm.trans (hval.trans hf₂)⟩
      exact Set.disjoint_left.mp (hdisj_v i₂) hmem hrange
    · exfalso
      have hmem : segPt p i₁ s₁ ∈ openSegment ℝ (p i₁.castSucc) (p i₁.succ) :=
        segPt_mem_openSegment p i₁ hs10 hs11
      have hrange : segPt p i₁ s₁ ∈ Set.range p := ⟨k₂, hf₂.symm.trans (hval.symm.trans hf₁)⟩
      exact Set.disjoint_left.mp (hdisj_v i₁) hmem hrange
    · have hi : i₁ = i₂ := by
        by_contra hne
        have hmem1 : segPt p i₁ s₁ ∈ openSegment ℝ (p i₁.castSucc) (p i₁.succ) :=
          segPt_mem_openSegment p i₁ hs10 hs11
        have hmem2 : segPt p i₁ s₁ ∈ openSegment ℝ (p i₂.castSucc) (p i₂.succ) := by
          rw [← hf₁, hval, hf₂]
          exact segPt_mem_openSegment p i₂ hs20 hs21
        exact Set.disjoint_left.mp (hdisj_s i₁ i₂ hne) hmem1 hmem2
      subst hi
      have hs : s₁ = s₂ := segPt_injective hp i₁ (hf₁.symm.trans (hval.trans hf₂))
      rw [ht₁, ht₂, hs]
  · change polyMap p 0 = p 0
    simpa using polyMap_grid p 0
  · change polyMap p 1 = p 6
    have := polyMap_grid p 6
    norm_num at this
    exact this
  · ext x
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      rcases polyMap_classify p (le_of_lt ht0) (le_of_lt ht1) with
        ⟨k, htk, hfk⟩ | ⟨i, s, hs0, hs1, _, hfk⟩
      · left
        have hk0 : k ≠ 0 := by intro h; rw [htk, h] at ht0; norm_num at ht0
        have hk6 : k ≠ 6 := by intro h; rw [htk, h] at ht1; norm_num at ht1
        have hval1 : 1 ≤ k.val := by
          by_contra hlt
          exact hk0 (Fin.ext (by omega))
        have hval5 : k.val ≤ 5 := by
          have := k.isLt
          by_contra hgt
          exact hk6 (Fin.ext (by omega))
        refine ⟨⟨k.val - 1, by omega⟩, ?_⟩
        have hkeq : (⟨k.val - 1, by omega⟩ : Fin 5).succ.castSucc = k := by
          apply Fin.ext; simp; omega
        dsimp only
        rw [hkeq]
        exact hfk.symm
      · right
        exact Set.mem_iUnion.mpr ⟨i, by rw [show arc t = polyMap p (t : ℝ) from rfl, hfk]; exact segPt_mem_openSegment p i hs0 hs1⟩
    · rintro (⟨i, rfl⟩ | hx)
      · let tval : ℝ := ((i.val + 1 : ℕ) : ℝ) / 6
        have ht0 : 0 < tval := by dsimp [tval]; positivity
        have ht1 : tval < 1 := by
          have hi : i.val < 5 := i.isLt
          have hi' : ((i.val + 1 : ℕ) : ℝ) < 6 := by exact_mod_cast (by omega : i.val + 1 < 6)
          dsimp [tval]; linarith
        refine ⟨⟨tval, ⟨le_of_lt ht0, le_of_lt ht1⟩⟩, ⟨ht0, ht1⟩, ?_⟩
        change polyMap p (((i.succ.castSucc : Fin 7) : ℝ) / 6) = p i.succ.castSucc
        exact polyMap_grid p i.succ.castSucc
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        obtain ⟨s, hs0, hs1, rfl⟩ := (openSegment_iff_segPt p i x).mp hi
        let tval : ℝ := ((i : ℝ) + s) / 6
        have hi5 : (i : ℝ) ≤ 5 := by exact_mod_cast (by omega : i.val ≤ 5)
        have ht0 : 0 < tval := by dsimp [tval]; positivity
        have ht1 : tval < 1 := by dsimp [tval]; linarith
        refine ⟨⟨tval, ⟨le_of_lt ht0, le_of_lt ht1⟩⟩, ⟨ht0, ht1⟩, ?_⟩
        exact polyMap_seg p i hs0 hs1
