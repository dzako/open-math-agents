import OMAReductions.R_oeis_a345257_R1
import Mathlib

/-!
The registered Tiefenbruck strategy's winning probability. We condition on
each stack's first mixed block and its pattern. The finite counts are 15
winning pairs when the first mixed blocks coincide, and 36 pairs with
two extra independent fair-bit conditions when they do not.

The value is reported with the original strategy in OEIS A345257.
See Frédéric Ruget, Infinitely Many Hats (https://blog.atlant.is/?p=2817).
-/

namespace Hats345257
open OMA.S_oeis_a345257 MeasureTheory Finset
open scoped ENNReal NNReal BigOperators

private abbrev Block := Fin 3 → Bool
private abbrev Stack := ℕ → Block

private def coord : ℕ × Fin 3 ≃ ℕ where
  toFun p := 3 * p.1 + p.2.val
  invFun n := (n / 3, ⟨n % 3, by omega⟩)
  left_inv := by
    rintro ⟨i,j⟩
    apply Prod.ext
    · change (3 * i + j.val) / 3 = i
      have := j.isLt
      omega
    · apply Fin.ext
      change (3 * i + j.val) % 3 = j.val
      have := j.isLt
      omega
  right_inv := by intro n; change 3 * (n / 3) + n % 3 = n; omega

private def pack (h : Hats) : Stack := fun i j => h (coord (i,j))

private noncomputable def coin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure
private noncomputable def blockLaw : Measure Block := (PMF.uniformOfFintype Block).toMeasure
private noncomputable def law : Measure Stack := Measure.infinitePi fun _ : ℕ => blockLaw
private instance : IsProbabilityMeasure coin := inferInstanceAs (IsProbabilityMeasure (PMF.uniformOfFintype Bool).toMeasure)
private instance : IsProbabilityMeasure blockLaw :=
  inferInstanceAs (IsProbabilityMeasure (PMF.uniformOfFintype Block).toMeasure)
private instance : IsProbabilityMeasure law :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => blockLaw))
private instance : IsProbabilityMeasure hatLaw :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => coin))

private lemma blockSet (s : Finset Block) : blockLaw (s : Set Block) = (s.card : ℝ≥0∞) / 8 := by
  classical
  unfold blockLaw
  rw [PMF.toMeasure_uniformOfFintype_apply (s : Set Block) s.measurableSet]
  simp

private lemma blockSingleton (b : Block) : blockLaw {b} = 1 / 8 := by
  simpa using blockSet {b}

private lemma coinSingleton (b : Bool) : coin {b} = 1 / 2 := by
  unfold coin
  rw [PMF.toMeasure_uniformOfFintype_apply ({b} : Set Bool) (measurableSet_singleton b)]
  simp

private lemma blockPi : (Measure.infinitePi fun _ : Fin 3 => coin) = blockLaw := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.infinitePi_singleton_of_fintype, blockSingleton]
  simp [coinSingleton]
  simpa (discharger := norm_num) only
    [ENNReal.coe_div, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_add, ENNReal.coe_sub,
      ENNReal.coe_inv, ENNReal.coe_one, ENNReal.coe_ofNat, ENNReal.coe_natCast, Nat.cast_ofNat, one_div]
    using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) (show (2 : ℝ≥0)⁻¹ ^ 3 = 8⁻¹ by norm_num)

private lemma pack_meas : Measurable pack := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  exact measurable_pi_apply (coord (i,j))

private lemma pack_map : hatLaw.map pack = law := by
  have hflat : hatLaw.map (fun h (p : ℕ × Fin 3) => h (coord p)) =
      Measure.infinitePi (fun _ : ℕ × Fin 3 => coin) := by
    have hh := Measure.infinitePi_map_piCongrLeft (fun _ : ℕ × Fin 3 => coin) coord.symm
    have he : (fun (h : Hats) (p : ℕ × Fin 3) => h (coord p)) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : ℕ × Fin 3 => Bool) coord.symm) := by
      funext h p
      rw [MeasurableEquiv.coe_piCongrLeft]
      simpa only [Equiv.symm_apply_apply] using
        (Equiv.piCongrLeft_apply_apply (fun _ : ℕ × Fin 3 => Bool) coord.symm h (coord p)).symm
    rw [he]
    exact hh
  have hc := Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin 3) => coin)
  rw [← hflat, Measure.map_map] at hc
  · rw [blockPi] at hc
    exact hc
  · fun_prop
  · fun_prop

private def code (b : Block) : ℕ :=
  (if b 0 then 1 else 0) + (if b 1 then 2 else 0) + (if b 2 then 4 else 0)

private def mixed (b : Block) : Prop := code b ≠ 0 ∧ code b ≠ 7
private instance (b : Block) : Decidable (mixed b) := inferInstanceAs (Decidable (code b ≠ 0 ∧ code b ≠ 7))

private def place (b : Block) : Fin 3 :=
  ⟨positionInBlock (code b), by
    have H : ∀ b : Block, positionInBlock (code b) < 3 := by decide +kernel
    exact H b⟩

private def Mono : Finset Block := univ.filter (fun b => ¬ mixed b)
private def White (r : Fin 3) : Finset Block := univ.filter (fun b => b r = true)

private lemma mono_card : Mono.card = 2 := by decide +kernel
private lemma mix_card : (univ.filter mixed).card = 6 := by decide +kernel
private lemma white_card (r : Fin 3) : (White r).card = 4 := by
  have H : ∀ r : Fin 3, (White r).card = 4 := by decide +kernel
  exact H r
private lemma mono_white_card (r : Fin 3) : (Mono ∩ White r).card = 1 := by
  have H : ∀ r : Fin 3, (Mono ∩ White r).card = 1 := by decide +kernel
  exact H r

private lemma block_mono : blockLaw (Mono : Set Block) = 1 / 4 := by
  rw [blockSet, mono_card]
  simpa (discharger := norm_num) only
    [ENNReal.coe_div, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_add, ENNReal.coe_sub,
      ENNReal.coe_inv, ENNReal.coe_one, ENNReal.coe_ofNat, ENNReal.coe_natCast, Nat.cast_ofNat, one_div]
    using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) (show (2 : ℝ≥0) / 8 = 1 / 4 by norm_num)
private lemma block_white (r : Fin 3) : blockLaw (White r : Set Block) = 1 / 2 := by
  rw [blockSet, white_card]
  simpa (discharger := norm_num) only
    [ENNReal.coe_div, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_add, ENNReal.coe_sub,
      ENNReal.coe_inv, ENNReal.coe_one, ENNReal.coe_ofNat, ENNReal.coe_natCast, Nat.cast_ofNat, one_div]
    using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) (show (4 : ℝ≥0) / 8 = 1 / 2 by norm_num)
private lemma block_mono_white (r : Fin 3) : blockLaw ((Mono ∩ White r : Finset Block) : Set Block) = 1 / 8 := by
  rw [blockSet, mono_white_card]
  norm_num

private lemma pack_code (h : Hats) (i : ℕ) : code (pack h i) = blockCode h i := by rfl

private def first (s : Stack) (i : ℕ) (b : Block) : Prop :=
  s i = b ∧ mixed b ∧ ∀ k < i, ¬ mixed (s k)

private lemma first_unique {s : Stack} {i j : ℕ} {a b : Block}
    (hi : first s i a) (hj : first s j b) : i = j ∧ a = b := by
  have he : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exact (hj.2.2 i h (hi.1 ▸ hi.2.1)).elim
    · exact h
    · exact (hi.2.2 j h (hj.1 ▸ hj.2.1)).elim
  exact ⟨he, hi.1.symm.trans (he ▸ hj.1)⟩

private lemma first_of_exists {s : Stack} (h : ∃ i, mixed (s i)) :
    first s (Nat.find h) (s (Nat.find h)) :=
  ⟨rfl, Nat.find_spec h, fun _ hk => Nat.find_min h hk⟩

private lemma pick_first {h : Hats} {i : ℕ} {b : Block} (hb : first (pack h) i b) :
    tiefenbruck h = 3 * i + (place b).val := by
  classical
  have hm (j : ℕ) : mixedBlock h j ↔ mixed (pack h j) := by simp [mixedBlock, mixed, pack_code]
  have ex : ∃ j, mixedBlock h j := ⟨i, (hm i).mpr (hb.1 ▸ hb.2.1)⟩
  have eq : Nat.find ex = i := le_antisymm (Nat.find_min' ex ((hm i).mpr (hb.1 ▸ hb.2.1))) <|
    Nat.le_of_not_gt fun hf => hb.2.2 _ hf ((hm _).mp (Nat.find_spec ex))
  unfold tiefenbruck
  rw [dif_pos ex]
  dsimp only
  rw [eq, ← pack_code, hb.1]
  rfl


private def evt (i : ℕ) (b : Block) (j : ℕ) (r : Fin 3) : Set Stack :=
  {s | first s i b ∧ s j r = true}

private noncomputable def bitMass (i j : ℕ) (b : Block) (r : Fin 3) : ℝ≥0∞ :=
  if j = i then if b r then 1 else 0 else 1 / 2

private def constraint (i : ℕ) (b : Block) (j : ℕ) (r : Fin 3) (k : ℕ) : Set Block :=
  (if k = i then {b} else if k < i then ↑Mono else Set.univ) ∩
    (if k = j then ↑(White r) else Set.univ)

private lemma constraint_m (i : ℕ) (b : Block) (j : ℕ) (r : Fin 3) (k : ℕ) :
    MeasurableSet (constraint i b j r k) := by
  unfold constraint
  apply MeasurableSet.inter
  · split_ifs <;> measurability
  · split_ifs <;> measurability

private lemma evt_pi {i : ℕ} {b : Block} (hb : mixed b) (j : ℕ) (r : Fin 3) :
    evt i b j r = (↑(insert j (insert i (range i))) : Set ℕ).pi (constraint i b j r) := by
  ext s
  change first s i b ∧ s j r = true ↔ _
  rw [Set.mem_pi]
  constructor
  · rintro ⟨⟨hs, _, hlt⟩, hw⟩ k _
    unfold constraint
    refine ⟨?_, ?_⟩
    · split_ifs with h0 h1
      · simpa [h0] using hs
      · simpa [Mono] using hlt k h1
      · exact Set.mem_univ _
    · split_ifs with eq
      · simpa [eq, White] using hw
      · exact Set.mem_univ _
  · intro h
    have hi := h i (by simp)
    have hj := h j (by simp)
    refine ⟨⟨?_, hb, ?_⟩, ?_⟩
    · simpa [constraint] using hi.1
    · intro k hk
      have hh := h k (by simp [hk.le])
      simpa [constraint, show k ≠ i by omega, hk, Mono] using hh.1
    · simpa [constraint, White] using hj.2

private lemma evt_m (i : ℕ) (b : Block) (j : ℕ) (r : Fin 3) :
    MeasurableSet (evt i b j r) := by
  by_cases hb : mixed b
  · rw [evt_pi hb]
    exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => constraint_m ..
  · have hh : evt i b j r = ∅ := by ext s; simp [evt, first, hb]
    rw [hh]
    exact MeasurableSet.empty

private lemma constraint_mass (i : ℕ) (b : Block) (j : ℕ) (r : Fin 3) (k : ℕ) :
    blockLaw (constraint i b j r k) =
    (if k = i then 1/8 else if k < i then 1/4 else 1) *
      (if k = j then bitMass i j b r else 1) := by
  by_cases hij : i = j
  · subst j
    by_cases hki : k = i
    · subst k
      simp only [constraint, bitMass, eq_self, if_true]
      by_cases hw : b r = true
      · have he : ({b} : Set Block) ∩ ↑(White r) = {b} := by
          apply Set.inter_eq_left.mpr
          simpa [White] using hw
        rw [he, blockSingleton, if_pos hw, mul_one]
      · have he : ({b} : Set Block) ∩ ↑(White r) = ∅ := by
          ext x
          simp [White, hw]
        rw [he, measure_empty, if_neg hw, mul_zero]
    · by_cases hk : k < i <;> simp [constraint, hki, hk, block_mono]
  · have hji := Ne.symm hij
    by_cases hki : k = i
    · subst k
      simp [constraint, hij, blockSingleton]
    · by_cases hkj : k = j
      · subst k
        by_cases hk : j < i
        · simp only [constraint, hji, hk, if_false, if_true, eq_self, bitMass]
          rw [← Finset.coe_inter, block_mono_white]
          simpa (discharger := norm_num) only
            [ENNReal.coe_div, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_add, ENNReal.coe_sub,
              ENNReal.coe_inv, ENNReal.coe_one, ENNReal.coe_ofNat, ENNReal.coe_natCast, Nat.cast_ofNat, one_div]
            using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) (show (1 : ℝ≥0) / 8 = (1/4)*(1/2) by norm_num)
        · simp [constraint, hji, hk, bitMass, block_white]
      · by_cases hk : k < i <;> simp [constraint, hki, hkj, hk, block_mono]

private lemma evt_measure (i : ℕ) (b : Block) (j : ℕ) (r : Fin 3) :
    law (evt i b j r) =
      if mixed b then (1/4 : ℝ≥0∞)^i * (1/8) * bitMass i j b r else 0 := by
  split_ifs with hb
  · rw [evt_pi hb]
    unfold law
    rw [Measure.infinitePi_pi _ (fun k _ => constraint_m i b j r k)]
    simp only [constraint_mass, Finset.prod_mul_distrib]
    congr 1
    · let q : ℕ → ℝ≥0∞ := fun k => if k = i then 1/8 else if k < i then 1/4 else 1
      change ∏ k ∈ insert j (insert i (range i)), q k = _
      rw [← Finset.prod_subset (Finset.subset_insert j (insert i (range i)))
        (f := q) (by
          intro k _ h
          have h' : k ≠ i ∧ ¬ k < i := by simpa using h
          simp [q,h'])]
      rw [Finset.prod_insert (notMem_range_self)]
      have he : (∏ k ∈ range i, q k) = (1/4 : ℝ≥0∞)^i := by
        calc
          _ = ∏ _k ∈ range i, (1/4 : ℝ≥0∞) := by
            refine Finset.prod_congr rfl fun k hk => ?_
            have hl := mem_range.mp hk
            simp [q,hl,hl.ne]
          _ = _ := by simp
      rw [he, mul_comm]
      simp [q]
    · rw [Finset.prod_ite_eq']
      simp
  · have e : evt i b j r = ∅ := by ext s; simp [evt, first, hb]
    rw [e, measure_empty]


private def noMix : Set Stack := {s | ∀ i, ¬ mixed (s i)}

private lemma noMix_m : MeasurableSet noMix := by
  have he : noMix = Set.univ.pi (fun _ : ℕ => (Mono : Set Block)) := by
    ext s
    simp [noMix, Mono, Set.mem_pi]
  rw [he]
  exact MeasurableSet.univ_pi fun _ => Mono.measurableSet

private lemma noMix_null : law noMix = 0 := by
  have hbound (n : ℕ) : law noMix ≤ (1/4 : ℝ≥0∞)^n := by
    let B : Set Stack := (↑(range n) : Set ℕ).pi fun _ => (Mono : Set Block)
    have hsub : noMix ⊆ B := by intro s hs; simp [B, Set.mem_pi, Mono, noMix] at hs ⊢; exact fun _ _ => hs _
    calc
      law noMix ≤ law B := measure_mono hsub
      _ = _ := by
        unfold law B
        rw [Measure.infinitePi_pi _ (fun _ _ => Mono.measurableSet)]
        simp [block_mono]
  by_contra hz
  have hp : 0 < law noMix := bot_lt_iff_ne_bot.mpr hz
  have hc : (1 / 4 : ℝ≥0∞) < 1 := by
    simpa (discharger := norm_num) only [ENNReal.coe_div, ENNReal.coe_one, ENNReal.coe_ofNat]
      using ENNReal.coe_lt_coe.mpr (show (1 : ℝ≥0) / 4 < 1 by norm_num)
  obtain ⟨n, hn⟩ := ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc).eventually_lt_const hp).exists
  exact (not_lt_of_ge (hbound n)) hn

private def badHat : Set Hats := pack ⁻¹' noMix
private lemma bad_m : MeasurableSet badHat := pack_meas noMix_m
private lemma bad_null : hatLaw badHat = 0 := by
  change hatLaw (pack ⁻¹' noMix) = 0
  rw [← Measure.map_apply pack_meas noMix_m, pack_map, noMix_null]

private abbrev Label := (ℕ × ℕ) × (Block × Block)

private def rect (z : Label) : Set (Hats × Hats) :=
  (pack ⁻¹' evt z.1.1 z.2.1 z.1.2 (place z.2.2)) ×ˢ
  (pack ⁻¹' evt z.1.2 z.2.2 z.1.1 (place z.2.1))

private def win : Set (Hats × Hats) :=
  {h | h.1 (tiefenbruck h.2) = true ∧ h.2 (tiefenbruck h.1) = true}

private def badPair : Set (Hats × Hats) :=
  (badHat ×ˢ Set.univ) ∪ (Set.univ ×ˢ badHat)

private lemma badPair_null : (hatLaw.prod hatLaw) badPair = 0 := by
  apply le_antisymm _ zero_le
  unfold badPair
  calc
    _ ≤ (hatLaw.prod hatLaw) (badHat ×ˢ Set.univ) +
        (hatLaw.prod hatLaw) (Set.univ ×ˢ badHat) := measure_union_le _ _
    _ = 0 := by simp [Measure.prod_prod, bad_null]

private lemma partitions : win ∩ badPairᶜ = ⋃ z : Label, rect z := by
  classical
  ext h
  constructor
  · intro hh
    have hg₁ : ∃ i, mixed (pack h.1 i) := by
      by_contra! hb
      exact hh.2 (Or.inl ⟨hb, trivial⟩)
    have hg₂ : ∃ i, mixed (pack h.2 i) := by
      by_contra! hb
      exact hh.2 (Or.inr ⟨trivial, hb⟩)
    let i := Nat.find hg₁
    let j := Nat.find hg₂
    let b := pack h.1 i
    let c := pack h.2 j
    have hb : first (pack h.1) i b := first_of_exists hg₁
    have hc : first (pack h.2) j c := first_of_exists hg₂
    have hw := hh.1
    change h.1 (tiefenbruck h.2) = true ∧ h.2 (tiefenbruck h.1) = true at hw
    rw [pick_first hb, pick_first hc] at hw
    exact Set.mem_iUnion.mpr ⟨((i,j),(b,c)), ⟨hb,hw.1⟩, ⟨hc,hw.2⟩⟩
  · intro hu
    obtain ⟨⟨⟨i,j⟩,⟨b,c⟩⟩,hh⟩ := Set.mem_iUnion.mp hu
    change (first (pack h.1) i b ∧ pack h.1 j (place c) = true) ∧
      (first (pack h.2) j c ∧ pack h.2 i (place b) = true) at hh
    refine ⟨?_, ?_⟩
    · change h.1 (tiefenbruck h.2) = true ∧ h.2 (tiefenbruck h.1) = true
      rw [pick_first hh.1.1, pick_first hh.2.1]
      exact ⟨hh.1.2,hh.2.2⟩
    · rintro (hb | hc)
      · exact hb.1 i (hh.1.1.1 ▸ hh.1.1.2.1)
      · exact hc.2 j (hh.2.1.1 ▸ hh.2.1.2.1)

private lemma rect_disjoint : Pairwise (Function.onFun Disjoint rect) := by
  intro z w h
  apply Set.disjoint_left.mpr
  intro s hs ht
  have e1 := first_unique hs.1.1 ht.1.1
  have e2 := first_unique hs.2.1 ht.2.1
  exact h (Prod.ext (Prod.ext e1.1 e2.1) (Prod.ext e1.2 e2.2))

private lemma rect_m (z : Label) : MeasurableSet (rect z) :=
  (pack_meas (evt_m ..)).prod (pack_meas (evt_m ..))

private lemma rect_measure (i j : ℕ) (b c : Block) :
    (hatLaw.prod hatLaw) (rect ((i,j),(b,c))) =
      law (evt i b j (place c)) * law (evt j c i (place b)) := by
  have he (k : ℕ) (x : Block) (l : ℕ) (r : Fin 3) : hatLaw (pack ⁻¹' evt k x l r) =
      law (evt k x l r) := by rw [← Measure.map_apply pack_meas (evt_m ..), pack_map]
  simp [rect, Measure.prod_prod, he]

private lemma win_sum :
    winProbability tiefenbruck tiefenbruck =
      ∑' (i : ℕ) (j : ℕ) (b : Block) (c : Block),
      law (evt i b j (place c)) * law (evt j c i (place b)) := by
  change (hatLaw.prod hatLaw) win = _
  rw [← measure_inter_conull (compl_compl badPair ▸ badPair_null), partitions,
    measure_iUnion rect_disjoint rect_m, ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_prod', rect_measure]


private def sameWins (p : Block × Block) : Prop :=
  mixed p.1 ∧ mixed p.2 ∧ p.1 (place p.2) = true ∧ p.2 (place p.1) = true

private instance (p : Block × Block) : Decidable (sameWins p) :=
  inferInstanceAs (Decidable (mixed p.1 ∧ mixed p.2 ∧ p.1 (place p.2) = true ∧ p.2 (place p.1) = true))

private lemma sameWins_card : (univ.filter sameWins).card = 15 := by decide +kernel
private lemma mixedPair_card :
    ((univ : Finset (Block × Block)).filter (fun p => mixed p.1 ∧ mixed p.2)).card = 36 := by
  decide +kernel

private noncomputable def contribution (i j : ℕ) (p : Block × Block) : ℝ≥0∞ :=
  if i = j then
    if sameWins p then 1 else 0
  else
    if mixed p.1 ∧ mixed p.2 then 1/4 else 0

private lemma product_mass (i j : ℕ) (b c : Block) :
    law (evt i b j (place c)) * law (evt j c i (place b)) =
      (1/4 : ℝ≥0∞)^(i + j) * (1/64) * contribution i j (b,c) := by
  rw [evt_measure, evt_measure]
  have h8 : (1/8 : ℝ≥0∞) * (1/8) = 1/64 := by
    simpa (discharger := norm_num) only
      [ENNReal.coe_div, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_add, ENNReal.coe_sub,
        ENNReal.coe_inv, ENNReal.coe_one, ENNReal.coe_ofNat, ENNReal.coe_natCast, Nat.cast_ofNat, one_div]
      using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) (show (1/8 : ℝ≥0) * (1/8) = 1/64 by norm_num)
  have h2 : (1/2 : ℝ≥0∞) * (1/2) = 1/4 := by
    simpa (discharger := norm_num) only
      [ENNReal.coe_div, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_add, ENNReal.coe_sub,
        ENNReal.coe_inv, ENNReal.coe_one, ENNReal.coe_ofNat, ENNReal.coe_natCast, Nat.cast_ofNat, one_div]
      using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) (show (1/2 : ℝ≥0) * (1/2) = 1/4 by norm_num)
  by_cases hb : mixed b
  swap
  · simp [hb, contribution, sameWins]
  by_cases hc : mixed c
  swap
  · simp [hb, hc, contribution, sameWins]
  by_cases hij : i = j
  · subst j
    by_cases hbc : b (place c) = true <;> by_cases hcb : c (place b) = true <;>
      simp only [bitMass, contribution, sameWins, eq_self, if_true,
        hb, hc, hbc, hcb, if_false, Bool.false_eq_true, false_and, and_false, and_self, mul_one, mul_zero,
        zero_mul, pow_add]
    calc
      _ = ((1/4 : ℝ≥0∞)^i * (1/4)^i) * ((1/8) * (1/8)) := by ac_rfl
      _ = _ := by rw [h8]
  · have hji := Ne.symm hij
    simp only [bitMass, contribution, hij, hji, if_false, hb, hc,
      and_self, if_true, pow_add]
    calc
      _ = ((1/4 : ℝ≥0∞)^i * (1/4)^j) * ((1/8) * (1/8)) * ((1/2) * (1/2)) := by ac_rfl
      _ = _ := by rw [h8,h2]

private lemma contribution_sum (i j : ℕ) :
    (∑ p : Block × Block, contribution i j p) = (9 : ℝ≥0∞) + if j = i then 6 else 0 := by
  by_cases h : i = j
  · subst j
    simp only [contribution, if_true, eq_self, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one, sameWins_card]
    norm_num
  · have hh := Ne.symm h
    simp only [contribution, h, hh, if_false, add_zero, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, mixedPair_card]
    simpa (discharger := norm_num) only
      [ENNReal.coe_div, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_add, ENNReal.coe_sub,
        ENNReal.coe_inv, ENNReal.coe_one, ENNReal.coe_ofNat, ENNReal.coe_natCast, Nat.cast_ofNat, one_div]
      using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) (show (36 : ℝ≥0) * (1/4) = 9 by norm_num)

private lemma win_total : winProbability tiefenbruck tiefenbruck = 7 / 20 := by
  rw [win_sum]
  simp_rw [product_mass]
  have hi (i j : ℕ) :
      (∑' (b : Block) (c : Block), (1/4 : ℝ≥0∞)^(i+j) * (1/64) * contribution i j (b,c)) =
        (1/4 : ℝ≥0∞)^(i+j) * (1/64) * (9 + if j = i then 6 else 0) := by
    simp only [tsum_fintype]
    simp only [← Finset.mul_sum]
    rw [← Fintype.sum_prod_type' (fun b c : Block => contribution i j (b,c)), contribution_sum]
  simp_rw [hi, mul_add, ENNReal.tsum_add]
  set q : ℝ≥0∞ := 1/4
  have hfixed (i : ℕ) :
      (∑' j : ℕ, q^(i+j) * (1/64) * 9) = q^i * (1-q)⁻¹ * (1/64) * 9 := by
    simp_rw [pow_add]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left,
      ENNReal.tsum_geometric]
  have hdiag (i : ℕ) :
      (∑' j : ℕ, q^(i+j) * (1/64) * (if j = i then 6 else 0)) =
        (q^2)^i * (1/64) * 6 := by
    have H (j : ℕ) : q^(i+j) * (1/64) * (if j = i then 6 else 0) =
        if j = i then (q^2)^i * (1/64) * 6 else 0 := by
      split_ifs with h
      · subst j
        rw [← two_mul i, pow_mul]
      · simp
    simp_rw [H]
    rw [tsum_ite_eq]
  simp_rw [hfixed, hdiag]
  simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  change ((1-(1/4 : ℝ≥0∞))⁻¹ * (1-1/4)⁻¹ * (1/64) * 9) +
    ((1-(1/4 : ℝ≥0∞)^2)⁻¹ * (1/64) * 6) = 7/20
  have hs4 : (1 : ℝ≥0) - 1/4 = 3/4 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (by rw [div_le_iff₀ (by norm_num : (0:ℝ≥0) < 4)]; norm_num : (1:ℝ≥0)/4 ≤ 1)]
    norm_num
  have hs16 : (1 : ℝ≥0) - 1/16 = 15/16 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (by rw [div_le_iff₀ (by norm_num : (0:ℝ≥0) < 16)]; norm_num : (1:ℝ≥0)/16 ≤ 1)]
    norm_num
  have h4 : (1 : ℝ≥0∞) - 1/4 = 3/4 := by
    simpa (discharger := norm_num) only
      [ENNReal.coe_div, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_add, ENNReal.coe_sub,
        ENNReal.coe_inv, ENNReal.coe_one, ENNReal.coe_ofNat, ENNReal.coe_natCast, Nat.cast_ofNat, one_div]
      using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) hs4
  have h16 : (1 : ℝ≥0∞) - 1/16 = 15/16 := by
    simpa (discharger := norm_num) only
      [ENNReal.coe_div, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_add, ENNReal.coe_sub,
        ENNReal.coe_inv, ENNReal.coe_one, ENNReal.coe_ofNat, ENNReal.coe_natCast, Nat.cast_ofNat, one_div]
      using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) hs16
  have hsq : (1/4 : ℝ≥0∞)^2 = 1/16 := by
    simpa (discharger := norm_num) only
      [ENNReal.coe_div, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_add, ENNReal.coe_sub,
        ENNReal.coe_inv, ENNReal.coe_one, ENNReal.coe_ofNat, ENNReal.coe_natCast, Nat.cast_ofNat, one_div]
      using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) (show (1/4 : ℝ≥0)^2 = 1/16 by norm_num)
  rw [h4, hsq, h16]
  simpa (discharger := norm_num) only
    [ENNReal.coe_div, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_add, ENNReal.coe_sub,
      ENNReal.coe_inv, ENNReal.coe_one, ENNReal.coe_ofNat, ENNReal.coe_natCast, Nat.cast_ofNat, one_div]
    using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) (show (3/4 : ℝ≥0)⁻¹ * (3/4)⁻¹ * (1/64) * 9 +
    (15/16 : ℝ≥0)⁻¹ * (1/64) * 6 = 7/20 by norm_num)

end Hats345257

theorem OMA.solution : OMA.R_oeis_a345257_R1.H2 := Hats345257.win_total
