import OMAStatements.S_mo_435254

namespace OMA.P_mo_435254

open Finset Matrix MvPolynomial OMA.S_mo_435254

private noncomputable def factMat {n : ℕ} (e : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => factEntry (e i) j.val

private lemma strictMono_val_le {n : ℕ} {e : Fin n → ℕ} (he : StrictMono e) (i : Fin n) :
    i.val ≤ e i := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) < ⟨k + 1, hk⟩ := by
      simp [Fin.lt_def]
    have h1 : k ≤ e ⟨k, Nat.lt_of_succ_lt hk⟩ := ih (Nat.lt_of_succ_lt hk)
    have h2 : e ⟨k, Nat.lt_of_succ_lt hk⟩ < e ⟨k + 1, hk⟩ := he hlt
    have hval : (⟨k + 1, hk⟩ : Fin n).val = k + 1 := rfl
    rw [hval]
    omega

private lemma boxes_eq_zero_iff {n : ℕ} {e : Fin n → ℕ} (he : StrictMono e) :
    boxes e = 0 ↔ e = Fin.val := by
  constructor
  · intro h
    funext i
    have h0 : e i - i.val = 0 := Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ i)
    have hle := strictMono_val_le he i
    omega
  · intro h
    subst h
    simp [boxes]

private lemma perm_exists_lt_of_ne_one {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    ∃ i : Fin n, σ i < i := by
  by_contra h
  push Not at h
  have hsum : ∑ i : Fin n, ((σ i).val - i.val) = 0 := by
    have hle : ∀ i : Fin n, i.val ≤ (σ i).val := fun i => h i
    have h1 : (∑ i : Fin n, ((σ i).val : ℤ)) = ∑ i : Fin n, (i.val : ℤ) :=
      Fintype.sum_equiv σ _ _ (fun _ => rfl)
    have h2 : ∑ i : Fin n, ((σ i).val - i.val : ℤ) = 0 := by
      simp only [Finset.sum_sub_distrib, h1, sub_self]
    have h3 : (∑ i : Fin n, ((σ i).val - i.val) : ℕ) = 0 := by
      zify
      have hcast : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          (((σ i).val - i.val : ℕ) : ℤ) = ((σ i).val : ℤ) - (i.val : ℤ) := by
        intro i _
        exact Int.ofNat_sub (hle i)
      rw [Finset.sum_congr rfl hcast]
      exact h2
    exact h3
  apply hσ
  ext i
  simp only [Equiv.Perm.coe_one, id_eq]
  have hi : (σ i).val - i.val = 0 := Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
  have hle := h i
  omega

private lemma det_factMat_zero {n : ℕ} : (factMat (n := n) Fin.val).det = 1 := by
  rw [Matrix.det_apply']
  rw [Finset.sum_eq_single 1]
  · simp [factMat, factEntry]
  · intro σ _ hne
    obtain ⟨i, hi⟩ := perm_exists_lt_of_ne_one hne
    have h0 : factMat (n := n) Fin.val (σ i) i = 0 := by
      dsimp only [factMat, Matrix.of_apply, factEntry]
      have hnot : ¬ (i.val ≤ (σ i).val) := Nat.not_le.mpr hi
      rw [if_neg hnot]
    have hprod : ∏ k : Fin n, factMat (n := n) Fin.val (σ k) k = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) h0
    simp [hprod]
  · intro h
    exact absurd (Finset.mem_univ 1) h

private lemma factEntry_lower_zero (j : ℕ) :
    ((0 : ℚ) - (j : ℚ)) * factEntry 0 j = 0 := by
  cases j with
  | zero => simp [factEntry]
  | succ j => simp [factEntry]

private lemma factEntry_lower_pos {r : ℕ} (hr : 0 < r) (j : ℕ) :
    ((r : ℚ) - (j : ℚ)) * factEntry r j = factEntry (r - 1) j := by
  dsimp only [factEntry]
  by_cases hjr : j < r
  · have hj1 : j ≤ r - 1 := by omega
    have hj2 : j ≤ r := by omega
    simp only [hj1, ↓reduceIte, hj2]
    have hsub : r - j = (r - 1 - j) + 1 := by omega
    rw [hsub, Nat.factorial_succ]
    have hne : ((r - 1 - j).factorial : ℚ) ≠ 0 := by positivity
    have hne2 : ((r - 1 - j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast
    have hrj : (r : ℚ) - (j : ℚ) = ((r - 1 - j : ℕ) : ℚ) + 1 := by
      have : (r : ℚ) = (j : ℚ) + ((r - 1 - j : ℕ) : ℚ) + 1 := by
        norm_cast
        omega
      linarith
    rw [hrj]
    field_simp [hne]
  · by_cases heq : j = r
    · subst heq
      have hnot : ¬ (j ≤ j - 1) := by omega
      simp [hnot]
    · have hnot1 : ¬ (j ≤ r - 1) := by omega
      have hnot2 : ¬ (j ≤ r) := by omega
      simp [hnot1, hnot2]

private lemma unavailable_eq_prev {n : ℕ} {e : Fin n → ℕ} (he : StrictMono e)
    {i : Fin n} (hpos : 0 < e i) (hna : ¬ StrictMono (lower e i)) :
    ∃ a : Fin n, a ≠ i ∧ e a = e i - 1 := by
  dsimp only [StrictMono] at hna
  push Not at hna
  obtain ⟨a, b, hab, hle⟩ := hna
  by_cases hbi : b = i
  · subst hbi
    have hne : a ≠ b := hab.ne
    have ha : lower e b a = e a := Function.update_of_ne hne _ _
    have hb : lower e b b = e b - 1 := Function.update_self _ _ _
    rw [ha, hb] at hle
    have hlt : e a < e b := he hab
    exact ⟨a, hne, by omega⟩
  · have hb : lower e i b = e b := Function.update_of_ne hbi _ _
    rw [hb] at hle
    by_cases hai : a = i
    · subst hai
      have ha : lower e a a = e a - 1 := Function.update_self _ _ _
      rw [ha] at hle
      have hlt : e a < e b := he hab
      omega
    · have ha : lower e i a = e a := Function.update_of_ne hai _ _
      rw [ha] at hle
      have hlt : e a < e b := he hab
      omega

private lemma boxes_lower {n : ℕ} {e : Fin n → ℕ} (_he : StrictMono e)
    {i : Fin n} (ha : available e i) :
    boxes (lower e i) + 1 = boxes e := by
  have hle1 := strictMono_val_le ha.2 i
  have hpos : 0 < e i := ha.1
  have hi_val : lower e i i = e i - 1 := Function.update_self _ _ _
  rw [hi_val] at hle1
  have hlt : i.val < e i := by omega
  dsimp only [boxes]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hsum : ∑ k ∈ Finset.univ.erase i, (lower e i k - k.val) =
      ∑ k ∈ Finset.univ.erase i, (e k - k.val) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hne : k ≠ i := (Finset.mem_erase.mp hk).1
    simp [lower, Function.update_of_ne hne]
  rw [hsum, hi_val]
  omega

private lemma prod_updateRow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (i : Fin n)
    (r : Fin n → ℚ) (f : Fin n → ℚ) (hf : ∀ j, r j = f j * M i j)
    (σ : Equiv.Perm (Fin n)) :
    (∏ k : Fin n, Matrix.updateRow M i r (σ k) k) =
      f (σ⁻¹ i) * ∏ k : Fin n, M (σ k) k := by
  let k₀ := σ⁻¹ i
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]
  conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]
  have hk0 : σ k₀ = i := σ.apply_symm_apply i
  have h1 : Matrix.updateRow M i r (σ k₀) k₀ = f (σ⁻¹ i) * M (σ k₀) k₀ := by
    rw [hk0, Matrix.updateRow_self, hf]
  have hrest : (∏ k ∈ Finset.univ.erase k₀, Matrix.updateRow M i r (σ k) k) =
      ∏ k ∈ Finset.univ.erase k₀, M (σ k) k := by
    apply Finset.prod_congr rfl
    intro k hk
    have hkne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
    have hsne : σ k ≠ i := fun h => hkne (σ.injective (h.trans hk0.symm))
    rw [Matrix.updateRow_ne hsne]
  rw [h1, hrest, mul_assoc]

private lemma sum_det_updateRow_mul {n : ℕ} {e : Fin n → ℕ} (he : StrictMono e)
    (M : Matrix (Fin n) (Fin n) ℚ) :
    (∑ i : Fin n, (Matrix.updateRow M i (fun j => ((e i : ℚ) - (j.val : ℚ)) * M i j)).det) =
      (boxes e : ℚ) * M.det := by
  have hterm : ∀ i : Fin n,
      (Matrix.updateRow M i (fun j => ((e i : ℚ) - (j.val : ℚ)) * M i j)).det =
        ∑ σ : Equiv.Perm (Fin n),
          ((e i : ℚ) - ((σ⁻¹ i).val : ℚ)) *
            (((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ k : Fin n, M (σ k) k) := by
    intro i
    rw [Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ _
    rw [prod_updateRow M i _ (fun j => (e i : ℚ) - (j.val : ℚ)) (fun _ => rfl) σ]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner : ∀ σ : Equiv.Perm (Fin n),
      (∑ i : Fin n, ((e i : ℚ) - ((σ⁻¹ i).val : ℚ)) *
        (((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ k : Fin n, M (σ k) k)) =
      (boxes e : ℚ) * (((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ k : Fin n, M (σ k) k) := by
    intro σ
    rw [← Finset.sum_mul]
    congr 1
    have hperm : (∑ i : Fin n, ((σ⁻¹ i).val : ℚ)) = ∑ i : Fin n, (i.val : ℚ) :=
      Fintype.sum_equiv σ⁻¹ _ _ (fun _ => rfl)
    rw [Finset.sum_sub_distrib, hperm, ← Finset.sum_sub_distrib]
    dsimp only [boxes]
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact (Nat.cast_sub (strictMono_val_le he i)).symm
  simp_rw [hinner]
  rw [← Finset.mul_sum, ← Matrix.det_apply']

private lemma det_factMat_eq_card_div {n : ℕ} :
    ∀ (d : ℕ) (e : Fin n → ℕ), StrictMono e → boxes e = d →
      (factMat e).det = (Fintype.card (Filling d e) : ℚ) / (d.factorial : ℚ) := by
  classical
  intro d
  induction d with
  | zero =>
    intro e he hbox
    have he0 : e = Fin.val := (boxes_eq_zero_iff he).mp hbox
    subst he0
    rw [det_factMat_zero]
    have hcard : Fintype.card (Filling 0 (Fin.val : Fin n → ℕ)) = 1 := by
      unfold Filling
      simp
    rw [hcard]
    simp
  | succ d ih =>
    intro e he hbox
    have hsum_rows : (∑ i : Fin n,
        (Matrix.updateRow (factMat e) i
          (fun j => ((e i : ℚ) - (j.val : ℚ)) * factMat e i j)).det) =
        ((d + 1 : ℕ) : ℚ) * (factMat e).det := by
      rw [sum_det_updateRow_mul he (factMat e), hbox]
    have hfilter : (∑ i : Fin n,
        (Matrix.updateRow (factMat e) i
          (fun j => ((e i : ℚ) - (j.val : ℚ)) * factMat e i j)).det) =
        ∑ i ∈ Finset.univ.filter (available e),
          (Fintype.card (Filling d (lower e i)) : ℚ) / (d.factorial : ℚ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases ha : available e i
      · rw [if_pos ha]
        have hpos : 0 < e i := ha.1
        have hmat : Matrix.updateRow (factMat e) i
            (fun j => ((e i : ℚ) - (j.val : ℚ)) * factMat e i j) = factMat (lower e i) := by
          ext r j
          by_cases hr : r = i
          · subst hr
            simp only [Matrix.updateRow_self, factMat, Matrix.of_apply, lower, Function.update_self]
            exact factEntry_lower_pos hpos j.val
          · simp [Matrix.updateRow_ne hr, factMat, lower, Function.update_of_ne hr]
        have hbox' : boxes (lower e i) = d := by
          have hb := boxes_lower he ha
          omega
        rw [hmat, ih (lower e i) ha.2 hbox']
      · rw [if_neg ha]
        by_cases hpos : 0 < e i
        · have hnsm : ¬ StrictMono (lower e i) := fun hsm => ha ⟨hpos, hsm⟩
          obtain ⟨a, hne, hea⟩ := unavailable_eq_prev he hpos hnsm
          apply Matrix.det_zero_of_row_eq hne
          ext j
          simp only [Matrix.updateRow_self, Matrix.updateRow_ne hne, factMat, Matrix.of_apply]
          rw [factEntry_lower_pos hpos j.val, hea]
        · have he0 : e i = 0 := Nat.eq_zero_of_not_pos hpos
          apply Matrix.det_eq_zero_of_row_eq_zero i
          intro j
          simp only [Matrix.updateRow_self, factMat, Matrix.of_apply, he0]
          exact factEntry_lower_zero j.val
    have hcard : (Fintype.card (Filling (d + 1) e) : ℚ) =
        ∑ i ∈ Finset.univ.filter (available e), (Fintype.card (Filling d (lower e i)) : ℚ) := by
      unfold Filling
      rw [Fintype.card_sigma, Nat.cast_sum]
      exact (Finset.sum_subtype (Finset.univ.filter (available e))
        (fun x => Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ x, h⟩⟩)
        (fun j => (Fintype.card (Filling d (lower e j)) : ℚ))).symm
    have hsum2 : (∑ i ∈ Finset.univ.filter (available e),
        (Fintype.card (Filling d (lower e i)) : ℚ) / (d.factorial : ℚ)) =
        (Fintype.card (Filling (d + 1) e) : ℚ) / (d.factorial : ℚ) := by
      rw [← Finset.sum_div, hcard]
    rw [hfilter, hsum2] at hsum_rows
    have hd1 : ((d : ℚ) + 1) ≠ 0 := by positivity
    have hmul : ((d : ℚ) + 1) * (factMat e).det =
        (Fintype.card (Filling (d + 1) e) : ℚ) / (d.factorial : ℚ) := by
      simpa [Nat.cast_add, Nat.cast_one] using hsum_rows.symm
    rw [Nat.factorial_succ]
    push_cast
    calc
      (factMat e).det = (((d : ℚ) + 1) * (factMat e).det) / ((d : ℚ) + 1) := by
        field_simp [hd1]
      _ = ((Fintype.card (Filling (d + 1) e) : ℚ) / (d.factorial : ℚ)) / ((d : ℚ) + 1) := by
        rw [hmul]
      _ = (Fintype.card (Filling (d + 1) e) : ℚ) / (((d : ℚ) + 1) * (d.factorial : ℚ)) := by
        rw [div_div, mul_comm (d.factorial : ℚ) ((d : ℚ) + 1)]

private lemma revPerm_val {n : ℕ} (r : Slot n) : (Fin.revPerm r).val = n + n - (r.val + 1) :=
  Fin.val_rev r

private lemma color_val {n : ℕ} (r : Slot n) :
    (color r).val = if r.val < n then r.val else n + n - (r.val + 1) := by
  by_cases h : r.val < n
  · have hr : r = Fin.castAdd n ⟨r.val, h⟩ := by ext; simp
    rw [hr, color, Fin.addCases_left]
    simp [h]
  · have hr : r = Fin.natAdd n ⟨r.val - n, by omega⟩ := by ext; simp; omega
    rw [hr, color, Fin.addCases_right]
    simp only [Fin.val_rev, Fin.val_natAdd]
    rw [if_neg (by omega)]
    omega

private lemma color_revPerm {n : ℕ} (r : Slot n) : color (Fin.revPerm r) = color r := by
  ext
  rw [color_val, color_val, revPerm_val]
  split_ifs <;> omega

private lemma revPerm_ne_self {n : ℕ} (r : Slot n) : Fin.revPerm r ≠ r := by
  intro h
  have hv := congrArg Fin.val h
  rw [revPerm_val] at hv
  omega

private lemma color_eq_iff {n : ℕ} (r₁ r₂ : Slot n) :
    color r₁ = color r₂ ↔ r₁ = r₂ ∨ r₁ = Fin.revPerm r₂ := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    rw [color_val, color_val] at hv
    simp only [Fin.ext_iff, revPerm_val]
    split_ifs at hv <;> omega
  · rintro (rfl | rfl)
    · rfl
    · exact color_revPerm r₂

private lemma transpose_eq_self_iff {n : ℕ} (s : Diagram n) :
    S_mo_435254.transpose s = s ↔
      ∀ r₁ ∈ s.val, ∀ r₂ ∈ s.val, color r₁ = color r₂ → r₁ = r₂ := by
  constructor
  · intro hs r₁ hr₁ r₂ hr₂ hcol
    rcases (color_eq_iff r₁ r₂).mp hcol with rfl | hrev
    · rfl
    · exfalso
      have h1 : Fin.revPerm r₂ ∈ s.val := hrev ▸ hr₁
      rw [← hs] at h1
      dsimp only [S_mo_435254.transpose] at h1
      obtain ⟨u, hu, hu2⟩ := Finset.mem_map.mp h1
      have hu' : u = r₂ := Fin.revPerm.injective hu2
      subst hu'
      exact (Finset.mem_compl.mp hu) hr₂
  · intro hinj
    apply Subtype.ext
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      change r ∈ s.valᶜ.map Fin.revPerm.toEmbedding
      rw [Finset.mem_map]
      refine ⟨Fin.revPerm r, Finset.mem_compl.mpr ?_, ?_⟩
      · intro hmem
        exact revPerm_ne_self r (hinj (Fin.revPerm r) hmem r hr (color_revPerm r))
      · change Fin.revPerm (Fin.revPerm r) = r
        ext; rw [revPerm_val, revPerm_val]; omega
    · rw [(S_mo_435254.transpose s).property, s.property]

private lemma sum_single_eq_ones_iff {n : ℕ} (f : Fin n → Fin n) :
    (∑ i : Fin n, Finsupp.single (f i) 1) = ones n ↔ Function.Bijective f := by
  constructor
  · intro h
    refine (Fintype.bijective_iff_surjective_and_card f).mpr ⟨?_, rfl⟩
    intro j
    have hj := congrFun (congrArg DFunLike.coe h) j
    have hL : (∑ i : Fin n, Finsupp.single (f i) 1) j = ∑ i : Fin n, if f i = j then 1 else 0 := by
      simp [Finsupp.single_apply]
    have hR : ones n j = 1 := by
      simp [ones, Finsupp.single_apply]
    rw [hL, hR] at hj
    by_contra hne
    push Not at hne
    have h0 : (∑ x : Fin n, if f x = j then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      simp [hne x]
    rw [h0] at hj
    exact Nat.zero_ne_one hj
  · intro hf
    let e : Fin n ≃ Fin n := Equiv.ofBijective f hf
    exact Fintype.sum_equiv e (fun i => Finsupp.single (f i) 1) (fun j => Finsupp.single j 1)
      (fun _ => rfl)

private noncomputable def diagOfInj {n : ℕ} (R : Fin n → Slot n)
    (hRinj : Function.Injective R) : Diagram n :=
  ⟨Finset.univ.image R, by rw [Finset.card_image_of_injective _ hRinj, Finset.card_fin]⟩

private noncomputable def rangeEquiv {n : ℕ} (R : Fin n → Slot n)
    (hRinj : Function.Injective R) : Fin n ≃ (diagOfInj R hRinj).val :=
  Equiv.ofBijective (fun i => ⟨R i, Finset.mem_image_of_mem R (Finset.mem_univ i)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h => hRinj (congrArg Subtype.val h), by simp [(diagOfInj R hRinj).property]⟩)

private noncomputable def elemEquiv {n : ℕ} (s : Diagram n) : Fin n ≃ s.val :=
  Equiv.ofBijective
    (fun k => ⟨s.val.orderEmbOfFin s.property k, Finset.orderEmbOfFin_mem s.val s.property k⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h => (s.val.orderEmbOfFin s.property).injective (congrArg Subtype.val h),
       by simp [s.property]⟩)

private noncomputable def validPerm {n : ℕ} (R : Fin n → Slot n) (hRinj : Function.Injective R) :
    Equiv.Perm (Fin n) :=
  (rangeEquiv R hRinj).trans (elemEquiv (diagOfInj R hRinj)).symm

private lemma validPerm_apply {n : ℕ} (R : Fin n → Slot n) (hRinj : Function.Injective R) (i : Fin n) :
    (diagOfInj R hRinj).val.orderEmbOfFin (diagOfInj R hRinj).property (validPerm R hRinj i) = R i := by
  have h1 : (elemEquiv (diagOfInj R hRinj) (validPerm R hRinj i)).1 =
      (rangeEquiv R hRinj i).1 :=
    congrArg Subtype.val ((elemEquiv (diagOfInj R hRinj)).apply_symm_apply (rangeEquiv R hRinj i))
  exact h1

private noncomputable def validREquiv (n : ℕ) :
    {R : Fin n → Slot n // Function.Bijective (color ∘ R)} ≃
      {s : Diagram n // S_mo_435254.transpose s = s} × Equiv.Perm (Fin n) where
  toFun := fun ⟨R, hR⟩ =>
    have hRinj : Function.Injective R := fun a b hab => hR.1 (congrArg color hab)
    have hs : S_mo_435254.transpose (diagOfInj R hRinj) = diagOfInj R hRinj :=
      (transpose_eq_self_iff (diagOfInj R hRinj)).mpr (by
        intro r₁ hr₁ r₂ hr₂ hcol
        obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hr₁
        obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hr₂
        exact congrArg R (hR.1 hcol))
    (⟨diagOfInj R hRinj, hs⟩, validPerm R hRinj)
  invFun := fun ⟨⟨s, hs⟩, τ⟩ =>
    ⟨fun i => s.val.orderEmbOfFin s.property (τ i), by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro i₁ i₂ hcol
      have hmem₁ : s.val.orderEmbOfFin s.property (τ i₁) ∈ s.val :=
        Finset.orderEmbOfFin_mem s.val s.property (τ i₁)
      have hmem₂ : s.val.orderEmbOfFin s.property (τ i₂) ∈ s.val :=
        Finset.orderEmbOfFin_mem s.val s.property (τ i₂)
      have hinj := (transpose_eq_self_iff s).mp hs _ hmem₁ _ hmem₂ hcol
      have hemb := (s.val.orderEmbOfFin s.property).injective hinj
      exact τ.injective hemb⟩
  left_inv := fun ⟨R, hR⟩ => by
    apply Subtype.ext
    funext i
    exact validPerm_apply R (fun a b hab => hR.1 (congrArg color hab)) i
  right_inv := fun ⟨⟨s, hs⟩, τ⟩ => by
    dsimp only
    let R : Fin n → Slot n := fun i => s.val.orderEmbOfFin s.property (τ i)
    have hRinj : Function.Injective R := fun a b h =>
      τ.injective ((s.val.orderEmbOfFin s.property).injective h)
    have himg : (diagOfInj R hRinj).val = s.val := by
      apply Finset.eq_of_subset_of_card_le
      · intro r hr
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
        exact Finset.orderEmbOfFin_mem s.val s.property (τ i)
      · rw [(diagOfInj R hRinj).property, s.property]
    have hs'_eq : diagOfInj R hRinj = s := Subtype.ext himg
    apply Prod.ext
    · exact Subtype.ext hs'_eq
    · apply Equiv.ext
      intro i
      have hval := validPerm_apply R hRinj i
      have hcongr : (diagOfInj R hRinj).val.orderEmbOfFin (diagOfInj R hRinj).property
          (validPerm R hRinj i) =
          s.val.orderEmbOfFin s.property (validPerm R hRinj i) :=
        congrArg (fun d : Diagram n => d.val.orderEmbOfFin d.property _) hs'_eq
      rw [hcongr] at hval
      exact (s.val.orderEmbOfFin s.property).injective hval

private lemma prod_X_eq_monomial {K : Type} [CommRing K] {n : ℕ} (f : Fin n → Fin n) :
    (∏ i : Fin n, (X (f i) : MvPolynomial (Fin n) K)) =
      monomial (∑ i : Fin n, Finsupp.single (f i) 1) 1 := by
  have h : ∀ s : Finset (Fin n),
      (∏ i ∈ s, (X (f i) : MvPolynomial (Fin n) K)) =
        monomial (∑ i ∈ s, Finsupp.single (f i) 1) 1 := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has, ih, X, monomial_mul, one_mul]
  exact h Finset.univ

private lemma sum_ite_eq_sum_subtype {α M : Type*} [Fintype α] [AddCommMonoid M]
    (p : α → Prop) [DecidablePred p] (f : α → M) [Fintype {a : α // p a}] :
    (∑ a : α, if p a then f a else 0) = ∑ a : {a : α // p a}, f a.1 := by
  rw [← Finset.sum_filter]
  convert Finset.sum_subtype (Finset.univ.filter p)
    (fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) f

private lemma intCast_coeff {K : Type} [CommRing K] {n : ℕ} (m : Fin n →₀ ℕ)
    (u : ℤˣ) (p : MvPolynomial (Fin n) K) :
    MvPolynomial.coeff m (((u : ℤ) : MvPolynomial (Fin n) K) * p) =
      ((u : ℤ) : K) * MvPolynomial.coeff m p := by
  rw [← map_intCast (MvPolynomial.C : K →+* MvPolynomial (Fin n) K), MvPolynomial.coeff_C_mul]

private lemma det_transpose_apply' {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    M.det = ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : R) * ∏ k : Fin n, M k (σ k) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.transpose_apply]

private lemma coeff_ones_kernel_det {K : Type} [CommRing K] [Algebra ℚ K] {n : ℕ} (x : Fin n → K) :
    MvPolynomial.coeff (ones n) (kernel x).det =
      ∑ s : Diagram n, if S_mo_435254.transpose s = s then
        algebraMap ℚ K (factMat (positions s)).det * schur (List.ofFn x) s else 0 := by
  classical
  rw [Matrix.det_apply', MvPolynomial.coeff_sum]
  have hσ : ∀ σ : Equiv.Perm (Fin n),
      MvPolynomial.coeff (ones n)
          (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) K) * ∏ i : Fin n, (kernel x) (σ i) i) =
        ∑ R : Fin n → Slot n,
          ((Equiv.Perm.sign σ : ℤ) : K) *
            if Function.Bijective (color ∘ R) then
              ∏ i : Fin n, algebraMap ℚ K (factEntry (R i) (σ i)) * hEntry (List.ofFn x) (R i) i
            else 0 := by
    intro σ
    rw [intCast_coeff]
    have hprod : (∏ i : Fin n, (kernel x) (σ i) i) =
        ∑ R : Fin n → Slot n,
          (C (∏ i : Fin n, algebraMap ℚ K (factEntry (R i) (σ i)) *
            hEntry (List.ofFn x) (R i) i)) *
            monomial (∑ i : Fin n, Finsupp.single (color (R i)) 1) 1 := by
      simp only [kernel, Matrix.of_apply]
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro R _
      rw [Finset.prod_mul_distrib, mul_comm, prod_X_eq_monomial, map_prod]
    rw [hprod, MvPolynomial.coeff_sum]
    have hsumR : (∑ R : Fin n → Slot n,
        MvPolynomial.coeff (ones n)
          (C (∏ i : Fin n, algebraMap ℚ K (factEntry (R i) (σ i)) * hEntry (List.ofFn x) (R i) i) *
            monomial (∑ i : Fin n, Finsupp.single (color (R i)) 1) 1)) =
        ∑ R : Fin n → Slot n,
          if Function.Bijective (color ∘ R) then
            ∏ i : Fin n, algebraMap ℚ K (factEntry (R i) (σ i)) * hEntry (List.ofFn x) (R i) i
          else 0 := by
      apply Finset.sum_congr rfl
      intro R _
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
      by_cases hR : Function.Bijective (color ∘ R)
      · have heq : (∑ i : Fin n, Finsupp.single (color (R i)) 1) = ones n :=
          (sum_single_eq_ones_iff (color ∘ R)).mpr hR
        rw [if_pos heq, mul_one, if_pos hR]
      · have hne : (∑ i : Fin n, Finsupp.single (color (R i)) 1) ≠ ones n :=
          fun h => hR ((sum_single_eq_ones_iff (color ∘ R)).mp h)
        rw [if_neg hne, mul_zero, if_neg hR]
    rw [hsumR, Finset.mul_sum]
  simp_rw [hσ]
  rw [Finset.sum_comm]
  have hsub : (∑ R : Fin n → Slot n, ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : K) * if Function.Bijective (color ∘ R) then
        ∏ i : Fin n, algebraMap ℚ K (factEntry (R i) (σ i)) * hEntry (List.ofFn x) (R i) i
      else 0) =
      ∑ R : {R : Fin n → Slot n // Function.Bijective (color ∘ R)},
        ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : K) *
            ∏ i : Fin n, algebraMap ℚ K (factEntry (R.1 i) (σ i)) *
              hEntry (List.ofFn x) (R.1 i) i := by
    have hlhs : (∑ R : Fin n → Slot n, ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : K) * if Function.Bijective (color ∘ R) then
          ∏ i : Fin n, algebraMap ℚ K (factEntry (R i) (σ i)) * hEntry (List.ofFn x) (R i) i
        else 0) =
        ∑ R : Fin n → Slot n, if Function.Bijective (color ∘ R) then
          ∑ σ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign σ : ℤ) : K) *
              ∏ i : Fin n, algebraMap ℚ K (factEntry (R i) (σ i)) * hEntry (List.ofFn x) (R i) i
        else 0 := by
      apply Finset.sum_congr rfl
      intro R _
      by_cases hR : Function.Bijective (color ∘ R)
      · simp only [if_pos hR]
      · simp only [if_neg hR, mul_zero, Finset.sum_const_zero]
    rw [hlhs, sum_ite_eq_sum_subtype]
  rw [hsub]
  rw [Fintype.sum_equiv (validREquiv n) _ (fun p =>
      ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : K) *
          ∏ i : Fin n,
            algebraMap ℚ K (factEntry (positions p.1.1 (p.2 i)) (σ i)) *
              hEntry (List.ofFn x) (positions p.1.1 (p.2 i)) i)]
  · rw [Fintype.sum_prod_type]
    have hdiag : ∀ s : {s : Diagram n // S_mo_435254.transpose s = s},
        (∑ τ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i : Fin n,
            algebraMap ℚ K (factEntry (positions s.1 (τ i)) (σ i)) *
              hEntry (List.ofFn x) (positions s.1 (τ i)) i) =
          algebraMap ℚ K (factMat (positions s.1)).det * schur (List.ofFn x) s.1 := by
      intro ⟨s, _⟩
      let e := positions s
      have hre : ∀ τ : Equiv.Perm (Fin n),
          (∑ σ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i : Fin n,
              algebraMap ℚ K (factEntry (e (τ i)) (σ i)) *
                hEntry (List.ofFn x) (e (τ i)) i) =
          (∑ ρ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign ρ : ℤ) : K) * ∏ k : Fin n, algebraMap ℚ K (factEntry (e k) (ρ k))) *
          (((Equiv.Perm.sign τ⁻¹ : ℤ) : K) * ∏ k : Fin n, hEntry (List.ofFn x) (e k) (τ⁻¹ k)) := by
        intro τ
        have hmul : (∑ σ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i : Fin n,
              algebraMap ℚ K (factEntry (e (τ i)) (σ i)) * hEntry (List.ofFn x) (e (τ i)) i) =
            ∑ ρ : Equiv.Perm (Fin n),
              ((Equiv.Perm.sign (ρ * τ) : ℤ) : K) * ∏ i : Fin n,
                algebraMap ℚ K (factEntry (e (τ i)) ((ρ * τ) i)) *
                  hEntry (List.ofFn x) (e (τ i)) i :=
          (Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun _ => rfl)).symm
        rw [hmul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro ρ _
        have hsign : Equiv.Perm.sign (ρ * τ) = Equiv.Perm.sign ρ * Equiv.Perm.sign τ := map_mul _ _ _
        have hsign_inv : Equiv.Perm.sign τ⁻¹ = Equiv.Perm.sign τ := Equiv.Perm.sign_inv τ
        have hp1 : (∏ i : Fin n, algebraMap ℚ K (factEntry (e (τ i)) ((ρ * τ) i))) =
            ∏ k : Fin n, algebraMap ℚ K (factEntry (e k) (ρ k)) :=
          Fintype.prod_equiv τ _ (fun k => algebraMap ℚ K (factEntry (e k) (ρ k)))
            (fun i => by simp [Equiv.Perm.mul_apply])
        have hp2 : (∏ i : Fin n, hEntry (List.ofFn x) (e (τ i)) i) =
            ∏ k : Fin n, hEntry (List.ofFn x) (e k) (τ⁻¹ k) :=
          Fintype.prod_equiv τ _ (fun k => hEntry (List.ofFn x) (e k) (τ⁻¹ k))
            (fun i => by simp)
        rw [Finset.prod_mul_distrib, hp1, hp2, hsign, ← hsign_inv]
        push_cast
        ring
      rw [Finset.sum_congr rfl (fun τ _ => hre τ), ← Finset.mul_sum]
      have hschur : (∑ τ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign τ⁻¹ : ℤ) : K) * ∏ k : Fin n, hEntry (List.ofFn x) (e k) (τ⁻¹ k)) =
          schur (List.ofFn x) s := by
        calc (∑ τ : Equiv.Perm (Fin n),
              ((Equiv.Perm.sign τ⁻¹ : ℤ) : K) * ∏ k : Fin n, hEntry (List.ofFn x) (e k) (τ⁻¹ k))
            = ∑ τ : Equiv.Perm (Fin n),
                ((Equiv.Perm.sign τ : ℤ) : K) * ∏ k : Fin n, hEntry (List.ofFn x) (e k) (τ k) :=
              Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ (fun _ => rfl)
          _ = (Matrix.of fun i j : Fin n => hEntry (List.ofFn x) (e i) j.val).det := by
              rw [det_transpose_apply']
              simp only [Matrix.of_apply]
          _ = schur (List.ofFn x) s := rfl
      have hfact : (∑ ρ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign ρ : ℤ) : K) * ∏ k : Fin n, algebraMap ℚ K (factEntry (e k) (ρ k))) =
          algebraMap ℚ K (factMat e).det := by
        rw [det_transpose_apply', map_sum]
        apply Finset.sum_congr rfl
        intro ρ _
        rw [map_mul, map_intCast, map_prod]
        rfl
      rw [hschur, hfact]
    simp_rw [hdiag]
    exact (sum_ite_eq_sum_subtype (fun s : Diagram n => S_mo_435254.transpose s = s)
      (fun s => algebraMap ℚ K (factMat (positions s)).det * schur (List.ofFn x) s)).symm
  · intro ⟨R, hR⟩
    apply Finset.sum_congr rfl
    intro σ _
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    have hpos' : positions ((validREquiv n) ⟨R, hR⟩).1.1 (((validREquiv n) ⟨R, hR⟩).2 i) = (R i).val :=
      congrArg Fin.val (congrFun (congrArg Subtype.val ((validREquiv n).left_inv ⟨R, hR⟩)) i)
    rw [hpos']

end OMA.P_mo_435254

/-- Proves the closed determinant formula for the sum over self-conjugate diagrams by expanding
the determinant at monomial `ones n`, bijecting valid slot selections with self-conjugate diagrams
times row permutations, and identifying the resulting factorial matrix determinant with the number
of standard fillings divided by `|λ|!`. -/
theorem OMA.solution : type_of% @OMA.S_mo_435254.main := by
  intro K _ _ n x
  rw [OMA.P_mo_435254.coeff_ones_kernel_det]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs with hs
  · have hsm : StrictMono (OMA.S_mo_435254.positions s) := by
      intro a b hab
      exact (s.val.orderEmbOfFin s.property).strictMono hab
    rw [OMA.P_mo_435254.det_factMat_eq_card_div (OMA.S_mo_435254.boxes (OMA.S_mo_435254.positions s))
      (OMA.S_mo_435254.positions s) hsm rfl]
  · rfl

