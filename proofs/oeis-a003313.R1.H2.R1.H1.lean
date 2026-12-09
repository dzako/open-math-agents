import OMAReductions.R_oeis_a003313_R1_H2_R1

namespace OMA.R_oeis_a003313_R1_H2_R1_H1_Aux

open OMA.S_oeis_a003313

private def nextVals (bound : ℕ) (ch : List ℕ) : List ℕ :=
  let last := ch.headD 0
  let raw := ch.flatMap fun a => ch.filterMap fun b =>
    let s := a + b
    if last < s ∧ bound ≤ s ∧ s ≤ 255 then some s else none
  raw.dedup

private def checkFrom (shift minW : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, 0, ch => (Nat.digits 2 (ch.headD 0)).sum < minW
  | r, k + 1, ch =>
    (Nat.digits 2 (ch.headD 0)).sum < minW &&
    let bound := 2 ^ (r + 1 - shift)
    (nextVals bound ch).all fun s => checkFrom shift minW (r + 1) k (s :: ch)

private lemma test_w3 : checkFrom 1 3 0 8 [1] = true := by decide

private lemma test_w5_5a : checkFrom 2 5 5 4 [32, 16, 8, 4, 2, 1] = true := by decide
private lemma test_w5_5b : checkFrom 2 5 5 4 [24, 16, 8, 4, 2, 1] = true := by decide
private lemma test_w5_5c : checkFrom 2 5 5 4 [20, 16, 8, 4, 2, 1] = true := by decide
private lemma test_w5_5d : checkFrom 2 5 5 4 [18, 16, 8, 4, 2, 1] = true := by decide
private lemma test_w5_5e : checkFrom 2 5 5 4 [17, 16, 8, 4, 2, 1] = true := by decide

private lemma test_w5_4a : checkFrom 2 5 4 5 [16, 8, 4, 2, 1] = true := by
  have h5 : nextVals (2 ^ (4 + 1 - 2)) [16, 8, 4, 2, 1] = [32, 24, 20, 18, 17] := by decide
  simp only [checkFrom, h5, List.all_cons, List.all_nil, Bool.and_true]
  change (decide ((Nat.digits 2 ([16, 8, 4, 2, 1].headD 0)).sum < 5) &&
    (checkFrom 2 5 5 4 [32, 16, 8, 4, 2, 1] &&
      (checkFrom 2 5 5 4 [24, 16, 8, 4, 2, 1] &&
        (checkFrom 2 5 5 4 [20, 16, 8, 4, 2, 1] &&
          (checkFrom 2 5 5 4 [18, 16, 8, 4, 2, 1] &&
            checkFrom 2 5 5 4 [17, 16, 8, 4, 2, 1]))))) = true
  rw [test_w5_5a, test_w5_5b, test_w5_5c, test_w5_5d, test_w5_5e]
  decide
private lemma test_w5_4b : checkFrom 2 5 4 5 [12, 8, 4, 2, 1] = true := by decide
private lemma test_w5_4c : checkFrom 2 5 4 5 [10, 8, 4, 2, 1] = true := by decide
private lemma test_w5_4d : checkFrom 2 5 4 5 [9, 8, 4, 2, 1] = true := by decide

private lemma test_w5_3a : checkFrom 2 5 3 6 [8, 4, 2, 1] = true := by
  have h4 : nextVals (2 ^ (3 + 1 - 2)) [8, 4, 2, 1] = [16, 12, 10, 9] := by decide
  simp only [checkFrom, h4, List.all_cons, List.all_nil, Bool.and_true]
  change (decide ((Nat.digits 2 ([8, 4, 2, 1].headD 0)).sum < 5) &&
    (checkFrom 2 5 4 5 [16, 8, 4, 2, 1] &&
      (checkFrom 2 5 4 5 [12, 8, 4, 2, 1] &&
        (checkFrom 2 5 4 5 [10, 8, 4, 2, 1] && checkFrom 2 5 4 5 [9, 8, 4, 2, 1])))) = true
  rw [test_w5_4a, test_w5_4b, test_w5_4c, test_w5_4d]
  decide
private lemma test_w5_3b : checkFrom 2 5 3 6 [6, 4, 2, 1] = true := by decide
private lemma test_w5_3c : checkFrom 2 5 3 6 [5, 4, 2, 1] = true := by decide
private lemma test_w5_3d : checkFrom 2 5 3 6 [6, 3, 2, 1] = true := by decide
private lemma test_w5_3e : checkFrom 2 5 3 6 [5, 3, 2, 1] = true := by decide
private lemma test_w5_3f : checkFrom 2 5 3 6 [4, 3, 2, 1] = true := by decide

private lemma test_w5 : checkFrom 2 5 0 9 [1] = true := by
  have h1 : nextVals (2 ^ (0 + 1 - 2)) [1] = [2] := by decide
  have h2 : nextVals (2 ^ (1 + 1 - 2)) [2, 1] = [4, 3] := by decide
  have h3a : nextVals (2 ^ (2 + 1 - 2)) [4, 2, 1] = [8, 6, 5] := by decide
  have h3b : nextVals (2 ^ (2 + 1 - 2)) [3, 2, 1] = [6, 5, 4] := by decide
  simp only [checkFrom, h1, h2, h3a, h3b, List.all_cons, List.all_nil, Bool.and_true]
  change (decide ((Nat.digits 2 ([1].headD 0)).sum < 5) &&
    (decide ((Nat.digits 2 ([2, 1].headD 0)).sum < 5) &&
      ((decide ((Nat.digits 2 ([4, 2, 1].headD 0)).sum < 5) &&
          (checkFrom 2 5 3 6 [8, 4, 2, 1] &&
            (checkFrom 2 5 3 6 [6, 4, 2, 1] && checkFrom 2 5 3 6 [5, 4, 2, 1]))) &&
        (decide ((Nat.digits 2 ([3, 2, 1].headD 0)).sum < 5) &&
          (checkFrom 2 5 3 6 [6, 3, 2, 1] &&
            (checkFrom 2 5 3 6 [5, 3, 2, 1] && checkFrom 2 5 3 6 [4, 3, 2, 1])))))) = true
  rw [test_w5_3a, test_w5_3b, test_w5_3c, test_w5_3d, test_w5_3e, test_w5_3f]
  decide

private lemma checkFrom_head {shift minW r k : ℕ} {ch : List ℕ}
    (h : checkFrom shift minW r k ch = true) :
    (Nat.digits 2 (ch.headD 0)).sum < minW := by
  cases k with
  | zero => simpa [checkFrom] using h
  | succ k' =>
    simp only [checkFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1

private lemma isAdditionChain_pos {n r : ℕ} {c : ℕ → ℕ}
    (hc : IsAdditionChain n r c) : ∀ i ≤ r, 1 ≤ c i := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [hc.1]
    · obtain ⟨j, hj, k, _, hij⟩ := hc.2.2 i hipos hi
      have hj1 := ih j hj (le_trans (le_of_lt hj) hi)
      rw [hij]
      omega

private def IsValidDescChain : List ℕ → Prop
  | [] => False
  | [x] => x = 1
  | x :: y :: rest =>
    y < x ∧ (∃ a ∈ y :: rest, ∃ b ∈ y :: rest, x = a + b) ∧ IsValidDescChain (y :: rest)

private lemma isValidDescChain_pos {ch : List ℕ} (h : IsValidDescChain ch) :
    ∀ x ∈ ch, 1 ≤ x := by
  induction ch with
  | nil => contradiction
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [IsValidDescChain] at h
      intro y hy
      simp only [List.mem_singleton] at hy
      omega
    | cons z tail =>
      rcases h with ⟨hxz, _, hrest⟩
      have ih' := ih hrest
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · have hz := ih' z List.mem_cons_self
        omega
      · exact ih' y hy'

private lemma isValidDescChain_headD_ge {ch : List ℕ} (h : IsValidDescChain ch) :
    ∀ x ∈ ch, x ≤ ch.headD 0 := by
  induction ch with
  | nil => contradiction
  | cons x rest ih =>
    cases rest with
    | nil =>
      intro y hy
      simp only [List.mem_singleton] at hy
      subst hy
      simp
    | cons z tail =>
      rcases h with ⟨_, _, hrest⟩
      have ih' := ih hrest
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · simp
      · have hyz := ih' y hy'
        simp only [List.headD_cons] at hyz ⊢
        omega

private lemma isValidDescChain_of_pairwise {ch : List ℕ}
    (hne : ch ≠ [])
    (hpw : ch.Pairwise (· > ·))
    (hpos : ∀ x ∈ ch, 1 ≤ x)
    (hlast : ch.getLast hne = 1)
    (hstep : ∀ x ∈ ch, 1 < x → ∃ a ∈ ch, ∃ b ∈ ch, x = a + b) :
    IsValidDescChain ch := by
  induction ch with
  | nil => exact absurd rfl hne
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast_singleton] at hlast
      exact hlast
    | cons z tail =>
      have hpw' := List.pairwise_cons.mp hpw
      have hxz : z < x := hpw'.1 z List.mem_cons_self
      refine ⟨hxz, ?_, ih (List.cons_ne_nil z tail) hpw'.2 ?_ ?_ ?_⟩
      · have hz1 : 1 ≤ z := hpos z (List.mem_cons_of_mem x List.mem_cons_self)
        have hx1 : 1 < x := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := hstep x List.mem_cons_self hx1
        have ha_mem : a ∈ z :: tail := by
          rcases List.mem_cons.mp ha with rfl | ha'
          · have hb1 : 1 ≤ b := hpos b hb
            omega
          · exact ha'
        have hb_mem : b ∈ z :: tail := by
          rcases List.mem_cons.mp hb with rfl | hb'
          · have ha1 : 1 ≤ a := hpos a ha
            omega
          · exact hb'
        exact ⟨a, ha_mem, b, hb_mem, hab⟩
      · intro y hy
        exact hpos y (List.mem_cons_of_mem x hy)
      · simpa using hlast
      · intro y hy hy1
        obtain ⟨a, ha, b, hb, hab⟩ := hstep y (List.mem_cons_of_mem x hy) hy1
        have hyx : y < x := hpw'.1 y hy
        have ha_mem : a ∈ z :: tail := by
          rcases List.mem_cons.mp ha with rfl | ha'
          · omega
          · exact ha'
        have hb_mem : b ∈ z :: tail := by
          rcases List.mem_cons.mp hb with rfl | hb'
          · omega
          · exact hb'
        exact ⟨a, ha_mem, b, hb_mem, hab⟩

private lemma mem_nextVals {bound : ℕ} {ch : List ℕ} {x a b : ℕ}
    (ha : a ∈ ch) (hb : b ∈ ch) (hab : x = a + b)
    (hlt : ch.headD 0 < x) (hbd : bound ≤ x) (hle : x ≤ 255) :
    x ∈ nextVals bound ch := by
  unfold nextVals
  rw [List.mem_dedup, List.mem_flatMap]
  refine ⟨a, ha, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨b, hb, ?_⟩
  simp only [← hab, hbd, hle, and_true]
  rw [if_pos (by simpa [List.headD] using hlt)]

private lemma isValidDescChain_checkFrom {shift minW maxR : ℕ}
    (hbase : checkFrom shift minW 0 maxR [1] = true) :
    ∀ {ch : List ℕ}, IsValidDescChain ch → (∀ x ∈ ch, x ≤ 255) →
      2 ^ (ch.length - 1 - shift) ≤ ch.headD 0 →
      ch.length - 1 ≤ maxR →
      checkFrom shift minW (ch.length - 1) (maxR - (ch.length - 1)) ch = true
  | [], h, _, _, _ => by contradiction
  | [x], h, _, _, _ => by
    simp only [IsValidDescChain] at h
    subst h
    simpa using hbase
  | x :: y :: rest, h, hle, hbd, hmax => by
    rcases h with ⟨hyx, ⟨a, ha, b, hb, hab⟩, hsub⟩
    have hsub_le : ∀ z ∈ y :: rest, z ≤ 255 :=
      fun z hz => hle z (List.mem_cons_of_mem x hz)
    have ha_le : a ≤ y := isValidDescChain_headD_ge hsub a ha
    have hb_le : b ≤ y := isValidDescChain_headD_ge hsub b hb
    have hx_le : x ≤ 2 * y := by omega
    have hy_pos : 1 ≤ y := isValidDescChain_pos hsub y List.mem_cons_self
    have hsub_bd : 2 ^ ((y :: rest).length - 1 - shift) ≤ (y :: rest).headD 0 := by
      simp only [List.headD_cons]
      by_cases hs : shift ≤ (y :: rest).length - 1
      · have hexp : (x :: y :: rest).length - 1 - shift =
            ((y :: rest).length - 1 - shift) + 1 := by
          simp only [List.length_cons] at hs ⊢
          omega
        have hbd' : 2 ^ ((y :: rest).length - 1 - shift) * 2 ≤ x := by
          rw [← pow_succ, ← hexp]
          exact hbd
        omega
      · have hzero : (y :: rest).length - 1 - shift = 0 := by omega
        rw [hzero, pow_zero]
        exact hy_pos
    have hlen : (x :: y :: rest).length - 1 = ((y :: rest).length - 1) + 1 := by
      simp only [List.length_cons]
      omega
    have ih := isValidDescChain_checkFrom hbase hsub hsub_le hsub_bd (by omega)
    have hk : maxR - ((y :: rest).length - 1) = (maxR - ((x :: y :: rest).length - 1)) + 1 := by
      omega
    rw [hk] at ih
    simp only [checkFrom, Bool.and_eq_true, List.all_eq_true] at ih
    have hnext : x ∈ nextVals (2 ^ ((y :: rest).length - 1 + 1 - shift)) (y :: rest) := by
      refine mem_nextVals ha hb hab (by simpa using hyx) ?_ (hle x List.mem_cons_self)
      simp only [List.headD_cons] at hbd
      rwa [← hlen]
    have hres := ih.2 x hnext
    rwa [← hlen] at hres

private lemma chain_compression {n r : ℕ} {c : ℕ → ℕ}
    (hn : 1 < n) (hn255 : n ≤ 255) (hc : IsAdditionChain n r c) :
    ∃ ch : List ℕ, IsValidDescChain ch ∧ ch.headD 0 = n ∧
      ch.length ≤ r + 1 ∧ ∀ x ∈ ch, x ≤ 255 := by
  let S : Finset ℕ := ((Finset.range (r + 1)).image c).filter (· ≤ n)
  let ch : List ℕ := S.sort (· ≥ ·)
  have hc_pos : ∀ i ≤ r, 1 ≤ c i := isAdditionChain_pos hc
  have h1_mem : 1 ∈ ch := by
    rw [Finset.mem_sort]
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ r), hc.1⟩, ?_⟩
    omega
  have hn_mem : n ∈ ch := by
    rw [Finset.mem_sort]
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (Nat.lt_succ_self r), hc.2.1⟩, le_rfl⟩
  have hne : ch ≠ [] := List.ne_nil_of_mem hn_mem
  have hpw : ch.Pairwise (· > ·) := by
    have hs := Finset.pairwise_sort S (· ≥ ·)
    have hnd := Finset.sort_nodup (r := (· ≥ ·)) (s := S)
    rw [List.pairwise_iff_getElem] at hs ⊢
    intro i j hi hj hij
    have hge : ch[i] ≥ ch[j] := hs i j hi hj hij
    have hne_ij : ch[i] ≠ ch[j] :=
      fun heq => Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff hnd).mp heq)
    omega
  have hmem_bounds : ∀ x ∈ ch, 1 ≤ x ∧ x ≤ n := by
    intro x hx
    rw [Finset.mem_sort, Finset.mem_filter, Finset.mem_image] at hx
    rcases hx with ⟨⟨i, hi, rfl⟩, hxn⟩
    exact ⟨hc_pos i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), hxn⟩
  have hhead : ch.headD 0 = n := by
    cases hch : ch with
    | nil => exact absurd hch hne
    | cons hd tl =>
      simp only [List.headD_cons]
      have hhd_le : hd ≤ n := (hmem_bounds hd (hch ▸ List.mem_cons_self)).2
      rcases List.mem_cons.mp (hch ▸ hn_mem) with rfl | hn_tl
      · rfl
      · have hpw' := List.pairwise_cons.mp (hch ▸ hpw)
        have := hpw'.1 n hn_tl
        omega
  have hlast : ch.getLast hne = 1 := by
    have hl_mem := List.getLast_mem hne
    have hl_ge : 1 ≤ ch.getLast hne := (hmem_bounds _ hl_mem).1
    by_contra hne1
    have h1_lt : 1 < ch.getLast hne := by omega
    obtain ⟨i, hi, hi1⟩ := List.mem_iff_getElem.mp h1_mem
    have hlen_pos : 0 < ch.length := List.length_pos_of_ne_nil hne
    have hlast_eq : ch.getLast hne = ch[ch.length - 1]'(by omega) :=
      List.getLast_eq_getElem hne
    have hilt : i < ch.length - 1 := by
      have : i ≤ ch.length - 1 := Nat.le_pred_of_lt hi
      rcases eq_or_lt_of_le this with hieq | hilt
      · have : ch[i] = ch[ch.length - 1]'(by omega) := by simp [hieq]
        rw [hi1, ← hlast_eq] at this
        omega
      · exact hilt
    have hpw_get := List.pairwise_iff_getElem.mp hpw
    have := hpw_get i (ch.length - 1) hi (by omega) hilt
    rw [hi1, ← hlast_eq] at this
    omega
  have hstep : ∀ x ∈ ch, 1 < x → ∃ a ∈ ch, ∃ b ∈ ch, x = a + b := by
    intro x hx hx1
    rw [Finset.mem_sort, Finset.mem_filter, Finset.mem_image] at hx
    rcases hx with ⟨⟨i, hi, rfl⟩, hxn⟩
    have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hi_pos : 1 ≤ i := by
      by_contra hi0
      have hi0' : i = 0 := by omega
      subst hi0'
      rw [hc.1] at hx1
      omega
    obtain ⟨j, hj, k, hk, hij⟩ := hc.2.2 i hi_pos hi_le
    have hj_le : j ≤ r := le_trans (le_of_lt hj) hi_le
    have hk_le : k ≤ r := le_trans (le_of_lt hk) hi_le
    have hcj_pos := hc_pos j hj_le
    have hck_pos := hc_pos k hk_le
    have hcj_mem : c j ∈ ch := by
      rw [Finset.mem_sort, Finset.mem_filter]
      refine ⟨Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le), rfl⟩, ?_⟩
      omega
    have hck_mem : c k ∈ ch := by
      rw [Finset.mem_sort, Finset.mem_filter]
      refine ⟨Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), rfl⟩, ?_⟩
      omega
    exact ⟨c j, hcj_mem, c k, hck_mem, hij⟩
  refine ⟨ch, isValidDescChain_of_pairwise hne hpw (fun x hx => (hmem_bounds x hx).1) hlast hstep,
    hhead, ?_, fun x hx => le_trans (hmem_bounds x hx).2 hn255⟩
  calc ch.length = S.card := Finset.length_sort _
    _ ≤ ((Finset.range (r + 1)).image c).card := Finset.card_filter_le _ _
    _ ≤ (Finset.range (r + 1)).card := Finset.card_image_le
    _ = r + 1 := Finset.card_range _

end OMA.R_oeis_a003313_R1_H2_R1_H1_Aux

theorem OMA.solution : OMA.R_oeis_a003313_R1_H2_R1.H1 := by
  intro n hn31 hn256 hw r c hc
  have hn255 : n ≤ 255 := by
    by_contra h
    have h256 : n = 256 := by omega
    subst h256
    have hw1 : OMA.S_oeis_a003313.binaryWeight 256 = 1 := by decide
    omega
  have hn_log : Nat.log 2 n ≤ 7 := by
    have : n < 2 ^ 8 := by omega
    have := Nat.log_lt_of_lt_pow (by omega) this
    omega
  have hpow_log : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  obtain ⟨ch, hvalid, hhead, hlen, hle255⟩ :=
    OMA.R_oeis_a003313_R1_H2_R1_H1_Aux.chain_compression (by omega) hn255 hc
  have hch_pos : 1 ≤ ch.length := by
    cases ch with
    | nil => contradiction
    | cons _ _ => simp
  have hw_le8 : OMA.S_oeis_a003313.binaryWeight n ≤ 8 := by
    unfold OMA.S_oeis_a003313.binaryWeight
    have hlen_dig : (Nat.digits 2 n).length ≤ 8 := by
      rw [Nat.length_digits 2 n (by decide) (by omega)]
      omega
    have hsum_le : (Nat.digits 2 n).sum ≤ (Nat.digits 2 n).length := by
      have hd : ∀ d ∈ Nat.digits 2 n, d ≤ 1 := fun d hd =>
        Nat.lt_succ_iff.mp (Nat.digits_lt_base (by decide) hd)
      generalize Nat.digits 2 n = ds at hd ⊢
      induction ds with
      | nil => simp
      | cons a l ih =>
        simp only [List.sum_cons, List.length_cons]
        have ha := hd a List.mem_cons_self
        have hl := ih (fun d h => hd d (List.mem_cons_of_mem a h))
        omega
    omega
  by_cases hw4 : OMA.S_oeis_a003313.binaryWeight n ≤ 4
  · have hclog : Nat.clog 2 (OMA.S_oeis_a003313.binaryWeight n) = 2 := by
      have : OMA.S_oeis_a003313.binaryWeight n = 3 ∨
          OMA.S_oeis_a003313.binaryWeight n = 4 := by omega
      rcases this with h | h <;> rw [h] <;> decide
    rw [hclog]
    by_contra hlt
    have hmaxr : ch.length - 1 ≤ 8 := by omega
    have hbd : 2 ^ (ch.length - 1 - 1) ≤ ch.headD 0 := by
      rw [hhead]
      exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hpow_log
    have hcf := OMA.R_oeis_a003313_R1_H2_R1_H1_Aux.isValidDescChain_checkFrom
      OMA.R_oeis_a003313_R1_H2_R1_H1_Aux.test_w3 hvalid hle255 hbd hmaxr
    have hbad := OMA.R_oeis_a003313_R1_H2_R1_H1_Aux.checkFrom_head hcf
    rw [hhead] at hbad
    unfold OMA.S_oeis_a003313.binaryWeight at hw
    omega
  · have hclog : Nat.clog 2 (OMA.S_oeis_a003313.binaryWeight n) = 3 := by
      have : OMA.S_oeis_a003313.binaryWeight n = 5 ∨
          OMA.S_oeis_a003313.binaryWeight n = 6 ∨
          OMA.S_oeis_a003313.binaryWeight n = 7 ∨
          OMA.S_oeis_a003313.binaryWeight n = 8 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> decide
    rw [hclog]
    by_contra hlt
    have hmaxr : ch.length - 1 ≤ 9 := by omega
    have hbd : 2 ^ (ch.length - 1 - 2) ≤ ch.headD 0 := by
      rw [hhead]
      exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hpow_log
    have hcf := OMA.R_oeis_a003313_R1_H2_R1_H1_Aux.isValidDescChain_checkFrom
      OMA.R_oeis_a003313_R1_H2_R1_H1_Aux.test_w5 hvalid hle255 hbd hmaxr
    have hbad := OMA.R_oeis_a003313_R1_H2_R1_H1_Aux.checkFrom_head hcf
    rw [hhead] at hbad
    unfold OMA.S_oeis_a003313.binaryWeight at hw4
    omega
