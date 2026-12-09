import OMAStatements.S_mo_91959

namespace OMA.P_mo_91959

open OMA.S_mo_91959

private lemma mk3_strictMono {a b c : Fin 5} (hab : a < b) (hbc : b < c) :
    ∀ i j : Fin 3, i < j → (![a, b, c] : Fin 3 → Fin 5) i < (![a, b, c] : Fin 3 → Fin 5) j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega

private lemma mk3_inc {s : Fin 5 → ℕ} {a b c : Fin 5}
    (hab : s a < s b) (hbc : s b < s c) :
    ∀ i j : Fin 3, i < j →
      s ((![a, b, c] : Fin 3 → Fin 5) i) < s ((![a, b, c] : Fin 3 → Fin 5) j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega

private lemma mk3_dec {s : Fin 5 → ℕ} {a b c : Fin 5}
    (hab : s b < s a) (hbc : s c < s b) :
    ∀ i j : Fin 3, i < j →
      s ((![a, b, c] : Fin 3 → Fin 5) j) < s ((![a, b, c] : Fin 3 → Fin 5) i) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega

private lemma no_unique_inc (s : Fin 5 → ℕ) (hs : Function.Injective s)
    (f : Fin 3 → Fin 5)
    (hf_inc : ∀ a b, a < b → f a < f b)
    (hs_inc : ∀ a b, a < b → s (f a) < s (f b))
    (huniq : ∀ g : Fin 3 → Fin 5,
      ((∀ a b, a < b → g a < g b) ∧
        ((∀ a b, a < b → s (g a) < s (g b)) ∨ (∀ a b, a < b → s (g b) < s (g a)))) → g = f)
    (hf0 : f 0 = 0) (hf1_ne : ∀ i, f i ≠ 1) : False := by
  have h12 : f 1 < f 2 := hf_inc 1 2 (by decide)
  have hf1_ge2 : (2 : ℕ) ≤ (f 1).val := by
    have h01 : f 0 < f 1 := hf_inc 0 1 (by decide)
    have hne : f 1 ≠ 1 := hf1_ne 1
    omega
  have hx_exists : ∃ x : Fin 5, x ≠ 0 ∧ x ≠ 1 ∧ x ≠ f 1 ∧ x ≠ f 2 ∧ (x < f 1 ∨ f 1 < x) := by
    rcases (show (f 1).val = 2 ∨ (f 1).val = 3 by omega) with h1 | h1
    · rcases (show (f 2).val = 3 ∨ (f 2).val = 4 by omega) with h2 | h2
      · refine ⟨4, by decide, by decide,
          Fin.ne_of_val_ne (by change 4 ≠ (f 1).val; omega),
          Fin.ne_of_val_ne (by change 4 ≠ (f 2).val; omega),
          Or.inr (by change (f 1).val < 4; omega)⟩
      · refine ⟨3, by decide, by decide,
          Fin.ne_of_val_ne (by change 3 ≠ (f 1).val; omega),
          Fin.ne_of_val_ne (by change 3 ≠ (f 2).val; omega),
          Or.inr (by change (f 1).val < 3; omega)⟩
    · have h2 : (f 2).val = 4 := by omega
      refine ⟨2, by decide, by decide,
        Fin.ne_of_val_ne (by change 2 ≠ (f 1).val; omega),
        Fin.ne_of_val_ne (by change 2 ≠ (f 2).val; omega),
        Or.inl (by change 2 < (f 1).val; omega)⟩
  obtain ⟨x, hx0, hx1, hxf1, hxf2, hx_ord⟩ := hx_exists
  have hs01 : s (f 0) < s (f 1) := hs_inc 0 1 (by decide)
  have hs12 : s (f 1) < s (f 2) := hs_inc 1 2 (by decide)
  have hs1 : s (f 1) < s 1 := by
    by_contra hle
    have hne : s 1 ≠ s (f 1) := fun h => (hf1_ne 1).symm (hs h)
    have hlt : s 1 < s (f 1) := lt_of_le_of_ne (Nat.le_of_not_lt hle) hne
    have h1f1 : (1 : Fin 5) < f 1 := by
      change (1 : ℕ) < (f 1).val
      omega
    have hgf := huniq ![1, f 1, f 2] ⟨mk3_strictMono h1f1 h12, Or.inl (mk3_inc hlt hs12)⟩
    have h0eq := congrFun hgf 0
    simp [hf0] at h0eq
  have hsx : s (f 1) < s x := by
    by_contra hle
    have hne : s x ≠ s (f 1) := fun h => hxf1 (hs h)
    have hlt : s x < s (f 1) := lt_of_le_of_ne (Nat.le_of_not_lt hle) hne
    rcases hx_ord with hxf1_lt | hf1_lt_x
    · have hgf := huniq ![x, f 1, f 2] ⟨mk3_strictMono hxf1_lt h12, Or.inl (mk3_inc hlt hs12)⟩
      have h0eq := congrFun hgf 0
      simp [hf0] at h0eq
      exact hx0 h0eq
    · have h1f1 : (1 : Fin 5) < f 1 := by
        change (1 : ℕ) < (f 1).val
        omega
      have hgf := huniq ![1, f 1, x] ⟨mk3_strictMono h1f1 hf1_lt_x, Or.inr (mk3_dec hs1 hlt)⟩
      have h0eq := congrFun hgf 0
      simp [hf0] at h0eq
  have hqr_exists : ∃ q r : Fin 5, (1 : Fin 5) < q ∧ q < r ∧
      ((q = f 2 ∧ r = x) ∨ (q = x ∧ r = f 2)) := by
    rcases lt_trichotomy (f 2) x with h | h | h
    · refine ⟨f 2, x, ?_, h, Or.inl ⟨rfl, rfl⟩⟩
      change (1 : ℕ) < (f 2).val
      omega
    · exact absurd h.symm hxf2
    · refine ⟨x, f 2, ?_, h, Or.inr ⟨rfl, rfl⟩⟩
      change (1 : ℕ) < x.val
      have : x.val ≠ 0 := fun hv => hx0 (Fin.ext hv)
      have : x.val ≠ 1 := fun hv => hx1 (Fin.ext hv)
      omega
  obtain ⟨q, r, h1q, hqr, hqr_eq⟩ := hqr_exists
  have hs0 : s 0 < s (f 1) := by simpa [hf0] using hs01
  have hsq_lt : s (f 1) < s q := by
    rcases hqr_eq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have hsr_lt : s (f 1) < s r := by
    rcases hqr_eq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  have hs0q : s 0 < s q := hs0.trans hsq_lt
  have hs0r : s 0 < s r := hs0.trans hsr_lt
  have hs01' : s 0 < s 1 := hs0.trans hs1
  have hq_ne1 : q ≠ 1 := h1q.ne'
  have hr_ne1 : r ≠ 1 := (h1q.trans hqr).ne'
  have hsq1 : s q < s 1 := by
    by_contra hle
    have hne : s 1 ≠ s q := fun h => hq_ne1.symm (hs h)
    have hlt : s 1 < s q := lt_of_le_of_ne (Nat.le_of_not_lt hle) hne
    have hgf := huniq ![0, 1, q] ⟨mk3_strictMono (by decide) h1q, Or.inl (mk3_inc hs01' hlt)⟩
    have h1eq := congrFun hgf 1
    simp at h1eq
    exact hf1_ne 1 h1eq.symm
  have hsr1 : s r < s 1 := by
    by_contra hle
    have hne : s 1 ≠ s r := fun h => hr_ne1.symm (hs h)
    have hlt : s 1 < s r := lt_of_le_of_ne (Nat.le_of_not_lt hle) hne
    have hgf := huniq ![0, 1, r] ⟨mk3_strictMono (by decide) (h1q.trans hqr), Or.inl (mk3_inc hs01' hlt)⟩
    have h1eq := congrFun hgf 1
    simp at h1eq
    exact hf1_ne 1 h1eq.symm
  have hsqr : s q < s r := by
    by_contra hle
    have hne : s r ≠ s q := fun h => hqr.ne' (hs h)
    have hlt : s r < s q := lt_of_le_of_ne (Nat.le_of_not_lt hle) hne
    have hgf := huniq ![1, q, r] ⟨mk3_strictMono h1q hqr, Or.inr (mk3_dec hsq1 hlt)⟩
    have h0eq := congrFun hgf 0
    simp [hf0] at h0eq
  have h0q : (0 : Fin 5) < q := (by decide : (0 : Fin 5) < 1).trans h1q
  have hgf := huniq ![0, q, r] ⟨mk3_strictMono h0q hqr, Or.inl (mk3_inc hs0q hsqr)⟩
  rcases hqr_eq with ⟨_, rfl⟩ | ⟨rfl, _⟩
  · have h2eq := congrFun hgf 2
    simp at h2eq
    exact hxf2 h2eq
  · have h1eq := congrFun hgf 1
    simp at h1eq
    exact hxf1 h1eq

end OMA.P_mo_91959

theorem OMA.solution : type_of% @OMA.S_mo_91959.main := by
  intro s f hf huniq ⟨i0, hi0⟩
  have hf0 : f 0 = 0 := by
    by_contra hne
    have h0lt : (0 : Fin 3) < i0 := Fin.pos_iff_ne_zero.mpr (fun h => hne (h ▸ hi0))
    have hflt : f 0 < f i0 := hf.1 0 i0 h0lt
    rw [hi0] at hflt
    exact Fin.not_lt_zero _ hflt
  by_contra hno1
  push Not at hno1
  rcases hf.2 with hinc | hdec
  · refine OMA.P_mo_91959.no_unique_inc (fun x => (s x).val) ?_ f hf.1 ?_ ?_ hf0 hno1
    · intro x y hxy
      exact s.injective (Fin.ext hxy)
    · intro a b hab
      exact hinc a b hab
    · intro g hg
      apply huniq g
      refine ⟨hg.1, ?_⟩
      rcases hg.2 with hi | hd
      · exact Or.inl fun a b hab => hi a b hab
      · exact Or.inr fun a b hab => hd a b hab
  · refine OMA.P_mo_91959.no_unique_inc (fun x => 4 - (s x).val) ?_ f hf.1 ?_ ?_ hf0 hno1
    · intro x y hxy
      change 4 - (s x).val = 4 - (s y).val at hxy
      have hx : (s x).val < 5 := (s x).isLt
      have hy : (s y).val < 5 := (s y).isLt
      exact s.injective (Fin.ext (by omega))
    · intro a b hab
      have hlt : (s (f b)).val < (s (f a)).val := hdec a b hab
      have ha : (s (f a)).val < 5 := (s (f a)).isLt
      have hb : (s (f b)).val < 5 := (s (f b)).isLt
      omega
    · intro g hg
      apply huniq g
      refine ⟨hg.1, ?_⟩
      rcases hg.2 with hi | hd
      · right
        intro a b hab
        have hlt := hi a b hab
        have ha : (s (g a)).val < 5 := (s (g a)).isLt
        have hb : (s (g b)).val < 5 := (s (g b)).isLt
        change (s (g b)).val < (s (g a)).val
        omega
      · left
        intro a b hab
        have hlt := hd a b hab
        have ha : (s (g a)).val < 5 := (s (g a)).isLt
        have hb : (s (g b)).val < 5 := (s (g b)).isLt
        change (s (g a)).val < (s (g b)).val
        omega
