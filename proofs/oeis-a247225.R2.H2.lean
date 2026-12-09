import OMAReductions.R_oeis_a247225_R2

/-! Finite verification of the first eight even-lane transitions (`r < 8`) for OEIS A247225. -/

namespace OMA.P_oeis_a247225_R2_H2

open OMA.S_oeis_a247225

private def isCand (l : List ℕ) (k : ℕ) : Bool :=
  (0 < k) && !(l.elem k) && (1 < Nat.gcd k (l.getD 2 0)) &&
    (Nat.gcd k (l.getD 0 0 * l.getD 1 0) == 1)

private def noCandRange (l : List ℕ) (m : ℕ) : ℕ → ℕ → Bool
  | 0, k => if k < m then !(isCand l k) else true
  | d + 1, k => noCandRange l m d k && noCandRange l m d (k + 2 ^ d)

private lemma noCandRange_sound (l : List ℕ) (m : ℕ) :
    ∀ d x : ℕ, noCandRange l m d x = true →
      ∀ k, x ≤ k → k < x + 2 ^ d → k < m → isCand l k = false
  | 0, x, h, k, hxk, hkx, hkm => by
    have : k = x := by omega
    subst this
    unfold noCandRange at h
    simpa [hkm] using h
  | d + 1, x, h, k, hxk, hkx, hkm => by
    unfold noCandRange at h
    simp only [Bool.and_eq_true] at h
    by_cases hlt : k < x + 2 ^ d
    · exact noCandRange_sound l m d x h.1 k hxk hlt hkm
    · exact noCandRange_sound l m d (x + 2 ^ d) h.2 k (by omega) (by rw [pow_succ] at hkx; omega) hkm

private lemma next_eq {l : List ℕ} {m : ℕ}
    (hm_lt : m ≤ 256)
    (hm : isCand l m = true)
    (hmin : noCandRange l m 8 0 = true) :
    next l = m := by
  unfold next
  apply IsLeast.csInf_eq
  have hm' : 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getD 2 0) ∧
      Nat.gcd m (l.getD 0 0 * l.getD 1 0) = 1 := by
    unfold isCand at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at hm
    refine ⟨hm.1.1.1, fun hmem => ?_, hm.1.2, hm.2⟩
    have := List.elem_eq_true_of_mem hmem
    rw [hm.1.1.2] at this; cases this
  refine ⟨hm', fun k hk => ?_⟩
  by_contra hlt
  have hlt' : k < m := Nat.lt_of_not_ge hlt
  have hfalse := noCandRange_sound l m 8 0 hmin k (Nat.zero_le _) (by omega) hlt'
  have htrue : isCand l k = true := by
    unfold isCand
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq]
    refine ⟨⟨⟨hk.1, ?_⟩, hk.2.2.1⟩, hk.2.2.2⟩
    cases h : l.elem k with
    | false => rfl
    | true => exact absurd (List.mem_of_elem_eq_true h) hk.2.1
  rw [hfalse] at htrue; cases htrue

private lemma t0 : terms 0 = [5, 3, 2, 1] := rfl
private lemma t1 : terms 1 = [4, 5, 3, 2, 1] := by rw [terms, t0, next_eq (m := 4) (by decide) rfl rfl]
private lemma t2 : terms 2 = [9, 4, 5, 3, 2, 1] := by rw [terms, t1, next_eq (m := 9) (by decide) rfl rfl]
private lemma t3 : terms 3 = [25, 9, 4, 5, 3, 2, 1] := by rw [terms, t2, next_eq (m := 25) (by decide) rfl rfl]
private lemma t4 : terms 4 = [8, 25, 9, 4, 5, 3, 2, 1] := by rw [terms, t3, next_eq (m := 8) (by decide) rfl rfl]
private lemma t5 : terms 5 = [21, 8, 25, 9, 4, 5, 3, 2, 1] := by rw [terms, t4, next_eq (m := 21) (by decide) rfl rfl]
private lemma t6 : terms 6 = [55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by rw [terms, t5, next_eq (m := 55) (by decide) rfl rfl]
private lemma t7 : terms 7 = [16, 55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by rw [terms, t6, next_eq (m := 16) (by decide) rfl rfl]
private lemma t8 : terms 8 = [7, 16, 55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by rw [terms, t7, next_eq (m := 7) (by decide) rfl rfl]
private lemma t9 : terms 9 = [11, 7, 16, 55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by rw [terms, t8, next_eq (m := 11) (by decide) rfl rfl]
private lemma t10 : terms 10 = [6, 11, 7, 16, 55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by rw [terms, t9, next_eq (m := 6) (by decide) rfl rfl]
private lemma t11 : terms 11 = [35, 6, 11, 7, 16, 55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by rw [terms, t10, next_eq (m := 35) (by decide) rfl rfl]
private lemma t12 : terms 12 = [121, 35, 6, 11, 7, 16, 55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by rw [terms, t11, next_eq (m := 121) (by decide) rfl rfl]
private lemma t13 : terms 13 = [12, 121, 35, 6, 11, 7, 16, 55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by rw [terms, t12, next_eq (m := 12) (by decide) rfl rfl]
private lemma t14 : terms 14 = [49, 12, 121, 35, 6, 11, 7, 16, 55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by rw [terms, t13, next_eq (m := 49) (by decide) rfl rfl]
private lemma t15 : terms 15 = [143, 49, 12, 121, 35, 6, 11, 7, 16, 55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by rw [terms, t14, next_eq (m := 143) (by decide) rfl rfl]
private lemma t16 : terms 16 = [10, 143, 49, 12, 121, 35, 6, 11, 7, 16, 55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by rw [terms, t15, next_eq (m := 10) (by decide) rfl rfl]
private lemma t17 : terms 17 = [63, 10, 143, 49, 12, 121, 35, 6, 11, 7, 16, 55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by rw [terms, t16, next_eq (m := 63) (by decide) rfl rfl]
private lemma t18 : terms 18 = [13, 63, 10, 143, 49, 12, 121, 35, 6, 11, 7, 16, 55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by rw [terms, t17, next_eq (m := 13) (by decide) rfl rfl]
private lemma t19 : terms 19 = [20, 13, 63, 10, 143, 49, 12, 121, 35, 6, 11, 7, 16, 55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by rw [terms, t18, next_eq (m := 20) (by decide) rfl rfl]
private lemma t20 : terms 20 = [27, 20, 13, 63, 10, 143, 49, 12, 121, 35, 6, 11, 7, 16, 55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by rw [terms, t19, next_eq (m := 27) (by decide) rfl rfl]
private lemma t21 : terms 21 = [91, 27, 20, 13, 63, 10, 143, 49, 12, 121, 35, 6, 11, 7, 16, 55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by rw [terms, t20, next_eq (m := 91) (by decide) rfl rfl]

private lemma check_case {l : List ℕ} {e : ℕ}
    (he0 : 0 < e) (heven : Even e) (henot : e ∉ l)
    (hecop : Nat.Coprime e (l.getD 0 0 * l.getD 1 0))
    (hno : ∀ o ∈ List.range (e + 1), ¬ (o % 2 = 1 ∧ o ∉ l ∧ 1 < Nat.gcd o (l.getD 2 0) ∧
      Nat.gcd o (l.getD 0 0 * l.getD 1 0) = 1)) :
    ∀ o : ℕ, Odd o → o ∉ l → 1 < Nat.gcd o (l.getD 2 0) →
      Nat.Coprime o (l.getD 0 0 * l.getD 1 0) →
      ∃ e' : ℕ, 0 < e' ∧ Even e' ∧ e' < o ∧ e' ∉ l ∧
        Nat.Coprime e' (l.getD 0 0 * l.getD 1 0) := by
  intro o ho hnot hgcd hcop
  refine ⟨e, he0, heven, ?_, henot, hecop⟩
  by_contra hle
  have hlt : o < e + 1 := by omega
  exact hno o (List.mem_range.mpr hlt) ⟨Nat.odd_iff.mp ho, hnot, hgcd, hcop⟩

end OMA.P_oeis_a247225_R2_H2

theorem OMA.solution : OMA.R_oeis_a247225_R2.H2 := by
  intro r hr
  interval_cases r
  · dsimp only; rw [OMA.P_oeis_a247225_R2_H2.t0]; intro _
    exact OMA.P_oeis_a247225_R2_H2.check_case (e := 4) (by decide) ⟨2, rfl⟩ (by decide) (by decide) (by decide)
  · dsimp only; rw [OMA.P_oeis_a247225_R2_H2.t3]; intro _
    exact OMA.P_oeis_a247225_R2_H2.check_case (e := 8) (by decide) ⟨4, rfl⟩ (by decide) (by decide) (by decide)
  · dsimp only; rw [OMA.P_oeis_a247225_R2_H2.t6]; intro _
    exact OMA.P_oeis_a247225_R2_H2.check_case (e := 16) (by decide) ⟨8, rfl⟩ (by decide) (by decide) (by decide)
  · dsimp only; rw [OMA.P_oeis_a247225_R2_H2.t9]; intro _
    exact OMA.P_oeis_a247225_R2_H2.check_case (e := 6) (by decide) ⟨3, rfl⟩ (by decide) (by decide) (by decide)
  · dsimp only; rw [OMA.P_oeis_a247225_R2_H2.t12]; intro _
    exact OMA.P_oeis_a247225_R2_H2.check_case (e := 12) (by decide) ⟨6, rfl⟩ (by decide) (by decide) (by decide)
  · dsimp only; rw [OMA.P_oeis_a247225_R2_H2.t15]; intro _
    exact OMA.P_oeis_a247225_R2_H2.check_case (e := 10) (by decide) ⟨5, rfl⟩ (by decide) (by decide) (by decide)
  · dsimp only; rw [OMA.P_oeis_a247225_R2_H2.t18]; intro _
    exact OMA.P_oeis_a247225_R2_H2.check_case (e := 20) (by decide) ⟨10, rfl⟩ (by decide) (by decide) (by decide)
  · dsimp only; rw [OMA.P_oeis_a247225_R2_H2.t21]; intro _
    exact OMA.P_oeis_a247225_R2_H2.check_case (e := 22) (by decide) ⟨11, rfl⟩ (by decide) (by decide) (by decide)
