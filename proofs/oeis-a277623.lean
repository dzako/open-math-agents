import OMAStatements.S_oeis_a277623
import Mathlib

namespace OMA.Aux277623

open OMA.S_oeis_a277623

lemma cd_zero (d : ℕ) : consumeDigits d 0 = some d := by
  simp [consumeDigits]

lemma cd_step (d N : ℕ) (hN : 0 < N) :
    consumeDigits d N = (consumeDigits d (N / 10)).bind (consume · (N % 10)) := by
  unfold consumeDigits
  rw [Nat.digits_def' (by norm_num) hN, List.reverse_cons, List.foldl_append]
  rfl

lemma consume_le (m e d' : ℕ) (hm : m ≤ 9) (he : e ≤ 9) (h : consume m e = some d') : d' ≤ 9 := by
  unfold consume at h
  split_ifs at h <;> simp at h <;> omega

lemma cd_le : ∀ N d d', d ≤ 9 → consumeDigits d N = some d' → d' ≤ 9 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro d d' hd h
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [cd_zero] at h
      simp at h
      omega
    · rw [cd_step d N hN] at h
      rcases hm : consumeDigits d (N / 10) with _ | m
      · rw [hm] at h
        simp at h
      · rw [hm] at h
        have h' : consume m (N % 10) = some d' := h
        exact consume_le m (N % 10) d'
          (ih (N / 10) (Nat.div_lt_self hN (by norm_num)) d m hd hm) (by omega) h'

lemma cd_even (N d d' : ℕ) (hN : 0 < N) (he : Even N) (hd : d ≤ 9)
    (h : consumeDigits d N = some d') : d' ≤ 8 := by
  rw [cd_step d N hN] at h
  rcases hm : consumeDigits d (N / 10) with _ | m
  · rw [hm] at h
    simp at h
  · rw [hm] at h
    have h' : consume m (N % 10) = some d' := h
    have hm9 := cd_le (N / 10) d m hd hm
    have he' : ¬ Odd (N % 10) := by
      rw [Nat.not_odd_iff_even]
      rcases he with ⟨r, hr⟩
      exact ⟨(N % 10) / 2, by omega⟩
    unfold consume at h'
    by_cases hm0 : m = 0
    · rw [if_pos hm0, if_neg he'] at h'
      simp at h'
    · rw [if_neg hm0] at h'
      split_ifs at h'
      simp at h'
      omega

lemma k_digits (d : ℕ) (hd : d ≤ 9) (h : (consumeDigits d 2222222221).isSome = true) : d = 9 := by
  interval_cases d <;> first | rfl | (exfalso; revert h; norm_num [consumeDigits, consume]; try decide)

def fam : ℕ → ℕ
  | 0 => 222222222
  | j + 1 => fam j * 100 + 10

lemma fam_gt : ∀ j, j < fam j
  | 0 => by norm_num [fam]
  | j + 1 => by have := fam_gt j; simp only [fam]; omega

lemma fam_even : ∀ j, Even (fam j)
  | 0 => by decide
  | j + 1 => ⟨fam j * 50 + 5, by simp only [fam]; omega⟩

lemma fam_cd : ∀ j, consumeDigits 9 (fam j) = some 0
  | 0 => by norm_num [fam, consumeDigits, consume]; try decide
  | j + 1 => by
    have h0 := fam_gt j
    have e1 : (fam j * 100 + 10) % 10 = 0 := by omega
    have e2 : (fam j * 100 + 10) / 10 = fam j * 10 + 1 := by omega
    have e3 : (fam j * 10 + 1) % 10 = 1 := by omega
    have e4 : (fam j * 10 + 1) / 10 = fam j := by omega
    show consumeDigits 9 (fam j * 100 + 10) = some 0
    rw [cd_step 9 _ (by omega), e1, e2, cd_step 9 _ (by omega), e3, e4, fam_cd j]
    decide

def Inv (c : Prefix) : Prop :=
  2222222221 ∉ c.used ∧ c.evenDigitsDue ≤ 9 ∧ (c.evenDigitsDue = 9 → c.evenTermsDue ≠ 0)

noncomputable def nxt (c : Prefix) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ c.used ∧
      (consume c.evenTermsDue k).isSome = true ∧
      (consumeDigits c.evenDigitsDue k).isSome = true}

noncomputable def stp (c : Prefix) : Prefix :=
  { used := insert (nxt c) c.used
    evenTermsDue := (consume c.evenTermsDue (nxt c)).getD 0
    evenDigitsDue := (consumeDigits c.evenDigitsDue (nxt c)).getD 0 }

lemma gs_succ (n : ℕ) : greedyState (n + 1) = stp (greedyState n) := rfl

lemma inv_step (c : Prefix) (h : Inv c) : Inv (stp c) := by
  obtain ⟨hk, hd, hdt⟩ := h
  have hnxt : nxt c = sInf {k : ℕ | 0 < k ∧ k ∉ c.used ∧
      (consume c.evenTermsDue k).isSome = true ∧
      (consumeDigits c.evenDigitsDue k).isSome = true} := rfl
  rcases Set.eq_empty_or_nonempty {k : ℕ | 0 < k ∧ k ∉ c.used ∧
      (consume c.evenTermsDue k).isSome = true ∧
      (consumeDigits c.evenDigitsDue k).isSome = true} with hE | hNE
  · have h0 : nxt c = 0 := by rw [hnxt, hE, Nat.sInf_empty]
    have hd9 : c.evenDigitsDue ≠ 9 := by
      intro h9
      have ht := hdt h9
      have hj : fam (c.used.sup id + 1) ∉ c.used := by
        intro hmem
        have h1 : fam (c.used.sup id + 1) ≤ c.used.sup id := Finset.le_sup (f := id) hmem
        have h2 := fam_gt (c.used.sup id + 1)
        omega
      have hmemS : fam (c.used.sup id + 1) ∈ {k : ℕ | 0 < k ∧ k ∉ c.used ∧
          (consume c.evenTermsDue k).isSome = true ∧
          (consumeDigits c.evenDigitsDue k).isSome = true} := by
        refine ⟨by have := fam_gt (c.used.sup id + 1); omega, hj, ?_, ?_⟩
        · unfold consume
          rw [if_neg ht, if_pos (fam_even _)]
          rfl
        · rw [h9, fam_cd]
          rfl
      rw [hE] at hmemS
      exact hmemS
    refine ⟨?_, ?_, ?_⟩
    · show 2222222221 ∉ insert (nxt c) c.used
      rw [h0, Finset.mem_insert]
      exact not_or.2 ⟨by norm_num, hk⟩
    · show (consumeDigits c.evenDigitsDue (nxt c)).getD 0 ≤ 9
      rw [h0, cd_zero]
      exact hd
    · show (consumeDigits c.evenDigitsDue (nxt c)).getD 0 = 9 → _
      rw [h0, cd_zero]
      intro h9
      exact absurd h9 hd9
  · have hmem := Nat.sInf_mem hNE
    rw [← hnxt] at hmem
    obtain ⟨hpos, hnu, hct, hcd⟩ := hmem
    obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.1 hct
    obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.1 hcd
    have hd'9 := cd_le _ _ _ hd hd'
    refine ⟨?_, ?_, ?_⟩
    · show 2222222221 ∉ insert (nxt c) c.used
      rw [Finset.mem_insert]
      refine not_or.2 ⟨?_, hk⟩
      intro hkn
      rw [← hkn] at hct hcd
      have h9 := k_digits _ hd hcd
      have ht0 : c.evenTermsDue = 0 := by
        by_contra hne
        unfold consume at hct
        rw [if_neg hne, if_neg (by decide : ¬ Even 2222222221)] at hct
        simp at hct
      exact hdt h9 ht0
    · show (consumeDigits c.evenDigitsDue (nxt c)).getD 0 ≤ 9
      rw [hd']
      exact hd'9
    · show (consumeDigits c.evenDigitsDue (nxt c)).getD 0 = 9 →
        (consume c.evenTermsDue (nxt c)).getD 0 ≠ 0
      rw [hd', ht']
      intro h9
      have h9' : d' = 9 := h9
      show t' ≠ 0
      by_cases ht0 : c.evenTermsDue = 0
      · unfold consume at ht'
        rw [if_pos ht0] at ht'
        split_ifs at ht'
        simp at ht'
        omega
      · have hev : Even (nxt c) := by
          unfold consume at ht'
          rw [if_neg ht0] at ht'
          by_contra hne
          rw [if_neg hne] at ht'
          simp at ht'
        have h8 := cd_even _ _ _ hpos hev hd hd'
        omega

lemma inv_all : ∀ n, Inv (greedyState n)
  | 0 => by
    refine ⟨?_, ?_, ?_⟩
    · show 2222222221 ∉ ({1} : Finset ℕ)
      simp
    · show 1 ≤ 9
      norm_num
    · show 1 = 9 → 1 ≠ 0
      intro _
      norm_num
  | n + 1 => by
    rw [gs_succ]
    exact inv_step _ (inv_all n)

end OMA.Aux277623

open OMA.Aux277623 OMA.S_oeis_a277623 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a277623.main) := by
  intro h
  obtain ⟨n, hn⟩ := h 2222222221 (by decide)
    ⟨9, le_refl 9, by norm_num [consumeDigits, consume]; try decide⟩
  exact (inv_all n).1 hn
