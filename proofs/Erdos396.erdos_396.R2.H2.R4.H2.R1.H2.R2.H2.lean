import OMAReductions.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R4.H2.R1.H2.R2.H2: hypothesis H2 of reduction Erdos396.erdos_396.R2.H2.R4.H2.R1.H2.R2
-- Proof: endpoints t whose block avoids s are exactly the t with a + w < M t <= b for a unique pair (a, b)
-- of consecutive marks; each such pair contributes b / M - (a + w) / M endpoints.

namespace OMA.Step_Erdos396_H2

open Finset

theorem gapKey (M T w : ℕ) (s : Finset ℕ) (hw : w < M) (hs : s ⊆ Icc 1 (M * T))
    (marks : Finset ℕ) (hmk : marks = insert 0 (insert (M * T) s)) :
    ((Icc 1 T).filter fun t => ∀ u ∈ Ico (M * t - w) (M * t), u ∉ s).card =
      ∑ ab ∈ (marks ×ˢ marks).filter (fun ab =>
        ab.1 < ab.2 ∧ ∀ c ∈ marks, ab.1 < c → ab.2 ≤ c), (ab.2 / M - (ab.1 + w) / M) := by
  classical
  have hM : 0 < M := by omega
  have hmem : ∀ c, c ∈ marks ↔ c = 0 ∨ c = M * T ∨ c ∈ s := by
    intro c; rw [hmk]; simp
  have hle : ∀ c ∈ marks, c ≤ M * T := by
    intro c hc
    rcases (hmem c).1 hc with h | h | h
    · omega
    · omega
    · exact (mem_Icc.1 (hs h)).2
  set gaps := (marks ×ˢ marks).filter (fun ab =>
        ab.1 < ab.2 ∧ ∀ c ∈ marks, ab.1 < c → ab.2 ≤ c) with hgaps
  have hgmem : ∀ ab : ℕ × ℕ, ab ∈ gaps ↔ (ab.1 ∈ marks ∧ ab.2 ∈ marks) ∧
      ab.1 < ab.2 ∧ ∀ c ∈ marks, ab.1 < c → ab.2 ≤ c := by
    intro ab; rw [hgaps, mem_filter, mem_product]
  have hIoc : ∀ (a b t : ℕ), t ∈ Ioc ((a + w) / M) (b / M) ↔ a + w < M * t ∧ M * t ≤ b := by
    intro a b t
    rw [mem_Ioc, Nat.div_lt_iff_lt_mul hM, Nat.le_div_iff_mul_le hM, mul_comm t M]
  have hset : ((Icc 1 T).filter fun t => ∀ u ∈ Ico (M * t - w) (M * t), u ∉ s) =
      gaps.biUnion (fun ab => Ioc ((ab.1 + w) / M) (ab.2 / M)) := by
    ext t
    rw [mem_filter, mem_Icc, mem_biUnion]
    constructor
    · rintro ⟨⟨ht1, htT⟩, hgood⟩
      have hMt : M ≤ M * t := Nat.le_mul_of_pos_right M ht1
      have hMtT : M * t ≤ M * T := Nat.mul_le_mul_left M htT
      have h0 : 0 ∈ marks.filter (· < M * t - w) := by
        rw [mem_filter, hmem]; exact ⟨Or.inl rfl, by omega⟩
      have hT : M * T ∈ marks.filter (M * t ≤ ·) := by
        rw [mem_filter, hmem]; exact ⟨Or.inr (Or.inl rfl), hMtT⟩
      set a := (marks.filter (· < M * t - w)).max' ⟨0, h0⟩ with ha_def
      set b := (marks.filter (M * t ≤ ·)).min' ⟨_, hT⟩ with hb_def
      have ha : a ∈ marks.filter (· < M * t - w) := max'_mem _ _
      have hb : b ∈ marks.filter (M * t ≤ ·) := min'_mem _ _
      rw [mem_filter] at ha hb
      refine ⟨(a, b), (hgmem _).2 ⟨⟨ha.1, hb.1⟩, by simp only; omega, ?_⟩, (hIoc a b t).2 ⟨by omega, hb.2⟩⟩
      intro c hc hac
      simp only at hac ⊢
      by_cases hcb : M * t ≤ c
      · exact min'_le _ _ (mem_filter.2 ⟨hc, hcb⟩)
      · exfalso
        by_cases hcl : c < M * t - w
        · have := le_max' (marks.filter (· < M * t - w)) c (mem_filter.2 ⟨hc, hcl⟩)
          rw [← ha_def] at this; omega
        · rcases (hmem c).1 hc with h | h | h
          · omega
          · omega
          · exact hgood c (mem_Ico.2 ⟨by omega, by omega⟩) h
    · rintro ⟨⟨a, b⟩, hab, ht⟩
      rw [hgmem] at hab
      rw [hIoc] at ht
      obtain ⟨⟨ham, hbm⟩, hlt, hcons⟩ := hab
      simp only at hlt hcons ht
      have hbT := hle b hbm
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rcases Nat.eq_zero_or_pos t with h | h
        · subst h; omega
        · exact h
      · by_contra h
        have : M * (T + 1) ≤ M * t := Nat.mul_le_mul_left M (by omega)
        rw [mul_add] at this; omega
      · intro u hu hus
        rw [mem_Ico] at hu
        have := hcons u ((hmem u).2 (Or.inr (Or.inr hus))) (by omega)
        omega
  rw [hset, card_biUnion]
  · refine sum_congr rfl fun ab _ => ?_
    rw [Nat.card_Ioc]
  · intro x hx y hy hxy
    show Disjoint (Ioc ((x.1 + w) / M) (x.2 / M)) (Ioc ((y.1 + w) / M) (y.2 / M))
    rw [Finset.disjoint_left]
    intro t htx hty
    rw [mem_coe] at hx hy
    rw [hIoc] at htx hty
    obtain ⟨⟨hxa, hxb⟩, hxlt, hxc⟩ := (hgmem x).1 hx
    obtain ⟨⟨hya, hyb⟩, hylt, hyc⟩ := (hgmem y).1 hy
    rcases lt_trichotomy x.1 y.1 with h | h | h
    · have := hxc y.1 hya h; omega
    · apply hxy
      have h1 := hxc y.2 hyb (by omega)
      have h2 := hyc x.2 hxb (by omega)
      exact Prod.ext h (by omega)
    · have := hyc x.1 hxa h; omega

end OMA.Step_Erdos396_H2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R2.H2 := by
  intro M T w s hw hs
  exact OMA.Step_Erdos396_H2.gapKey M T w s hw hs _ rfl
