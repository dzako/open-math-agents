import OMAStatements.S_arxiv_2611_19679
import Mathlib

namespace OMA.P_arxiv_2611_19679
open OMA.S_arxiv_2611_19679

lemma sInf_insert_eq_of_least {A : Set ℝ} {T c : ℝ} (hc : c ∈ A) (hcT : c < T)
    (hlb : ∀ a ∈ A, c ≤ a) : sInf (insert T A) = c := by
  apply IsLeast.csInf_eq
  refine ⟨Set.mem_insert_of_mem _ hc, ?_⟩
  rintro a (rfl | ha)
  · exact hcT.le
  · exact hlb a ha

lemma ttc_eq_of_firstContact (Z : Prediction) (T s : ℝ) (x : State) (c : ℝ)
    (h : firstContact Z T s x c) : ttc Z T s x = c - s := by
  obtain ⟨⟨hcmem, hclb⟩, hcT, hc2⟩ := h
  have h : sInf (insert T {r | r ∈ Set.Icc s T ∧ (Z s x r).1 = 0 ∧ (Z s x r).2 < 0}) = c := by
    refine sInf_insert_eq_of_least ?_ hcT ?_
    · exact ⟨hcmem.1, hcmem.2, hc2⟩
    rintro a ⟨ha1, ha2, _⟩
    exact hclb ⟨ha1, ha2⟩
  unfold ttc
  rw [h]

theorem solution_main : type_of% @OMA.S_arxiv_2611_19679.main := by
  intro Z T hinit hcoc hcont s x hdom k hk0 hk
  obtain ⟨hs0, hsT, hx1, c, hc⟩ := hdom
  have httc := ttc_eq_of_firstContact Z T s x c hc
  rw [httc] at hk
  obtain ⟨⟨hcmem, hclb⟩, hcT, hc2⟩ := hc
  have hsc' : s ≤ c := hcmem.1.1
  have hsc : s + k < c := by linarith
  have hsIcc : s ∈ Set.Icc (0:ℝ) (T + 1) := ⟨hs0, by linarith⟩
  have hs'Icc : s + k ∈ Set.Icc (0:ℝ) (T + 1) := ⟨by linarith, by linarith⟩
  have heq : ∀ r ∈ Set.Icc (0:ℝ) (T + 1), Z (s + k) (Z s x (s + k)) r = Z s x r :=
    fun r hr => hcoc s hsIcc x (s + k) hs'Icc r hr
  have hpos : 0 < (Z s x (s + k)).1 := by
    by_contra hne
    rw [not_lt] at hne
    have hcont' : ContinuousOn (fun r => (Z s x r).1) (Set.Icc s (s + k)) :=
      (hcont s hsIcc x).mono (Set.Icc_subset_Icc hs0 hs'Icc.2)
    have hmem : (0:ℝ) ∈ Set.Icc ((Z s x (s + k)).1) ((Z s x s).1) :=
      ⟨hne, by rw [hinit s hsIcc x]; exact hx1.le⟩
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' (by linarith) hcont' hmem
    have hrr : r ≤ s + k := hr.2
    have := hclb ⟨⟨hr.1, by linarith⟩, hr0⟩
    linarith
  have hfc : firstContact Z T (s + k) (Z s x (s + k)) c := by
    refine ⟨⟨⟨⟨hsc.le, hcT.le⟩, ?_⟩, ?_⟩, hcT, ?_⟩
    · rw [heq c ⟨by linarith, by linarith⟩]; exact hcmem.2
    · rintro r ⟨⟨hr1, hr2⟩, hr0⟩
      rw [heq r ⟨by linarith, by linarith⟩] at hr0
      exact hclb ⟨⟨by linarith, hr2⟩, hr0⟩
    · rw [heq c ⟨by linarith, by linarith⟩]; exact hc2
  refine ⟨⟨by linarith, by linarith, hpos, c, hfc⟩, ?_⟩
  rw [ttc_eq_of_firstContact Z T (s + k) _ c hfc, httc]
  ring

end OMA.P_arxiv_2611_19679

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19679.main :=
  OMA.P_arxiv_2611_19679.solution_main
