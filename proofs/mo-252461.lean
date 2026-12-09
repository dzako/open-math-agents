import OMAStatements.S_mo_252461
import Mathlib

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_252461.main := by
  intro S T
  have sp : ∀ p : ℝ × ℝ, OMA.S_mo_252461.squarePower p =
      if p.2 ≤ p.1 then (if 2 * p.2 ≤ p.1 then (p.1, 4 * p.2 - p.1) else (3 * p.1 - 4 * p.2, p.1))
      else (if p.2 ≤ 2 * p.1 then (-p.2, 4 * p.1 - 3 * p.2) else (p.2 - 4 * p.1, -p.2)) :=
    fun p => rfl
  have hin1 : Continuous (fun p : ℝ × ℝ =>
      if 2 * p.2 ≤ p.1 then (p.1, 4 * p.2 - p.1) else (3 * p.1 - 4 * p.2, p.1)) := by
    apply Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    intro p hp
    ext <;> simp only <;> linarith
  have hin2 : Continuous (fun p : ℝ × ℝ =>
      if p.2 ≤ 2 * p.1 then (-p.2, 4 * p.1 - 3 * p.2) else (p.2 - 4 * p.1, -p.2)) := by
    apply Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    intro p hp
    ext <;> simp only <;> linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : ContinuousOn OMA.S_mo_252461.squarePower {p : ℝ × ℝ | p.2 ≤ p.1} := by
      refine hin1.continuousOn.congr ?_
      intro p hp
      rw [sp, if_pos (show p.2 ≤ p.1 from hp)]
    have h2 : ContinuousOn OMA.S_mo_252461.squarePower {p : ℝ × ℝ | p.1 ≤ p.2 ∧ 0 ≤ p.1} := by
      refine hin2.continuousOn.congr ?_
      intro p hp
      obtain ⟨hp1, hp2⟩ := hp
      rw [sp]
      by_cases h : p.2 ≤ p.1
      · have e : p.2 = p.1 := le_antisymm h hp1
        rw [if_pos h]
        simp only [if_pos (show p.2 ≤ 2 * p.1 by linarith)]
        by_cases h' : 2 * p.2 ≤ p.1
        · rw [if_pos h']
          have : p.1 = 0 := by linarith
          ext <;> simp only <;> linarith
        · rw [if_neg h']
          ext <;> simp only <;> linarith
      · rw [if_neg h]
    have hc1 : IsClosed {p : ℝ × ℝ | p.2 ≤ p.1} := isClosed_le continuous_snd continuous_fst
    have hc2 : IsClosed {p : ℝ × ℝ | p.1 ≤ p.2 ∧ 0 ≤ p.1} :=
      (isClosed_le continuous_fst continuous_snd).inter (isClosed_le continuous_const continuous_fst)
    refine (h1.union_of_isClosed h2 hc1 hc2).mono ?_
    rintro p ⟨⟨hx0, _⟩, _⟩
    by_cases h : p.2 ≤ p.1
    · exact Or.inl h
    · exact Or.inr ⟨le_of_lt (not_le.1 h), hx0⟩
  · ext ⟨u, v⟩
    constructor
    · rintro ⟨⟨x, y⟩, ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hxy⟩
      rw [sp] at hxy
      simp only at hxy
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      · split_ifs at hxy with h1 h2 h3 <;>
        · simp only [Prod.mk.injEq] at hxy
          obtain ⟨rfl, rfl⟩ := hxy
          linarith
    · rintro ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩
      by_cases hA : v ≤ u ∧ -u ≤ v
      · refine ⟨(u, (v + u) / 4), ⟨⟨by linarith, hu1⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
        rw [sp, if_pos (by simp only; linarith), if_pos (by simp only; linarith)]
        ext <;> simp only <;> ring
      by_cases hB : u < v ∧ -u ≤ v
      · refine ⟨(v, (3 * v - u) / 4), ⟨⟨by linarith, hv1⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
        rw [sp, if_pos (by simp only; linarith), if_neg (by simp only; linarith)]
        ext <;> simp only <;> ring
      by_cases hC : v < -u ∧ u ≤ v
      · refine ⟨((v - 3 * u) / 4, -u), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
        rw [sp, if_neg (by simp only; linarith), if_pos (by simp only; linarith)]
        ext <;> simp only <;> ring
      · have hD : v < u ∧ v < -u := by
          constructor
          · by_contra hc; push Not at hc
            by_cases hh : -u ≤ v
            · exact hB ⟨lt_of_le_of_ne hc (fun e => hA ⟨e ▸ le_rfl, e ▸ hh⟩), hh⟩
            · push Not at hh; exact hC ⟨hh, by linarith⟩
          · by_contra hc; push Not at hc
            by_cases hh : v ≤ u
            · exact hA ⟨hh, hc⟩
            · push Not at hh; exact hB ⟨hh, hc⟩
        refine ⟨((-v - u) / 4, -v), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
        rw [sp, if_neg (by simp only; linarith), if_neg (by simp only; linarith)]
        ext <;> simp only <;> ring
  · rw [sp]; norm_num
  · intro t ht
    rw [sp, sp]
    simp only
    by_cases h0 : t = 0
    · subst h0; norm_num
    · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
      rw [if_pos (by linarith), if_pos (by linarith), if_neg (by linarith), if_neg (by linarith)]
      ext <;> simp only <;> ring
