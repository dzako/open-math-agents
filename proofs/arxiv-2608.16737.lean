import OMAStatements.S_arxiv_2608_16737
import Mathlib

namespace OMA.P_arxiv_2608_16737

open Finset

lemma amgm (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ n * b ≤ ((n * a + b) / (n + 1)) ^ (n + 1) := by
  have hN : (0:ℝ) < n + 1 := by positivity
  have h1 := Real.geom_mean_le_arith_mean2_weighted (w₁ := n / (n+1)) (w₂ := 1 / (n+1))
    (p₁ := a) (p₂ := b) (by positivity) (by positivity) ha hb (by field_simp)
  have hG : 0 ≤ a ^ ((n:ℝ) / (n+1)) * b ^ ((1:ℝ) / (n+1)) := by positivity
  have h2 := pow_le_pow_left₀ hG h1 (n+1)
  have e1 : (a ^ ((n:ℝ) / (n+1))) ^ (n+1) = a ^ n := by
    rw [← Real.rpow_mul_natCast ha]
    have : (n:ℝ) / (n+1) * ((n+1 : ℕ) : ℝ) = (n : ℝ) := by push_cast; field_simp
    rw [this, Real.rpow_natCast]
  have e2 : (b ^ ((1:ℝ) / (n+1))) ^ (n+1) = b := by
    rw [← Real.rpow_mul_natCast hb]
    have : (1:ℝ) / (n+1) * ((n+1 : ℕ) : ℝ) = 1 := by push_cast; field_simp
    rw [this, Real.rpow_one]
  rw [mul_pow, e1, e2] at h2
  have e3 : (n:ℝ) / (n+1) * a + 1 / (n+1) * b = (n * a + b) / (n + 1) := by
    field_simp
  rw [e3] at h2
  exact h2

lemma step (m k : ℕ) (t x : ℝ) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    (m.choose (k+1) : ℝ) * t ^ (k+1) + x * ((m.choose k : ℝ) * t ^ k)
      ≤ ((m+1).choose (k+1) : ℝ) * ((m * t + x) / (m + 1)) ^ (k+1) := by
  have hM : (0:ℝ) < m + 1 := by positivity
  rcases le_or_gt k m with hkm | hkm
  · have i1 : ((m:ℝ) + 1) * (m.choose k : ℝ) = ((m+1).choose (k+1) : ℝ) * ((k : ℝ) + 1) := by
      have := Nat.add_one_mul_choose_eq m k
      exact_mod_cast this
    have i2 : (m.choose (k+1) : ℝ) * ((m:ℝ) + 1) = ((m+1).choose (k+1) : ℝ) * ((m:ℝ) - k) := by
      have := Nat.choose_mul_succ_eq m (k+1)
      have hs : m + 1 - (k + 1) = m - k := by omega
      rw [hs] at this
      have := congrArg (fun z : ℕ => (z : ℝ)) this
      push_cast [Nat.cast_sub hkm] at this
      exact this
    generalize hCdef : ((m+1).choose (k+1) : ℝ) = C at i1 i2 ⊢
    have hC0 : 0 ≤ C := by rw [← hCdef]; positivity
    have hA : (m.choose (k+1) : ℝ) = C * ((m:ℝ) - k) / (m + 1) := by
      rw [eq_div_iff hM.ne']; exact i2
    have hB : (m.choose k : ℝ) = C * ((k:ℝ) + 1) / (m + 1) := by
      rw [eq_div_iff hM.ne']; rw [mul_comm]; exact i1
    set u : ℝ := (((m:ℝ) - k) * t + ((k:ℝ) + 1) * x) / (m + 1) with hu
    have hu0 : 0 ≤ u := by
      have : (0:ℝ) ≤ (m:ℝ) - k := by
        have : (k:ℝ) ≤ m := by exact_mod_cast hkm
        linarith
      positivity
    have key := amgm k t u ht hu0
    have e1 : ((k:ℝ) * t + u) / (k + 1) = (m * t + x) / (m + 1) := by
      rw [hu]; field_simp; ring
    rw [e1] at key
    have e2 : (m.choose (k+1) : ℝ) * t ^ (k+1) + x * ((m.choose k : ℝ) * t ^ k)
        = C * (t ^ k * u) := by
      rw [hA, hB, hu]; field_simp; ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left key hC0
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < k + 1), Nat.choose_eq_zero_of_lt hkm]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    positivity

lemma gen {ι : Type*} [DecidableEq ι] (s : Finset ι) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    ∀ k : ℕ, ∑ T ∈ s.powersetCard k, ∏ i ∈ T, b i
      ≤ (s.card.choose k : ℝ) * ((∑ i ∈ s, b i) / s.card) ^ k := by
  induction s using Finset.induction_on with
  | empty =>
    intro k
    cases k with
    | zero => simp
    | succ k =>
      rw [powersetCard_eq_empty.2 (by simp)]
      simp
  | insert a s ha ih =>
    intro k
    cases k with
    | zero => simp
    | succ k =>
      have hdisj : Disjoint (s.powersetCard (k+1)) ((s.powersetCard k).image (insert a)) := by
        rw [disjoint_left]
        intro T hT hT'
        obtain ⟨U, -, rfl⟩ := mem_image.1 hT'
        exact ha ((mem_powersetCard.1 hT).1 (mem_insert_self a U))
      have hinj : ∀ x ∈ s.powersetCard k, ∀ y ∈ s.powersetCard k,
          insert a x = insert a y → x = y := by
        intro x hx y hy hxy
        have hax : a ∉ x := fun h => ha ((mem_powersetCard.1 hx).1 h)
        have hay : a ∉ y := fun h => ha ((mem_powersetCard.1 hy).1 h)
        have := congrArg (fun z => Finset.erase z a) hxy
        simp only [erase_insert hax, erase_insert hay] at this
        exact this
      have hprod : ∀ T ∈ s.powersetCard k, ∏ i ∈ insert a T, b i = b a * ∏ i ∈ T, b i := by
        intro T hT
        exact prod_insert (fun h => ha ((mem_powersetCard.1 hT).1 h))
      rw [powersetCard_succ_insert ha, sum_union hdisj, sum_image hinj, sum_congr rfl hprod,
        ← mul_sum, card_insert_of_notMem ha, sum_insert ha]
      have hS : (∑ i ∈ s, b i) = (s.card : ℝ) * ((∑ i ∈ s, b i) / s.card) := by
        rcases Nat.eq_zero_or_pos s.card with h0 | hpos
        · have hz : (∑ i ∈ s, b i) = 0 := by rw [card_eq_zero.1 h0, sum_empty]
          rw [hz, zero_div, mul_zero]
        · have : (s.card : ℝ) ≠ 0 := by positivity
          field_simp
      have hnn : 0 ≤ (∑ i ∈ s, b i) / s.card := by
        apply div_nonneg
        · exact sum_nonneg (fun i _ => hb i)
        · exact Nat.cast_nonneg _
      calc _ ≤ (s.card.choose (k+1) : ℝ) * ((∑ i ∈ s, b i) / s.card) ^ (k+1)
            + b a * ((s.card.choose k : ℝ) * ((∑ i ∈ s, b i) / s.card) ^ k) :=
            add_le_add (ih (k+1)) (mul_le_mul_of_nonneg_left (ih k) (hb a))
        _ ≤ ((s.card+1).choose (k+1) : ℝ)
            * ((s.card * ((∑ i ∈ s, b i) / s.card) + b a) / (s.card + 1)) ^ (k+1) :=
            step s.card k _ (b a) hnn (hb a)
        _ = _ := by
          rw [← hS, add_comm (∑ i ∈ s, b i) (b a)]
          push_cast
          ring

theorem maclaurin_main : ∀ (h : ℕ) (b : Fin h → ℝ), (∀ i, 0 ≤ b i) → ∀ k : ℕ,
    ∑ T ∈ Finset.univ.powersetCard k, ∏ i ∈ T, b i ≤ (h.choose k : ℝ) * ((∑ i, b i) / h) ^ k := by
  intro h b hb k
  have := gen (Finset.univ : Finset (Fin h)) b hb k
  rw [card_univ, Fintype.card_fin] at this
  exact this

end OMA.P_arxiv_2608_16737

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_16737.main :=
  OMA.P_arxiv_2608_16737.maclaurin_main
