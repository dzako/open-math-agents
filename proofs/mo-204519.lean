import OMAStatements.S_mo_204519
import Mathlib

namespace P14mo204519
open OMA.S_mo_204519

theorem walsh_decomp {n : ℕ} (f : (Fin n → ZMod 2) → Bool) (γ : Fin n → ZMod 2) :
    walsh f γ = (∑ x, sign (dot x γ)) -
      2 * ∑ x ∈ Finset.univ.filter (fun x => f x = true), sign (dot x γ) := by
  unfold walsh
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro x _
  cases f x <;> simp <;> ring

theorem sign_add_one (b : ZMod 2) : sign (b + 1) = - sign b := by
  fin_cases b <;> decide

theorem sum_sign_eq_zero {n : ℕ} (γ : Fin n → ZMod 2) (hγ : γ ≠ 0) :
    (∑ x, sign (dot x γ)) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, γ i ≠ 0 := by
    by_contra h
    push Not at h
    exact hγ (funext h)
  have hi1 : γ i = 1 := by
    have h01 : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
    exact h01 _ hi
  have key : ∀ x : Fin n → ZMod 2, dot (x + Pi.single i 1) γ = dot x γ + 1 := by
    intro x
    unfold dot
    have : ∀ j, ((x + Pi.single i (1 : ZMod 2) : Fin n → ZMod 2)) j * γ j = x j * γ j + (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) j * γ j := by
      intro j
      rw [Pi.add_apply, add_mul]
    rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, one_mul, hi1]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have h2 : (∑ x, sign (dot (x + Pi.single i 1) γ)) = ∑ x, sign (dot x γ) :=
    Fintype.sum_equiv (Equiv.addRight (Pi.single i (1 : ZMod 2))) _ _ (fun x => by simp)
  simp only [key, sign_add_one, Finset.sum_neg_distrib] at h2
  linarith

theorem abs_sign (b : ZMod 2) : |sign b| = 1 := by
  fin_cases b <;> decide

theorem abs_sum_le {n : ℕ} (S : Finset (Fin n → ZMod 2)) (γ : Fin n → ZMod 2) :
    |∑ x ∈ S, sign (dot x γ)| ≤ (S.card : ℤ) := by
  calc |∑ x ∈ S, sign (dot x γ)| ≤ ∑ x ∈ S, |sign (dot x γ)| := Finset.abs_sum_le_sum_abs _ _
    _ = S.card := by simp [abs_sign]

theorem exists_const {n : ℕ} (S : Finset (Fin n → ZMod 2)) (hn : 0 < n) (hS : S.card ≤ n) :
    ∃ γ ≠ (0 : Fin n → ZMod 2), ∃ c : ZMod 2, ∀ x ∈ S, dot x γ = c := by
  rcases S.eq_empty_or_nonempty with h | ⟨x0, hx0⟩
  · refine ⟨Pi.single ⟨0, hn⟩ 1, ?_, 0, by simp [h]⟩
    intro h0
    have := congrFun h0 ⟨0, hn⟩
    simp at this
  · let L : (Fin n → ZMod 2) → (↥(S.erase x0) → ZMod 2) :=
      fun γ x => dot (x : Fin n → ZMod 2) γ - dot x0 γ
    have hcard : Fintype.card (↥(S.erase x0) → ZMod 2) < Fintype.card (Fin n → ZMod 2) := by
      simp only [Fintype.card_fun, Fintype.card_coe, ZMod.card, Fintype.card_fin]
      rw [Finset.card_erase_of_mem hx0]
      apply Nat.pow_lt_pow_right (by norm_num)
      have : 0 < S.card := Finset.card_pos.mpr ⟨x0, hx0⟩
      omega
    obtain ⟨γ1, γ2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt L hcard
    refine ⟨γ1 - γ2, sub_ne_zero.mpr hne, dot x0 (γ1 - γ2), ?_⟩
    have lin : ∀ x : Fin n → ZMod 2, dot x (γ1 - γ2) = dot x γ1 - dot x γ2 := by
      intro x
      unfold dot
      simp [mul_sub, Finset.sum_sub_distrib]
    intro x hx
    by_cases hxx : x = x0
    · rw [hxx]
    · have hx' : x ∈ S.erase x0 := Finset.mem_erase.mpr ⟨hxx, hx⟩
      have := congrFun heq ⟨x, hx'⟩
      simp only [L] at this
      rw [lin, lin]
      linear_combination this

end P14mo204519

open P14mo204519 OMA.S_mo_204519 in
theorem OMA.solution : type_of% @OMA.S_mo_204519.main := by
  intro n f
  simp only
  refine ⟨?_, ?_, ?_⟩
  · rw [walsh_decomp]
    have h0 : ∀ x : Fin n → ZMod 2, sign (dot x 0) = 1 := by
      intro x
      simp [dot, sign]
    simp only [h0, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    ring
  · intro γ hγ
    rw [walsh_decomp, sum_sign_eq_zero γ hγ, zero_sub, abs_neg, abs_mul]
    have := abs_sum_le (Finset.univ.filter (fun x => f x = true)) γ
    simp only [abs_two]
    linarith
  · intro hn hs
    obtain ⟨γ, hγ, c, hc⟩ := exists_const (Finset.univ.filter (fun x => f x = true)) hn hs
    refine ⟨γ, hγ, ?_⟩
    rw [walsh_decomp, sum_sign_eq_zero γ hγ, zero_sub, abs_neg, abs_mul,
      Finset.sum_congr rfl (fun x hx => by rw [hc x hx])]
    simp only [Finset.sum_const, nsmul_eq_mul, abs_mul, abs_two, abs_sign, mul_one,
      Nat.abs_cast]
