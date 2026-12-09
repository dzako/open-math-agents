import OMAStatements.S_mo_98876
import Mathlib.Tactic

namespace OMA.P_mo_98876

open OMA.S_mo_98876

private noncomputable def hist {t : ℕ} (x : Fin t → ℕ) (r : ℕ) : ℚ :=
  ((Finset.univ.filter fun i => x i = r).card : ℚ)

private lemma hist_const {t s : ℕ} :
    hist (fun _ : Fin t => s) = fun r => if s = r then (t : ℚ) else 0 := by
  funext r
  unfold hist
  by_cases h : s = r <;> simp [h]

private lemma t_sub_hist_zero {t : ℕ} (x : Fin t → ℕ) :
    (t : ℚ) - hist x 0 = ((active x).card : ℚ) := by
  have hcast : ((active x).card : ℚ) + hist x 0 = (t : ℚ) := by
    unfold active hist
    rw [Finset.card_filter, Finset.card_filter]
    push_cast
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ a : Fin t, (if 0 < x a then (1 : ℚ) else 0) + (if x a = 0 then 1 else 0) = 1 := by
      intro a
      by_cases h : x a = 0 <;> simp [h, Nat.pos_iff_ne_zero]
    simp_rw [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  linarith

private lemma hist_eq_sum {t : ℕ} (x : Fin t → ℕ) (j : ℕ) :
    hist x j = ∑ a : Fin t, (if x a = j then (1 : ℚ) else 0) := by
  unfold hist
  rw [Finset.card_filter]
  push_cast
  rfl

private lemma hist_update {t : ℕ} (x : Fin t → ℕ) (i : Fin t) (_hi : 0 < x i) :
    hist (Function.update x i (x i - 1)) = move (hist x) (x i) := by
  funext j
  unfold move
  rw [hist_eq_sum, hist_eq_sum]
  have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin t))
    (fun a => if Function.update x i (x i - 1) a = j then (1 : ℚ) else 0) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin t))
    (fun a => if x a = j then (1 : ℚ) else 0) (Finset.mem_univ i)
  have hrest : ∑ a ∈ Finset.univ.erase i,
      (if Function.update x i (x i - 1) a = j then (1 : ℚ) else 0) =
      ∑ a ∈ Finset.univ.erase i, (if x a = j then (1 : ℚ) else 0) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase ha) (x i - 1) x]
  rw [Function.update_self] at h1
  linarith

private lemma sum_active_bySize {t s k : ℕ} (x : Fin t → ℕ) (hxs : ∀ i, x i ≤ s)
    (payoff : ℚ → ℚ) :
    ∑ i ∈ active x, bySize t s payoff k (move (hist x) (x i)) =
      ∑ r ∈ Finset.Icc 1 s, hist x r * bySize t s payoff k (move (hist x) r) := by
  have hmaps : ∀ i ∈ active x, x i ∈ Finset.Icc 1 s := by
    intro i hi
    have hi0 : 0 < x i := (Finset.mem_filter.mp hi).2
    exact Finset.mem_Icc.mpr ⟨hi0, hxs i⟩
  have hfw := Finset.sum_fiberwise_of_maps_to (g := x) hmaps
    (fun i => bySize t s payoff k (move (hist x) (x i)))
  rw [← hfw]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hfilt : (active x).filter (fun i => x i = r) =
      Finset.univ.filter (fun i => x i = r) := by
    ext i
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨by omega, h⟩
  rw [hfilt]
  calc ∑ i ∈ Finset.univ.filter (fun i => x i = r), bySize t s payoff k (move (hist x) (x i))
      = ∑ _i ∈ Finset.univ.filter (fun i => x i = r), bySize t s payoff k (move (hist x) r) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [(Finset.mem_filter.mp hi).2]
    _ = hist x r * bySize t s payoff k (move (hist x) r) := by
          rw [Finset.sum_const, nsmul_eq_mul]; rfl

private lemma sum_update_add_one {t : ℕ} (x : Fin t → ℕ) (i : Fin t) (hi : 0 < x i) :
    (∑ j : Fin t, Function.update x i (x i - 1) j) + 1 = ∑ j : Fin t, x j := by
  have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin t))
    (Function.update x i (x i - 1)) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin t)) x (Finset.mem_univ i)
  have hrest : ∑ j ∈ Finset.univ.erase i, Function.update x i (x i - 1) j =
      ∑ j ∈ Finset.univ.erase i, x j :=
    Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) (x i - 1) x
  rw [Function.update_self] at h1
  omega

private lemma labeled_eq_bySize {t s : ℕ} (payoff : ℚ → ℚ) :
    ∀ (k : ℕ) (x : Fin t → ℕ), (∀ i, x i ≤ s) → k < ∑ i : Fin t, x i →
      labeled payoff k x = bySize t s payoff k (hist x) := by
  intro k
  induction k with
  | zero =>
    intro x _ _
    simp only [labeled, bySize]
    rw [t_sub_hist_zero]
  | succ k ih =>
    intro x hxs hk
    simp only [labeled, bySize]
    have hnum : ∑ i ∈ active x, labeled payoff k (Function.update x i (x i - 1)) =
        ∑ r ∈ Finset.Icc 1 s, hist x r * bySize t s payoff k (move (hist x) r) := by
      calc ∑ i ∈ active x, labeled payoff k (Function.update x i (x i - 1))
          = ∑ i ∈ active x, bySize t s payoff k (move (hist x) (x i)) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hi0 : 0 < x i := (Finset.mem_filter.mp hi).2
              have hle : ∀ j, Function.update x i (x i - 1) j ≤ s := by
                intro j
                by_cases hji : j = i
                · subst hji; rw [Function.update_self]; have := hxs j; omega
                · rw [Function.update_of_ne hji]; exact hxs j
              have hsum : k < ∑ j : Fin t, Function.update x i (x i - 1) j := by
                have := sum_update_add_one x i hi0
                omega
              rw [ih _ hle hsum, hist_update x i hi0]
        _ = ∑ r ∈ Finset.Icc 1 s, hist x r * bySize t s payoff k (move (hist x) r) :=
              sum_active_bySize x hxs payoff
    rw [hnum, t_sub_hist_zero]

end OMA.P_mo_98876

open OMA.S_mo_98876 OMA.P_mo_98876 in
theorem OMA.solution : type_of% @OMA.S_mo_98876.main := by
  intro t s k hk payoff
  have hsum : k < ∑ _ : Fin t, s := by
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm]
    exact hk
  rw [labeled_eq_bySize payoff k (fun _ => s) (fun _ => le_rfl) hsum, hist_const]
