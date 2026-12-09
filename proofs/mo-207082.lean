import OMAStatements.S_mo_207082
import Mathlib

namespace OMA.P_mo_207082

open OMA.S_mo_207082

noncomputable def sq {d : ℕ} (x : Fin d → ℤ) : ℝ := ∑ i, ((x i : ℝ)) ^ 2

def cb (d N : ℕ) (x : Fin d → ℤ) : Prop := ∀ i, |x i| ≤ (N : ℤ) + 1

noncomputable def T (d N : ℕ) (n : ℕ) (x : Fin d → ℤ) : ℝ :=
  ∑ k ∈ Finset.range n, surv d N k x

theorem sq_nonneg' {d : ℕ} (x : Fin d → ℤ) : 0 ≤ sq x :=
  Finset.sum_nonneg (fun i _ => sq_nonneg _)

theorem sq_step {d : ℕ} (x : Fin d → ℤ) (i : Fin d) (b : Bool) :
    sq (x + step (i, b)) = sq x + 2 * (x i : ℝ) * (if b then 1 else -1) + 1 := by
  unfold sq
  have key : ∀ j, ((((x + step (i, b)) j : ℤ) : ℝ)) ^ 2 =
      (x j : ℝ) ^ 2 + (if j = i then 2 * (x i : ℝ) * (if b then 1 else -1) + 1 else 0) := by
    intro j
    by_cases h : j = i
    · subst h
      cases b <;> simp [step] <;> ring
    · simp [step, Pi.single_apply, h]
  rw [Finset.sum_congr rfl (fun j _ => key j), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  ring

theorem sum_sq_step {d : ℕ} (x : Fin d → ℤ) :
    ∑ s : Fin d × Bool, sq (x + step s) = 2 * d * (sq x + 1) := by
  rw [Fintype.sum_prod_type]
  simp only [sq_step, Fintype.sum_bool, if_true]
  simp only [Bool.false_eq_true, if_false]
  have : ∀ i : Fin d, (sq x + 2 * (x i : ℝ) * 1 + 1 + (sq x + 2 * (x i : ℝ) * (-1) + 1))
      = 2 * (sq x + 1) := fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => this i)]
  simp [Finset.sum_const, Finset.card_univ]
  ring

theorem surv_succ_in {d N : ℕ} {x : Fin d → ℤ} (h : inBox d N x) (k : ℕ) :
    surv d N (k + 1) x = (1 / (2 * d : ℝ)) * ∑ s : Fin d × Bool, surv d N k (x + step s) := by
  rw [surv, if_pos h]

theorem surv_zero_in {d N : ℕ} {x : Fin d → ℤ} (h : inBox d N x) : surv d N 0 x = 1 := by
  rw [surv, if_pos h]

theorem surv_out {d N : ℕ} {x : Fin d → ℤ} (h : ¬ inBox d N x) (k : ℕ) : surv d N k x = 0 := by
  cases k with
  | zero => rw [surv, if_neg h]
  | succ k => rw [surv, if_neg h]

theorem surv_nonneg (d N : ℕ) : ∀ k (x : Fin d → ℤ), 0 ≤ surv d N k x := by
  intro k
  induction k with
  | zero => intro x; rw [surv]; split_ifs <;> norm_num
  | succ k ih =>
    intro x
    rw [surv]
    split_ifs
    · apply mul_nonneg
      · positivity
      · exact Finset.sum_nonneg (fun s _ => ih _)
    · exact le_refl _

theorem T_out {d N : ℕ} {x : Fin d → ℤ} (h : ¬ inBox d N x) (n : ℕ) : T d N n x = 0 := by
  unfold T
  exact Finset.sum_eq_zero (fun k _ => surv_out h k)

theorem T_succ_in {d N : ℕ} {x : Fin d → ℤ} (h : inBox d N x) (n : ℕ) :
    T d N (n + 1) x = 1 + (1 / (2 * d : ℝ)) * ∑ s : Fin d × Bool, T d N n (x + step s) := by
  unfold T
  rw [Finset.sum_range_succ', surv_zero_in h]
  simp only [surv_succ_in h]
  rw [← Finset.mul_sum, Finset.sum_comm]
  ring

theorem cb_step {d N : ℕ} {x : Fin d → ℤ} (h : inBox d N x) (s : Fin d × Bool) :
    cb d N (x + step s) := by
  intro j
  obtain ⟨h1, h2⟩ := abs_le.mp (h j)
  obtain ⟨i, b⟩ := s
  simp only [Pi.add_apply, step, Pi.single_apply]
  split_ifs <;> exact abs_le.mpr ⟨by omega, by omega⟩

theorem sq_le_of_cb {d N : ℕ} {x : Fin d → ℤ} (h : cb d N x) :
    sq x ≤ d * ((N : ℝ) + 1) ^ 2 := by
  unfold sq
  have : ∀ i, ((x i : ℝ)) ^ 2 ≤ ((N : ℝ) + 1) ^ 2 := by
    intro i
    have h' : |(x i : ℝ)| ≤ (N : ℝ) + 1 := by exact_mod_cast h i
    obtain ⟨a1, a2⟩ := abs_le.mp h'
    nlinarith
  calc ∑ i, ((x i : ℝ)) ^ 2 ≤ ∑ _i : Fin d, ((N : ℝ) + 1) ^ 2 :=
        Finset.sum_le_sum (fun i _ => this i)
    _ = d * ((N : ℝ) + 1) ^ 2 := by simp [Finset.sum_const, Finset.card_univ]

theorem le_sq_of_cb_out {d N : ℕ} {x : Fin d → ℤ} (h : cb d N x) (ho : ¬ inBox d N x) :
    ((N : ℝ) + 1) ^ 2 ≤ sq x := by
  have : ∃ i, ¬ |x i| ≤ (N : ℤ) := by
    by_contra hc
    push Not at hc
    exact ho hc
  obtain ⟨i, hi⟩ := this
  have heq : |x i| = (N : ℤ) + 1 := by have := h i; omega
  have h3 : (x i) ^ 2 = ((N : ℤ) + 1) ^ 2 := by rw [← sq_abs, heq]
  have h4 : ((x i : ℝ)) ^ 2 = ((N : ℝ) + 1) ^ 2 := by exact_mod_cast h3
  unfold sq
  rw [← h4]
  exact Finset.single_le_sum (f := fun j => ((x j : ℝ)) ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)

theorem upper {d N : ℕ} (hd : 1 ≤ d) :
    ∀ n (x : Fin d → ℤ), cb d N x → T d N n x ≤ d * ((N : ℝ) + 1) ^ 2 - sq x := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  intro n
  induction n with
  | zero =>
    intro x hx
    have := sq_le_of_cb hx
    simp [T]
    linarith
  | succ n ih =>
    intro x hx
    by_cases hb : inBox d N x
    · rw [T_succ_in hb]
      have hS : ∑ s : Fin d × Bool, T d N n (x + step s) ≤
          ∑ s : Fin d × Bool, (d * ((N : ℝ) + 1) ^ 2 - sq (x + step s)) :=
        Finset.sum_le_sum (fun s _ => ih _ (cb_step hb s))
      rw [Finset.sum_sub_distrib, sum_sq_step] at hS
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul] at hS
      push_cast at hS
      have hc : (1 / (2 * d : ℝ)) * (2 * d) = 1 := by field_simp
      have hpos : 0 ≤ (1 / (2 * d : ℝ)) := by positivity
      have := mul_le_mul_of_nonneg_left hS hpos
      have e : (1 / (2 * d : ℝ)) * ((d : ℝ) * 2 * (d * ((N : ℝ) + 1) ^ 2) - 2 * d * (sq x + 1))
          = (1 / (2 * d : ℝ)) * (2 * d) * (d * ((N : ℝ) + 1) ^ 2 - sq x - 1) := by ring
      rw [e, hc] at this
      linarith
    · rw [T_out hb]
      have := sq_le_of_cb hx
      linarith

theorem lower {d N : ℕ} (hd : 1 ≤ d) :
    ∀ n (x : Fin d → ℤ), cb d N x →
      ((N : ℝ) + 1) ^ 2 * (1 - surv d N n x) ≤ T d N n x + sq x := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  intro n
  induction n with
  | zero =>
    intro x hx
    by_cases hb : inBox d N x
    · rw [surv_zero_in hb]
      simp [T]
      exact sq_nonneg' x
    · rw [surv_out hb, T_out hb]
      have := le_sq_of_cb_out hx hb
      linarith
  | succ n ih =>
    intro x hx
    by_cases hb : inBox d N x
    · rw [T_succ_in hb, surv_succ_in hb]
      have hS : ∑ s : Fin d × Bool, ((N : ℝ) + 1) ^ 2 * (1 - surv d N n (x + step s)) ≤
          ∑ s : Fin d × Bool, (T d N n (x + step s) + sq (x + step s)) :=
        Finset.sum_le_sum (fun s _ => ih _ (cb_step hb s))
      rw [Finset.sum_add_distrib, sum_sq_step, ← Finset.mul_sum, Finset.sum_sub_distrib] at hS
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul] at hS
      push_cast at hS
      have hc : (1 / (2 * d : ℝ)) * (2 * d) = 1 := by field_simp
      have hpos : 0 ≤ (1 / (2 * d : ℝ)) := by positivity
      have := mul_le_mul_of_nonneg_left hS hpos
      set S1 := ∑ s : Fin d × Bool, surv d N n (x + step s)
      set S2 := ∑ s : Fin d × Bool, T d N n (x + step s)
      have e1 : (1 / (2 * d : ℝ)) * (((N : ℝ) + 1) ^ 2 * ((d : ℝ) * 2 * 1 - S1)) =
          ((N : ℝ) + 1) ^ 2 * ((1 / (2 * d : ℝ)) * (2 * d)) -
            ((N : ℝ) + 1) ^ 2 * ((1 / (2 * d : ℝ)) * S1) := by ring
      have e2 : (1 / (2 * d : ℝ)) * (S2 + 2 * d * (sq x + 1)) =
          (1 / (2 * d : ℝ)) * S2 + (1 / (2 * d : ℝ)) * (2 * d) * (sq x + 1) := by ring
      rw [e1, e2, hc] at this
      nlinarith
    · rw [surv_out hb, T_out hb]
      have := le_sq_of_cb_out hx hb
      linarith

theorem cb_zero (d N : ℕ) : cb d N (0 : Fin d → ℤ) := by
  intro i; simp; omega

theorem sq_zero' (d : ℕ) : sq (0 : Fin d → ℤ) = 0 := by simp [sq]

theorem summ {d : ℕ} (hd : 1 ≤ d) (N : ℕ) : Summable (fun n : ℕ => surv d N n 0) := by
  apply summable_of_sum_range_le (c := d * ((N : ℝ) + 1) ^ 2)
  · intro n; exact surv_nonneg d N n 0
  · intro n
    have := upper hd (N := N) n 0 (cb_zero d N)
    rw [sq_zero'] at this
    simpa [T] using this

theorem E_upper {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    expectedExitTime d N ≤ d * ((N : ℝ) + 1) ^ 2 := by
  unfold expectedExitTime
  apply Real.tsum_le_of_sum_range_le
  · intro n; exact surv_nonneg d N n 0
  · intro n
    have := upper hd (N := N) n 0 (cb_zero d N)
    rw [sq_zero'] at this
    simpa [T] using this

theorem E_lower {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    ((N : ℝ) + 1) ^ 2 ≤ expectedExitTime d N := by
  unfold expectedExitTime
  have hs := summ hd N
  have ht : Filter.Tendsto (fun n : ℕ => ((N : ℝ) + 1) ^ 2 * (1 - surv d N n 0))
      Filter.atTop (nhds (((N : ℝ) + 1) ^ 2 * (1 - 0))) :=
    (hs.tendsto_atTop_zero.const_sub 1).const_mul _
  rw [sub_zero, mul_one] at ht
  apply le_of_tendsto' ht
  intro n
  have h1 := lower hd (N := N) n 0 (cb_zero d N)
  rw [sq_zero', add_zero] at h1
  have h2 : T d N n 0 ≤ ∑' k, surv d N k 0 :=
    hs.sum_le_tsum (Finset.range n) (fun k _ => surv_nonneg d N k 0)
  linarith

end OMA.P_mo_207082

open OMA.P_mo_207082 in
theorem OMA.solution : type_of% @OMA.S_mo_207082.main := by
  intro d hd
  refine ⟨fun N => summ hd N, ?_⟩
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨?_, ?_⟩
  · apply Asymptotics.IsBigO.of_bound (4 * d)
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 := E_upper hd N
    have h0 := E_lower hd N
    have hE : 0 ≤ OMA.S_mo_207082.expectedExitTime d N := le_trans (by positivity) h0
    have hq : ((N : ℝ) + 1) ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by nlinarith
    have hq2 : (d : ℝ) * ((N : ℝ) + 1) ^ 2 ≤ (d : ℝ) * (4 * (N : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hE,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 2)]
    linarith
  · apply Asymptotics.IsBigO.of_bound 1
    filter_upwards with N
    have h0 := E_lower hd N
    have hE : 0 ≤ OMA.S_mo_207082.expectedExitTime d N := le_trans (by positivity) h0
    have hq : (N : ℝ) ^ 2 ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hE,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 2)]
    linarith
