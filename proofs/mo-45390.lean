import OMAStatements.S_mo_45390
import Mathlib

namespace OMA.Aux45390

open Filter Asymptotics

noncomputable def E (c : ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range ⌈x⌉₊, c ^ k * ((x - k) ^ k / k.factorial)

noncomputable def T (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range ⌈x⌉₊, (x - k) ^ k / k.factorial

theorem iter_exp (k : ℕ) : iteratedDeriv k Real.exp 0 = 1 := by
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.exp_zero]

theorem iter_cexp (c : ℝ) (k : ℕ) : iteratedDeriv k (fun x => Real.exp (c * x)) 0 = c ^ k := by
  first
    | rw [iteratedDeriv_exp_const_mul]
    | rw [Real.iteratedDeriv_exp_const_mul]
  simp

theorem iter_f (c : ℝ) (k : ℕ) :
    iteratedDeriv k (fun x => Real.exp x + Real.exp (c * x)) 0 = 1 + c ^ k := by
  have h2 : iteratedDeriv k (Real.exp + fun x => Real.exp (c * x)) 0 =
      iteratedDeriv k Real.exp 0 + iteratedDeriv k (fun x => Real.exp (c * x)) 0 :=
    iteratedDeriv_add
      (by first | fun_prop | exact Real.contDiff_exp.contDiffAt)
      (by first
        | fun_prop
        | exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt)
  have h3 : iteratedDeriv k (fun x => Real.exp x + Real.exp (c * x)) 0 =
      iteratedDeriv k Real.exp 0 + iteratedDeriv k (fun x => Real.exp (c * x)) 0 := h2
  rw [h3, iter_exp, iter_cexp]

theorem delayed_exp (x : ℝ) : OMA.S_mo_45390.delayed Real.exp x = T x := by
  unfold OMA.S_mo_45390.delayed T
  exact Finset.sum_congr rfl (fun k _ => by rw [iter_exp, one_mul])

theorem delayed_f (c x : ℝ) :
    OMA.S_mo_45390.delayed (fun x => Real.exp x + Real.exp (c * x)) x = T x + E c x := by
  unfold OMA.S_mo_45390.delayed T E
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => by rw [iter_f]; ring)

theorem term_nonneg (x : ℝ) (k : ℕ) (hk : k ∈ Finset.range ⌈x⌉₊) :
    0 ≤ (x - k) ^ k / k.factorial := by
  have hkx : (k : ℝ) < x := Nat.lt_ceil.mp (Finset.mem_range.mp hk)
  have h0 : 0 ≤ x - k := by linarith
  exact div_nonneg (pow_nonneg h0 k) (Nat.cast_nonneg _)

theorem E_nonneg (c : ℝ) (hc : 0 ≤ c) (x : ℝ) : 0 ≤ E c x := by
  unfold E
  exact Finset.sum_nonneg (fun k hk => mul_nonneg (pow_nonneg hc k) (term_nonneg x k hk))

theorem T_nonneg (x : ℝ) : 0 ≤ T x := by
  unfold T
  exact Finset.sum_nonneg (fun k hk => term_nonneg x k hk)

theorem E_le (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (K : ℕ) (x : ℝ) (hxK : (K : ℝ) ≤ x) :
    E c x ≤ (∑ k ∈ Finset.range K, x ^ k / (k.factorial : ℝ)) + c ^ K * T x := by
  have hKN : K ≤ ⌈x⌉₊ := Nat.cast_le.mp (hxK.trans (Nat.le_ceil x))
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun k : ℕ => c ^ k * ((x - (k : ℝ)) ^ k / (k.factorial : ℝ))) hKN
  have hA : ∑ k ∈ Finset.range K, c ^ k * ((x - (k : ℝ)) ^ k / (k.factorial : ℝ)) ≤
      ∑ k ∈ Finset.range K, x ^ k / (k.factorial : ℝ) := by
    apply Finset.sum_le_sum
    intro k hk
    have hkK : k < K := Finset.mem_range.mp hk
    have hkx : (k : ℝ) ≤ x := le_trans (Nat.cast_le.mpr hkK.le) hxK
    have h0 : 0 ≤ x - k := by linarith
    have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have h1 : (x - k) ^ k / (k.factorial : ℝ) ≤ x ^ k / (k.factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 (by linarith) k) hfac.le
    have h2 : c ^ k ≤ 1 := pow_le_one₀ hc0 hc1
    have h3 : 0 ≤ (x - k) ^ k / (k.factorial : ℝ) := div_nonneg (pow_nonneg h0 k) hfac.le
    calc c ^ k * ((x - k) ^ k / (k.factorial : ℝ)) ≤ 1 * ((x - k) ^ k / (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 h3
      _ = (x - k) ^ k / (k.factorial : ℝ) := one_mul _
      _ ≤ x ^ k / (k.factorial : ℝ) := h1
  have hB : ∑ k ∈ Finset.Ico K ⌈x⌉₊, c ^ k * ((x - (k : ℝ)) ^ k / (k.factorial : ℝ)) ≤
      c ^ K * T x := by
    unfold T
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.Ico K ⌈x⌉₊, c ^ k * ((x - (k : ℝ)) ^ k / (k.factorial : ℝ))
        ≤ ∑ k ∈ Finset.Ico K ⌈x⌉₊, c ^ K * ((x - (k : ℝ)) ^ k / (k.factorial : ℝ)) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk' := Finset.mem_Ico.mp hk
          have ht : 0 ≤ (x - k) ^ k / (k.factorial : ℝ) :=
            term_nonneg x k (Finset.mem_range.mpr hk'.2)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc0 hc1 hk'.1) ht
      _ ≤ ∑ k ∈ Finset.range ⌈x⌉₊, c ^ K * ((x - (k : ℝ)) ^ k / (k.factorial : ℝ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk
            exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
          · intro k hk _
            exact mul_nonneg (pow_nonneg hc0 K) (term_nonneg x k hk)
  have hE : E c x = ∑ k ∈ Finset.range K, c ^ k * ((x - (k : ℝ)) ^ k / (k.factorial : ℝ)) +
      ∑ k ∈ Finset.Ico K ⌈x⌉₊, c ^ k * ((x - (k : ℝ)) ^ k / (k.factorial : ℝ)) := by
    unfold E
    exact hsplit.symm
  rw [hE]
  exact add_le_add hA hB

theorem E_isLittleO (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (H : Asymptotics.IsEquivalent atTop (OMA.S_mo_45390.delayed Real.exp)
      (fun x => a * Real.exp (b * x))) :
    (E c) =o[atTop] (fun x => a * Real.exp (b * x)) := by
  obtain ⟨C, hCpos, hC⟩ := H.isBigO.exists_pos
  have hCb := hC.bound
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (2 * C) by positivity) hc1
  have hQ : (fun x : ℝ => ∑ k ∈ Finset.range K, x ^ k / (k.factorial : ℝ)) =o[atTop]
      (fun x => Real.exp (b * x)) := by
    have h : (∑ k ∈ Finset.range K, (fun x : ℝ => x ^ k / (k.factorial : ℝ))) =o[atTop]
        (fun x : ℝ => Real.exp (b * x)) :=
      Asymptotics.IsLittleO.sum (fun k _ =>
        ((isLittleO_pow_exp_pos_mul_atTop k hb).const_mul_left ((k.factorial : ℝ)⁻¹)).congr_left
          (fun x => (div_eq_inv_mul _ _).symm))
    refine h.congr_left (fun x => ?_)
    simp [Finset.sum_apply]
  have hQε := (Asymptotics.isLittleO_iff.mp hQ) (show 0 < ε * a / 2 by positivity)
  filter_upwards [hCb, hQε, eventually_ge_atTop (K : ℝ)] with x hD hQx hxK
  have hE0 := E_nonneg c hc0 x
  have hEle := E_le c hc0 hc1.le K x hxK
  have hT0 := T_nonneg x
  have hexp : 0 < Real.exp (b * x) := Real.exp_pos _
  have hae : 0 ≤ a * Real.exp (b * x) := by positivity
  rw [delayed_exp, Real.norm_of_nonneg hT0, Real.norm_of_nonneg hae] at hD
  rw [Real.norm_of_nonneg hexp.le] at hQx
  rw [Real.norm_of_nonneg hE0, Real.norm_of_nonneg hae]
  have hQle : (∑ k ∈ Finset.range K, x ^ k / (k.factorial : ℝ)) ≤
      ε * a / 2 * Real.exp (b * x) :=
    le_trans (le_abs_self _) (by rwa [Real.norm_eq_abs] at hQx)
  have h1 : c ^ K * T x ≤ ε / (2 * C) * (C * (a * Real.exp (b * x))) :=
    mul_le_mul hK.le hD hT0 (by positivity)
  have h2 : ε / (2 * C) * (C * (a * Real.exp (b * x))) = ε * a / 2 * Real.exp (b * x) := by
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
    ring
  linarith

end OMA.Aux45390

open Filter Asymptotics in
theorem OMA.solution : type_of% @OMA.S_mo_45390.main := by
  intro a b ha hb H c hc hcb
  show Asymptotics.IsEquivalent atTop
    (OMA.S_mo_45390.delayed (fun x => Real.exp x + Real.exp (c * x)))
    (fun x => a * (Real.exp (b * x) + Real.exp (c * (b * x))))
  have hc1 : c < 1 := lt_of_lt_of_le hcb (min_le_right _ _)
  have hE := OMA.Aux45390.E_isLittleO a b c ha hb hc.le hc1 H
  have hG2 : (fun x : ℝ => a * Real.exp (c * (b * x))) =o[atTop]
      (fun x => a * Real.exp (b * x)) := by
    have ht : Tendsto (fun x : ℝ => b * x - c * (b * x)) atTop atTop := by
      have h1 : Tendsto (fun x : ℝ => ((1 - c) * b) * x) atTop atTop :=
        tendsto_id.const_mul_atTop (mul_pos (by linarith) hb)
      exact h1.congr (fun x => by ring)
    have h : (fun x : ℝ => Real.exp (c * (b * x))) =o[atTop] (fun x : ℝ => Real.exp (b * x)) :=
      Real.isLittleO_exp_comp_exp_comp.mpr ht
    rw [Asymptotics.isLittleO_iff] at h ⊢
    intro ε hε
    filter_upwards [h hε] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le] at hx
    have p1 : 0 ≤ a * Real.exp (c * (b * x)) := by positivity
    have p2 : 0 ≤ a * Real.exp (b * x) := by positivity
    rw [Real.norm_of_nonneg p1, Real.norm_of_nonneg p2]
    calc a * Real.exp (c * (b * x)) ≤ a * (ε * Real.exp (b * x)) :=
          mul_le_mul_of_nonneg_left hx ha.le
      _ = ε * (a * Real.exp (b * x)) := by ring
  have e1 : OMA.S_mo_45390.delayed (fun x => Real.exp x + Real.exp (c * x)) =
      OMA.S_mo_45390.delayed Real.exp + OMA.Aux45390.E c := by
    funext x
    rw [OMA.Aux45390.delayed_f, Pi.add_apply, OMA.Aux45390.delayed_exp]
  have e2 : (fun x => a * (Real.exp (b * x) + Real.exp (c * (b * x)))) =
      (fun x : ℝ => a * Real.exp (b * x)) + (fun x : ℝ => a * Real.exp (c * (b * x))) := by
    funext x
    simp only [Pi.add_apply]
    ring
  rw [e1, e2]
  exact (H.add_isLittleO hE).trans ((Asymptotics.IsEquivalent.refl).add_isLittleO hG2).symm
