import OMAReductions.R_Erdos694_erdos_694_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos694.erdos_694.R1.H2.R1.H2.R1.H4: triple convolutions in a finite abelian group.
-- Credit: @ennui2342. After Matomäki–Merikoski–Teräväinen (arXiv:2401.17570, Proposition 9.1); the
-- characters of order at least 3 are bounded by the majorant (cos t)₊ ≤ a₀ + ½cos t + 0.18 cos 2t.


/-! Triple-convolution lower bound on a finite abelian group (after Matomäki–Merikoski–Teräväinen,
arXiv:2401.17570, Proposition 9.1), with a simpler bound for characters of order `≥ 3` via the
trigonometric majorant `(cos x)₊ ≤ a₀ + ½ cos x + a₂ cos 2x`. -/

open Finset Complex

namespace TripleConv

variable {α : Type*} [AddCommGroup α] [Fintype α] [DecidableEq α]

/-- Normalised Fourier coefficient `ĝ(ψ) = 𝔼ₓ g(x) ψ(-x)`. -/
noncomputable def fhat (g : α → ℝ) (ψ : AddChar α ℂ) : ℂ :=
  (∑ x, (g x : ℂ) * ψ (-x)) / Fintype.card α

lemma card_pos' : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos

lemma norm_apply (ψ : AddChar α ℂ) (x : α) : ‖ψ x‖ = 1 := AddChar.norm_apply ψ x

lemma char_sub3 (ψ : AddChar α ℂ) (a x y z : α) :
    ψ (a - x - y - z) = ψ a * ψ (-x) * ψ (-y) * ψ (-z) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, AddChar.map_add_eq_mul,
    AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]

lemma cube_expand (ψ : AddChar α ℂ) (g : α → ℝ) (a : α) :
    ψ a * (∑ x, (g x : ℂ) * ψ (-x)) ^ 3 =
      ∑ x, ∑ y, ∑ z, (g x : ℂ) * g y * g z * ψ (a - x - y - z) := by
  simp only [pow_three, Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  rw [char_sub3]; ring

/-- **Triple convolution identity.** -/
theorem triple_identity (g : α → ℝ) (a : α) :
    ((∑ x, ∑ y, g x * g y * g (a - x - y) : ℝ) : ℂ) =
      (Fintype.card α : ℂ) ^ 2 * ∑ ψ : AddChar α ℂ, ψ a * fhat g ψ ^ 3 := by
  have hN : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : ∀ ψ : AddChar α ℂ, ψ a * fhat g ψ ^ 3 =
      (∑ x, ∑ y, ∑ z, (g x : ℂ) * g y * g z * ψ (a - x - y - z)) / (Fintype.card α : ℂ) ^ 3 := by
    intro ψ; unfold fhat; rw [div_pow, mul_div_assoc', cube_expand]
  simp_rw [h1, ← sum_div]
  -- swap the character sum inside
  have h2 : (∑ ψ : AddChar α ℂ, ∑ x, ∑ y, ∑ z, (g x : ℂ) * g y * g z * ψ (a - x - y - z)) =
      ∑ x, ∑ y, ∑ z, (g x : ℂ) * g y * g z *
        (if a - x - y - z = 0 then (Fintype.card α : ℂ) else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← mul_sum, AddChar.sum_apply_eq_ite]; try push_cast
  rw [h2]
  have h3 : ∀ x y : α, (∑ z, (g x : ℂ) * g y * g z *
      (if a - x - y - z = 0 then (Fintype.card α : ℂ) else 0)) =
      (g x : ℂ) * g y * g (a - x - y) * Fintype.card α := by
    intro x y
    rw [sum_eq_single (a - x - y)]
    · simp
    · intro z _ hz
      rw [if_neg]; · simp
      intro h; apply hz; rw [sub_eq_zero] at h; exact h.symm
    · intro h; exact absurd (mem_univ _) h
  simp_rw [h3]
  push_cast
  simp_rw [← sum_mul]
  field_simp
  try ring


lemma sum_char_neg (ψ : AddChar α ℂ) : ∑ x, ψ (-x) = ∑ x, ψ x :=
  Fintype.sum_equiv (Equiv.neg α) _ _ (fun _ => rfl)

lemma sum_char_eq_zero {ψ : AddChar α ℂ} (hψ : ψ ≠ 0) : ∑ x, ψ x = 0 := by
  rw [AddChar.sum_eq_ite, if_neg hψ]

/-- **Parseval.** -/
theorem parseval (g : α → ℝ) :
    ∑ ψ : AddChar α ℂ, ‖fhat g ψ‖ ^ 2 = (∑ x, g x ^ 2) / Fintype.card α := by
  have hN : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hnorm : ∀ ψ : AddChar α ℂ, ((‖fhat g ψ‖ : ℂ) ^ 2) =
      (∑ x, ∑ y, (g x : ℂ) * g y * ψ (y - x)) / (Fintype.card α : ℂ) ^ 2 := by
    intro ψ
    rw [← Complex.mul_conj']
    unfold fhat
    rw [map_div₀, Complex.conj_natCast, map_sum]
    simp only [map_mul, Complex.conj_ofReal]
    rw [div_mul_div_comm, sum_mul_sum, ← sq]
    congr 1
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [← AddChar.map_neg_eq_conj, neg_neg, sub_eq_add_neg, AddChar.map_add_eq_mul]; ring
  apply Complex.ofReal_injective
  push_cast
  simp_rw [hnorm, ← sum_div]
  rw [sum_comm]
  have hin : ∀ x : α, (∑ y, ∑ ψ : AddChar α ℂ, (g x : ℂ) * g y * ψ (y - x)) =
      (g x : ℂ) ^ 2 * Fintype.card α := by
    intro x
    simp_rw [← mul_sum, AddChar.sum_apply_eq_ite]
    rw [sum_eq_single x]
    · simp; ring
    · intro y _ hy; rw [if_neg (sub_ne_zero.mpr hy)]; simp
    · intro h; exact absurd (mem_univ _) h
  have hsw : ∀ x : α, (∑ ψ : AddChar α ℂ, ∑ y, (g x : ℂ) * g y * ψ (y - x)) =
      ∑ y, ∑ ψ : AddChar α ℂ, (g x : ℂ) * g y * ψ (y - x) := fun x => sum_comm
  simp_rw [hsw]
  simp_rw [hin, ← sum_mul]
  field_simp

/-- The constant of the trigonometric majorant `(cos t)₊ ≤ a₀ + ½ cos t + a₂ cos 2t`. -/
noncomputable def a0 : ℝ := 2546 / 7200

lemma majorant (w : ℂ) (hw : ‖w‖ = 1) :
    max w.re 0 ≤ a0 + 1 / 2 * w.re + 9 / 50 * (w ^ 2).re := by
  have h1 : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := Complex.sq_norm w; rw [hw, Complex.normSq_apply] at this; nlinarith
  have h2 : (w ^ 2).re = 2 * w.re ^ 2 - 1 := by
    rw [sq, Complex.mul_re]; nlinarith
  rw [h2]; unfold a0
  rcases le_total w.re 0 with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg (w.re + 25 / 36)]
  · rw [max_eq_left h]; nlinarith [sq_nonneg (w.re - 25 / 36)]

/-- **Characters of order `≥ 3`.** -/
theorem norm_fhat_le (g : α → ℝ) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (ψ : AddChar α ℂ) (hψ2 : ψ + ψ ≠ 0) : ‖fhat g ψ‖ ≤ a0 := by
  have hψ : ψ ≠ 0 := by intro h; apply hψ2; rw [h, add_zero]
  set z := fhat g ψ with hz
  by_cases hz0 : z = 0
  · rw [hz0, norm_zero]; unfold a0; norm_num
  set u : ℂ := (starRingEnd ℂ) z / (‖z‖ : ℂ) with hu
  have hzn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz0
  have huz : u * z = ‖z‖ := by
    rw [hu, div_mul_eq_mul_div, mul_comm, Complex.mul_conj', div_eq_iff hzn]
    push_cast; ring
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz0)]
  have hN : (0 : ℝ) < Fintype.card α := card_pos'
  have hexp : u * z = (∑ x, (g x : ℂ) * (u * ψ (-x))) / Fintype.card α := by
    rw [hz]; unfold fhat; rw [mul_div_assoc', mul_sum]
    congr 1; refine sum_congr rfl fun x _ => by ring
  have hre : ‖z‖ = (∑ x, g x * (u * ψ (-x)).re) / Fintype.card α := by
    have := congrArg Complex.re (huz.symm.trans hexp)
    rw [Complex.ofReal_re] at this
    rw [this, Complex.div_natCast_re, Complex.re_sum]
    congr 1; refine sum_congr rfl fun x _ => ?_
    rw [Complex.re_ofReal_mul]
  have hw : ∀ x, ‖u * ψ (-x)‖ = 1 := fun x => by rw [norm_mul, hun, norm_apply, one_mul]
  have hpt : ∀ x, g x * (u * ψ (-x)).re ≤
      a0 + 1 / 2 * (u * ψ (-x)).re + 9 / 50 * ((u * ψ (-x)) ^ 2).re := by
    intro x
    have hm := majorant _ (hw x)
    have : g x * (u * ψ (-x)).re ≤ max (u * ψ (-x)).re 0 := by
      rcases le_total (u * ψ (-x)).re 0 with h | h
      · rw [max_eq_right h]; nlinarith [hg0 x]
      · rw [max_eq_left h]; nlinarith [hg1 x]
    linarith
  have hs1 : ∑ x, (u * ψ (-x)).re = 0 := by
    rw [← Complex.re_sum, ← mul_sum, sum_char_neg, sum_char_eq_zero hψ, mul_zero, Complex.zero_re]
  have hs2 : ∑ x, ((u * ψ (-x)) ^ 2).re = 0 := by
    rw [← Complex.re_sum]
    have : ∀ x, (u * ψ (-x)) ^ 2 = u ^ 2 * (ψ + ψ) (-x) := fun x => by
      rw [AddChar.add_apply]; ring
    simp_rw [this]
    rw [← mul_sum, sum_char_neg, sum_char_eq_zero hψ2, mul_zero, Complex.zero_re]
  rw [hre, div_le_iff₀ hN]
  calc ∑ x, g x * (u * ψ (-x)).re
      ≤ ∑ x, (a0 + 1 / 2 * (u * ψ (-x)).re + 9 / 50 * ((u * ψ (-x)) ^ 2).re) := sum_le_sum fun x _ => hpt x
    _ = a0 * Fintype.card α + 1 / 2 * (∑ x, (u * ψ (-x)).re) +
          9 / 50 * ∑ x, ((u * ψ (-x)) ^ 2).re := by
        rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, ← mul_sum, ← mul_sum,
          nsmul_eq_mul]; ring
    _ = a0 * Fintype.card α := by rw [hs1, hs2]; ring


lemma quad_values {ψ : AddChar α ℂ} (h : ψ + ψ = 0) (x : α) : ψ x = 1 ∨ ψ x = -1 := by
  have h1 : ψ x * ψ x = 1 := by rw [← AddChar.add_apply, h, AddChar.zero_apply]
  have : (ψ x - 1) * (ψ x + 1) = 0 := by ring_nf; rw [sq, h1]; ring
  rcases mul_eq_zero.mp this with h2 | h2
  · left; linear_combination h2
  · right; linear_combination h2

lemma quad_im {ψ : AddChar α ℂ} (h : ψ + ψ = 0) (x : α) : (ψ x).im = 0 := by
  rcases quad_values h x with h1 | h1 <;> simp [h1]

lemma fhat_zero (g : α → ℝ) (δ : ℝ) (hmean : ∑ x, g x = δ * Fintype.card α) :
    fhat g 0 = δ := by
  have hN : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold fhat
  simp only [AddChar.zero_apply, mul_one]
  rw [div_eq_iff hN]
  exact_mod_cast hmean

/-- **Triple-convolution lower bound** (Matomäki–Merikoski–Teräväinen, Prop. 9.1, in the range
where the quadratic characters dominate). -/
theorem triple_lower (g : α → ℝ) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) (a : α) (δ η : ℝ)
    (hmean : ∑ x, g x = δ * Fintype.card α) (hK : a0 ≤ δ - η)
    (hquad : ∀ ψ : AddChar α ℂ, ψ ≠ 0 → ψ + ψ = 0 → η - δ ≤ (ψ a * fhat g ψ).re) :
    (Fintype.card α : ℝ) ^ 2 * (δ ^ 3 - (δ - η) * (δ - δ ^ 2)) ≤
      ∑ x, ∑ y, g x * g y * g (a - x - y) := by
  set K := δ - η with hKdef
  have hK0 : 0 ≤ K := le_trans (by unfold a0; norm_num) hK
  have hN : (0 : ℝ) < Fintype.card α := card_pos'
  have hid := congrArg Complex.re (triple_identity g a)
  rw [Complex.ofReal_re] at hid
  rw [hid]
  have hre : ((Fintype.card α : ℂ) ^ 2 * ∑ ψ : AddChar α ℂ, ψ a * fhat g ψ ^ 3).re =
      (Fintype.card α : ℝ) ^ 2 * ∑ ψ : AddChar α ℂ, (ψ a * fhat g ψ ^ 3).re := by
    rw [← Complex.re_sum]
    have : ((Fintype.card α : ℂ) ^ 2) = (((Fintype.card α : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
  rw [hre]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  -- termwise bound for nontrivial characters
  have hterm : ∀ ψ : AddChar α ℂ, ψ ≠ 0 → -K * ‖fhat g ψ‖ ^ 2 ≤ (ψ a * fhat g ψ ^ 3).re := by
    intro ψ hψ
    by_cases h2 : ψ + ψ = 0
    · -- quadratic character: everything is real
      have hfim : (fhat g ψ).im = 0 := by
        unfold fhat
        rw [Complex.div_natCast_im, Complex.im_sum]
        simp [Complex.mul_im, quad_im h2]
      have hai : (ψ a).im = 0 := quad_im h2 a
      have hsq : ψ a * ψ a = 1 := by rw [← AddChar.add_apply, h2, AddChar.zero_apply]
      set t := ψ a * fhat g ψ with ht
      have htim : t.im = 0 := by rw [ht, Complex.mul_im, hai, hfim]; ring
      have hcube : ψ a * fhat g ψ ^ 3 = t ^ 3 := by
        rw [ht, mul_pow, pow_three (ψ a), ← mul_assoc, hsq, one_mul]
      have htr : t = (t.re : ℂ) := Complex.ext rfl (by simp [htim])
      have hnorm : ‖fhat g ψ‖ ^ 2 = t.re ^ 2 := by
        have : ‖t‖ = ‖fhat g ψ‖ := by rw [ht, norm_mul, norm_apply, one_mul]
        rw [← this, htr, Complex.norm_real, Real.norm_eq_abs, sq_abs]; simp
      rw [hcube, htr, ← Complex.ofReal_pow, Complex.ofReal_re, hnorm]
      have hlo : -K ≤ t.re := by have := hquad ψ hψ h2; rw [← ht] at this; linarith
      rcases le_total 0 t.re with h | h
      · have : 0 ≤ t.re ^ 3 := by positivity
        nlinarith [sq_nonneg t.re]
      · nlinarith [sq_nonneg t.re]
    · -- character of order ≥ 3
      have hb := norm_fhat_le g hg0 hg1 ψ h2
      have h1 : -‖ψ a * fhat g ψ ^ 3‖ ≤ (ψ a * fhat g ψ ^ 3).re := by
        have := Complex.abs_re_le_norm (ψ a * fhat g ψ ^ 3); linarith [neg_abs_le (ψ a * fhat g ψ ^ 3).re]
      rw [norm_mul, norm_apply, one_mul, norm_pow] at h1
      have h3 : ‖fhat g ψ‖ ^ 3 ≤ K * ‖fhat g ψ‖ ^ 2 := by
        rw [pow_succ]; rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hb.trans hK) (by positivity)
      linarith
  -- split off the trivial character
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : AddChar α ℂ))]
  rw [AddChar.zero_apply, one_mul, fhat_zero g δ hmean]
  have hδ3 : ((δ : ℂ) ^ 3).re = δ ^ 3 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hδ3]
  have hsum : -K * ∑ ψ ∈ univ.erase (0 : AddChar α ℂ), ‖fhat g ψ‖ ^ 2 ≤
      ∑ ψ ∈ univ.erase (0 : AddChar α ℂ), (ψ a * fhat g ψ ^ 3).re := by
    rw [mul_sum]
    exact sum_le_sum fun ψ hψ => hterm ψ (ne_of_mem_erase hψ)
  have hpars := parseval g
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : AddChar α ℂ)), fhat_zero g δ hmean,
    Complex.norm_real, Real.norm_eq_abs, sq_abs] at hpars
  have hg2 : ∑ x, g x ^ 2 ≤ δ * Fintype.card α := by
    rw [← hmean]; exact sum_le_sum fun x _ => by nlinarith [hg0 x, hg1 x]
  have hrest : ∑ ψ ∈ univ.erase (0 : AddChar α ℂ), ‖fhat g ψ‖ ^ 2 ≤ δ - δ ^ 2 := by
    have : (∑ x, g x ^ 2) / Fintype.card α ≤ δ := by rw [div_le_iff₀ hN]; exact hg2
    linarith
  nlinarith [hsum, hrest, hK0]


/-! ### From index-two subgroups to quadratic characters -/

section Bridge

open scoped Classical

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- The kernel of a quadratic character, as a subgroup of `G`. -/
def qker (ψ : AddChar (Additive G) ℂ) (h2 : ψ + ψ = 0) : Subgroup G where
  carrier := {x | ψ (Additive.ofMul x) = 1}
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [ofMul_mul, AddChar.map_add_eq_mul, hx, hy, one_mul]
  one_mem' := by simp
  inv_mem' := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [ofMul_inv, AddChar.map_neg_eq_inv, hx, inv_one]

lemma mem_qker {ψ : AddChar (Additive G) ℂ} {h2 : ψ + ψ = 0} {x : G} :
    x ∈ qker ψ h2 ↔ ψ (Additive.ofMul x) = 1 := Iff.rfl

lemma qker_index {ψ : AddChar (Additive G) ℂ} (h2 : ψ + ψ = 0) (hψ : ψ ≠ 0) :
    (qker ψ h2).index = 2 := by
  obtain ⟨c, hc⟩ : ∃ c : Additive G, ψ c ≠ 1 := by
    by_contra h; push Not at h; apply hψ; ext x; rw [h x, AddChar.zero_apply]
  have hc' : ψ c = -1 := (quad_values h2 c).resolve_left hc
  rw [Subgroup.index_eq_two_iff]
  refine ⟨Additive.toMul c, fun b => ?_⟩
  rw [mem_qker, mem_qker, ofMul_mul, ofMul_toMul, AddChar.map_add_eq_mul, hc']
  rcases quad_values h2 (Additive.ofMul b) with h | h <;> rw [h] <;> norm_num

/-- **Bridge.** The index-two-subgroup condition with `a = 1` gives the quadratic-character
hypothesis of `triple_lower`. -/
theorem quad_hyp_of_subgroups (g : G → ℝ) (δ η : ℝ)
    (hmean : ∑ x, g x = δ * Fintype.card G)
    (hA4 : ∀ H : Subgroup G, H.index = 2 →
      η / 2 * Fintype.card G ≤ ∑ x ∈ univ.filter (· ∈ H), g x) :
    ∀ ψ : AddChar (Additive G) ℂ, ψ ≠ 0 → ψ + ψ = 0 →
      η - δ ≤ (ψ 0 * fhat (fun x => g (Additive.toMul x)) ψ).re := by
  intro ψ hψ h2
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hNa : Fintype.card (Additive G) = Fintype.card G := Fintype.card_congr Additive.toMul
  have hH := hA4 (qker ψ h2) (qker_index h2 hψ)
  rw [AddChar.map_zero_eq_one, one_mul]
  unfold fhat
  rw [Complex.div_natCast_re, Complex.re_sum, hNa, le_div_iff₀ hN]
  -- real part of each term: `g x * ψ(-x) = ± g x`
  have hterm : ∀ x : Additive G, ((g (Additive.toMul x) : ℂ) * ψ (-x)).re =
      if Additive.toMul x ∈ qker ψ h2 then g (Additive.toMul x) else -g (Additive.toMul x) := by
    intro x
    have hneg : ψ (-x) = ψ x := by
      rw [AddChar.map_neg_eq_inv]
      rcases quad_values h2 x with h | h <;> rw [h] <;> norm_num
    rw [hneg, mem_qker, ofMul_toMul]
    rcases quad_values h2 x with h | h
    · rw [if_pos h, h]; simp
    · rw [if_neg (by rw [h]; norm_num), h]; simp
  simp_rw [hterm]
  have hsplit : (∑ x : Additive G, if Additive.toMul x ∈ qker ψ h2 then g (Additive.toMul x)
      else -g (Additive.toMul x)) = 2 * (∑ x ∈ univ.filter (· ∈ qker ψ h2), g x) - ∑ x, g x := by
    have e : (∑ x : Additive G, if Additive.toMul x ∈ qker ψ h2 then g (Additive.toMul x)
        else -g (Additive.toMul x)) = ∑ x : G, if x ∈ qker ψ h2 then g x else -g x :=
      Fintype.sum_equiv Additive.toMul _ _ (fun _ => rfl)
    rw [e, sum_ite, sum_neg_distrib]
    have := sum_filter_add_sum_filter_not (univ : Finset G) (· ∈ qker ψ h2) g
    linarith
  rw [hsplit, hmean]
  nlinarith [hH]

end Bridge

end TripleConv

open Finset in
theorem OMA.solution : OMA.R_Erdos694_erdos_694_R1_H2_R1_H2_R1.H4 := by
  intro G _ _ _ g δ η hg0 hg1 hmean hK hA4
  classical
  have hcard : Fintype.card (Additive G) = Fintype.card G := Fintype.card_congr Additive.toMul
  have hmean' : ∑ x : Additive G, g (Additive.toMul x) = δ * Fintype.card (Additive G) := by
    rw [hcard, ← hmean]; exact Fintype.sum_equiv Additive.toMul _ _ (fun _ => rfl)
  have hA4' : ∀ H : Subgroup G, H.index = 2 →
      η / 2 * Fintype.card G ≤ ∑ x ∈ univ.filter (· ∈ H), g x := by
    intro H hH
    have := hA4 H hH
    rw [sum_filter]
    convert this using 1
  have hq := TripleConv.quad_hyp_of_subgroups g δ η hmean hA4'
  have key := TripleConv.triple_lower (fun x : Additive G => g (Additive.toMul x))
    (fun x => hg0 _) (fun x => hg1 _) 0 δ η hmean' (by unfold TripleConv.a0; linarith) hq
  rw [hcard] at key
  have e : (∑ x : Additive G, ∑ y : Additive G,
      g (Additive.toMul x) * g (Additive.toMul y) * g (Additive.toMul (0 - x - y))) =
      ∑ b₁ : G, ∑ b₂ : G, g b₁ * g b₂ * g (b₁ * b₂)⁻¹ := by
    refine Fintype.sum_equiv Additive.toMul _ _ (fun x => ?_)
    refine Fintype.sum_equiv Additive.toMul _ _ (fun y => ?_)
    congr 2
    rw [sub_sub, zero_sub, toMul_neg, toMul_add]
  rw [e] at key
  exact key
