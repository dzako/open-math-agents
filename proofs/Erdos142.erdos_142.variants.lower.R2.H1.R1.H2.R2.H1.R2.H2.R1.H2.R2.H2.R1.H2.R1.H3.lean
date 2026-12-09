import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R1_H2_R1

/-!
# Proof of Unconditional Gowers U^3 Parseval and Bilinear Energy Conjunction (`R2.H1...R1.H3`)

For any `p ≥ 1` and any real-valued function `f : ZMod p → ℝ` with `|f x| ≤ 1`, there exists
`ξ : ZMod p → ZMod p` such that the Gowers `U^3` sum is bounded by `p` times the derivative
Fourier-bias sum `∑ h, |∑ x, f x * f (x + h) * e(x ξ h / p)|^2`, and the fourth power of that
Fourier-bias sum is bounded by `p ^ 9` times the additive energy of `ξ`.
-/

open Finset

namespace OMA.P_GowersU3_H3

noncomputable def chi (q : ℕ) (t : ZMod q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (q : ℂ))

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg z)]

private lemma chi_zero (q : ℕ) : chi q 0 = 1 := by
  simp [chi]

private lemma chi_add (q : ℕ) [NeZero q] (a b : ZMod q) :
    chi q (a + b) = chi q a * chi q b := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let m : ℕ := (a.val + b.val) / q
  have hnat : (a + b).val + q * m = a.val + b.val := by
    rw [ZMod.val_add]
    exact Nat.mod_add_div (a.val + b.val) q
  have hC : (((a + b).val : ℕ) : ℂ) + (q : ℂ) * (m : ℂ) =
      ((a.val : ℕ) : ℂ) + ((b.val : ℕ) : ℂ) := by
    exact_mod_cast hnat
  have harg :
      2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (q : ℂ) =
      2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ) +
      2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (q : ℂ) +
      ((-(m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    apply mul_right_cancel₀ hq
    rw [div_mul_cancel₀ _ hq, add_mul, add_mul, div_mul_cancel₀ _ hq, div_mul_cancel₀ _ hq]
    push_cast
    linear_combination 2 * Real.pi * Complex.I * hC
  rw [chi, chi, chi, harg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
    mul_one]

private lemma norm_chi (q : ℕ) [NeZero q] (a : ZMod q) : ‖chi q a‖ = 1 := by
  have heq : 2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ) =
      (((2 * Real.pi * (a.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [chi, heq, Complex.norm_exp_ofReal_mul_I]

private lemma star_chi (q : ℕ) [NeZero q] (a : ZMod q) : star (chi q a) = chi q (-a) := by
  have h1 : chi q a * star (chi q a) = 1 := by
    rw [mul_star_eq_norm_sq, norm_chi, one_pow, Complex.ofReal_one]
  have h2 : chi q a * chi q (-a) = 1 := by
    rw [← chi_add, add_neg_cancel, chi_zero]
  have hne : chi q a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma chi_ne_one (q : ℕ) [NeZero q] {c : ZMod q} (hc : c ≠ 0) : chi q c ≠ 1 := by
  intro h1
  rw [chi, Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hmul : ((c.val : ℕ) : ℂ) * (2 * Real.pi * Complex.I) =
      ((n : ℂ) * (q : ℂ)) * (2 * Real.pi * Complex.I) := by
    have h2 : 2 * Real.pi * Complex.I * ((c.val : ℕ) : ℂ) =
        (n : ℂ) * (2 * Real.pi * Complex.I) * (q : ℂ) := by
      have := congrArg (· * (q : ℂ)) hn
      simpa [div_mul_cancel₀ _ hqC] using this
    linear_combination h2
  have heqC : ((c.val : ℕ) : ℂ) = (n : ℂ) * (q : ℂ) := mul_right_cancel₀ hpi hmul
  have heqR : (c.val : ℝ) = (n : ℝ) * (q : ℝ) := by
    apply Complex.ofReal_injective
    push_cast
    exact heqC
  have hcpos : 0 < c.val := Nat.pos_of_ne_zero (fun h => hc ((ZMod.val_eq_zero c).mp h))
  have hclt : c.val < q := ZMod.val_lt c
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hnpos : (0 : ℝ) < (n : ℝ) := by nlinarith [show (0 : ℝ) < (c.val : ℝ) by exact_mod_cast hcpos]
  have hnlt : (n : ℝ) < 1 := by nlinarith [show (c.val : ℝ) < (q : ℝ) by exact_mod_cast hclt]
  have hn1 : 0 < n := by exact_mod_cast hnpos
  have hn2 : n < 1 := by exact_mod_cast hnlt
  omega

private lemma sum_chi_mul (q : ℕ) [NeZero q] (c : ZMod q) :
    ∑ x : ZMod q, chi q (x * c) = if c = 0 then (q : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp [chi_zero, ZMod.card]
  · simp only [hc, ite_false]
    have hshift : (∑ x : ZMod q, chi q (x * c)) = ∑ x : ZMod q, chi q ((x + 1) * c) :=
      (Equiv.sum_comp (Equiv.addRight (1 : ZMod q)) (fun x : ZMod q => chi q (x * c))).symm
    have hfactor : (∑ x : ZMod q, chi q ((x + 1) * c)) =
        (∑ x : ZMod q, chi q (x * c)) * chi q c := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [add_mul, one_mul, chi_add]
    have hzero : (∑ x : ZMod q, chi q (x * c)) * (chi q c - 1) = 0 := by
      linear_combination -(hshift.trans hfactor)
    rcases mul_eq_zero.mp hzero with h | h
    · exact h
    · exact False.elim (chi_ne_one q hc (sub_eq_zero.mp h))

noncomputable def hat (q : ℕ) [NeZero q] (g : ZMod q → ℝ) (r : ZMod q) : ℂ :=
  ∑ x : ZMod q, (g x : ℂ) * chi q (x * r)

private lemma norm_hat_sq_expand (q : ℕ) [NeZero q] (g : ZMod q → ℝ) (r : ZMod q) :
    ((‖hat q g r‖ ^ 2 : ℝ) : ℂ) =
      ∑ x : ZMod q, ∑ y : ZMod q, (g x : ℂ) * (g y : ℂ) * chi q (r * (x - y)) := by
  rw [← mul_star_eq_norm_sq, hat, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_chi]
  have harg : x * r + -(y * r) = r * (x - y) := by ring
  rw [← harg, chi_add]
  ring

private lemma parseval_sq (q : ℕ) [NeZero q] (g : ZMod q → ℝ) :
    ∑ r : ZMod q, ‖hat q g r‖ ^ 2 = (q : ℝ) * ∑ x : ZMod q, g x ^ 2 := by
  have hC : ((∑ r : ZMod q, ‖hat q g r‖ ^ 2 : ℝ) : ℂ) =
      (((q : ℝ) * ∑ x : ZMod q, g x ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [norm_hat_sq_expand]
    rw [Finset.sum_comm]
    calc
      ∑ x : ZMod q, ∑ r : ZMod q, ∑ y : ZMod q, (g x : ℂ) * (g y : ℂ) * chi q (r * (x - y))
          = ∑ x : ZMod q, ∑ y : ZMod q, ∑ r : ZMod q,
              (g x : ℂ) * (g y : ℂ) * chi q (r * (x - y)) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x : ZMod q, ∑ y : ZMod q,
            (g x : ℂ) * (g y : ℂ) * (if x - y = 0 then (q : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.mul_sum, sum_chi_mul]
      _ = ∑ x : ZMod q, (q : ℂ) * (g x : ℂ) ^ 2 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have hcond : ∀ y : ZMod q, (x - y = 0) ↔ (y = x) := fun y => by
              rw [sub_eq_zero, eq_comm]
            simp_rw [hcond]
            simp
            ring
      _ = (q : ℂ) * ∑ x : ZMod q, (g x : ℂ) ^ 2 := by rw [← Finset.mul_sum]
      _ = (((q : ℝ) * ∑ x : ZMod q, g x ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  exact Complex.ofReal_injective hC

private lemma parseval_fourth (q : ℕ) [NeZero q] (g : ZMod q → ℝ) :
    ∑ r : ZMod q, ‖hat q g r‖ ^ 4 =
      (q : ℝ) * ∑ x : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
        g x * g (x + h₂) * g (x + h₃) * g (x + h₂ + h₃) := by
  have hC : ((∑ r : ZMod q, ‖hat q g r‖ ^ 4 : ℝ) : ℂ) =
      (((q : ℝ) * ∑ x : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
        g x * g (x + h₂) * g (x + h₃) * g (x + h₂ + h₃) : ℝ) : ℂ) := by
    have h4 (r : ZMod q) : ((‖hat q g r‖ ^ 4 : ℝ) : ℂ) =
        ((‖hat q g r‖ ^ 2 : ℝ) : ℂ) * ((‖hat q g r‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [Complex.ofReal_sum]
    simp_rw [h4, norm_hat_sq_expand]
    have hexp (r : ZMod q) :
        (∑ x : ZMod q, ∑ y : ZMod q, (g x : ℂ) * (g y : ℂ) * chi q (r * (x - y))) *
        (∑ z : ZMod q, ∑ w : ZMod q, (g z : ℂ) * (g w : ℂ) * chi q (r * (z - w))) =
        ∑ x : ZMod q, ∑ y : ZMod q, ∑ z : ZMod q, ∑ w : ZMod q,
          (g x : ℂ) * (g y : ℂ) * (g z : ℂ) * (g w : ℂ) * chi q (r * (x - y + z - w)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      have harg : r * (x - y) + r * (z - w) = r * (x - y + z - w) := by ring
      rw [← harg, chi_add]
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    calc
      ∑ x : ZMod q, ∑ r : ZMod q, ∑ y : ZMod q, ∑ z : ZMod q, ∑ w : ZMod q,
          (g x : ℂ) * (g y : ℂ) * (g z : ℂ) * (g w : ℂ) * chi q (r * (x - y + z - w))
          = ∑ x : ZMod q, ∑ y : ZMod q, ∑ z : ZMod q, ∑ w : ZMod q,
              (g x : ℂ) * (g y : ℂ) * (g z : ℂ) * (g w : ℂ) *
                (∑ r : ZMod q, chi q (r * (x - y + z - w))) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => by rw [← Finset.mul_sum]
      _ = ∑ x : ZMod q, ∑ y : ZMod q, ∑ z : ZMod q,
            (q : ℂ) * ((g x : ℂ) * (g y : ℂ) * (g z : ℂ) * (g (x - y + z) : ℂ)) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
              Finset.sum_congr rfl fun z _ => ?_
            have hcond : ∀ w : ZMod q, (x - y + z - w = 0) ↔ (w = x - y + z) := fun w => by
              constructor <;> intro h <;> linear_combination -h
            simp_rw [sum_chi_mul, hcond]
            simp
            ring
      _ = (q : ℂ) * ∑ y : ZMod q, ∑ x : ZMod q, ∑ z : ZMod q,
            (g x : ℂ) * (g y : ℂ) * (g z : ℂ) * (g (x - y + z) : ℂ) := by
            simp_rw [← Finset.mul_sum]
            rw [Finset.sum_comm]
      _ = (q : ℂ) * ∑ y : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
            (g y : ℂ) * (g (y + h₂) : ℂ) * (g (y + h₃) : ℂ) * (g (y + h₂ + h₃) : ℂ) := by
            congr 1
            refine Finset.sum_congr rfl fun y _ => ?_
            symm
            refine Fintype.sum_equiv (Equiv.addLeft y) _ _ fun h₂ => ?_
            refine Fintype.sum_equiv (Equiv.addLeft y) _ _ fun h₃ => ?_
            change (g y : ℂ) * (g (y + h₂) : ℂ) * (g (y + h₃) : ℂ) * (g (y + h₂ + h₃) : ℂ) =
              (g (y + h₂) : ℂ) * (g y : ℂ) * (g (y + h₃) : ℂ) * (g (y + h₂ - y + (y + h₃)) : ℂ)
            have heq : y + h₂ - y + (y + h₃) = y + h₂ + h₃ := by ring
            rw [heq]
            ring
      _ = (((q : ℝ) * ∑ x : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
            g x * g (x + h₂) * g (x + h₃) * g (x + h₂ + h₃) : ℝ) : ℂ) := by
            push_cast
            rfl
  exact Complex.ofReal_injective hC

private lemma pointwise_bound (q : ℕ) [NeZero q] (g : ZMod q → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ r₀ : ZMod q,
      (∑ x : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
        g x * g (x + h₂) * g (x + h₃) * g (x + h₂ + h₃)) ≤
      (q : ℝ) * ‖hat q g r₀‖ ^ 2 := by
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod q))
    (fun r => ‖hat q g r‖ ^ 2) Finset.univ_nonempty
  refine ⟨r₀, ?_⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hsq_le : ∑ x : ZMod q, g x ^ 2 ≤ (q : ℝ) := by
    calc
      ∑ x : ZMod q, g x ^ 2 ≤ ∑ _x : ZMod q, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hx := abs_le.mp (hg x)
        nlinarith
      _ = (q : ℝ) := by simp [ZMod.card]
  have h4_le : ∑ r : ZMod q, ‖hat q g r‖ ^ 4 ≤ ‖hat q g r₀‖ ^ 2 * ∑ r : ZMod q, ‖hat q g r‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hmax : ‖hat q g r‖ ^ 2 ≤ ‖hat q g r₀‖ ^ 2 := hr₀ r (Finset.mem_univ r)
    have hnn : 0 ≤ ‖hat q g r‖ ^ 2 := sq_nonneg _
    have hrew : ‖hat q g r‖ ^ 4 = ‖hat q g r‖ ^ 2 * ‖hat q g r‖ ^ 2 := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hmax hnn
  have hkey : (q : ℝ) * ∑ x : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
      g x * g (x + h₂) * g (x + h₃) * g (x + h₂ + h₃) ≤ (q : ℝ) * ((q : ℝ) * ‖hat q g r₀‖ ^ 2) := by
    calc
      (q : ℝ) * ∑ x : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
          g x * g (x + h₂) * g (x + h₃) * g (x + h₂ + h₃)
          = ∑ r : ZMod q, ‖hat q g r‖ ^ 4 := (parseval_fourth q g).symm
      _ ≤ ‖hat q g r₀‖ ^ 2 * ∑ r : ZMod q, ‖hat q g r‖ ^ 2 := h4_le
      _ = ‖hat q g r₀‖ ^ 2 * ((q : ℝ) * ∑ x : ZMod q, g x ^ 2) := by rw [parseval_sq]
      _ ≤ ‖hat q g r₀‖ ^ 2 * ((q : ℝ) * (q : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_le hqpos.le) (sq_nonneg _)
      _ = (q : ℝ) * ((q : ℝ) * ‖hat q g r₀‖ ^ 2) := by ring
  exact le_of_mul_le_mul_left hkey hqpos

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa using h

private lemma sq_sum_prod_le {q : ℕ} [NeZero q] (a : ZMod q → ZMod q → ℝ) :
    (∑ i : ZMod q, ∑ j : ZMod q, a i j) ^ 2 ≤
      (q : ℝ) ^ 2 * ∑ i : ZMod q, ∑ j : ZMod q, a i j ^ 2 := by
  have h1 : (∑ p : ZMod q × ZMod q, a p.1 p.2) ^ 2 ≤
      ((Finset.univ : Finset (ZMod q × ZMod q)).card : ℝ) *
        ∑ p : ZMod q × ZMod q, a p.1 p.2 ^ 2 :=
    sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (ZMod q × ZMod q))
      (fun p : ZMod q × ZMod q => a p.1 p.2)
  have hcard : ((Finset.univ : Finset (ZMod q × ZMod q)).card : ℝ) = (q : ℝ) ^ 2 := by
    simp [ZMod.card, sq]
  rw [hcard, Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
  exact h1

private lemma slice_energy_bound (q : ℕ) [NeZero q] (g : ZMod q → ℝ) (φ : ZMod q → ZMod q)
    (hg : ∀ x, |g x| ≤ 1) :
    (∑ h : ZMod q, ‖∑ x : ZMod q, ((g x * g (x + h) : ℝ) : ℂ) * chi q (x * φ h)‖ ^ 2) ^ 4 ≤
      (q : ℝ) ^ 9 *
        ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            φ r.1 + φ r.2.1 = φ r.2.2.1 + φ r.2.2.2)).card : ℕ) : ℝ) := by
  classical
  set T : ℝ := ∑ h : ZMod q, ‖∑ x : ZMod q, ((g x * g (x + h) : ℝ) : ℂ) * chi q (x * φ h)‖ ^ 2
  have hTnn : 0 ≤ T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let F : ZMod q → ZMod q → ℝ := fun k y => g y * g (y + k)
  have hF : ∀ k y, |F k y| ≤ 1 := fun k y => by
    dsimp only [F]
    rw [abs_mul]
    exact mul_le_one₀ (hg y) (abs_nonneg _) (hg (y + k))
  have hT_eq : (T : ℂ) = ∑ k : ZMod q, ∑ y : ZMod q,
      (F k y : ℂ) * (∑ h : ZMod q, (F k (y + h) : ℂ) * chi q (k * φ h)) := by
    have hterm (h : ZMod q) :
        ((‖∑ x : ZMod q, ((g x * g (x + h) : ℝ) : ℂ) * chi q (x * φ h)‖ ^ 2 : ℝ) : ℂ) =
        ∑ y : ZMod q, ∑ k : ZMod q, (F k y : ℂ) * ((F k (y + h) : ℂ) * chi q (k * φ h)) := by
      rw [← mul_star_eq_norm_sq, star_sum, Finset.sum_mul]
      have hexp :
          (∑ x : ZMod q, ((g x * g (x + h) : ℝ) : ℂ) * chi q (x * φ h) *
            ∑ y : ZMod q, star (((g y * g (y + h) : ℝ) : ℂ) * chi q (y * φ h))) =
          ∑ y : ZMod q, ∑ x : ZMod q,
            ((g x * g (x + h) : ℝ) : ℂ) * ((g y * g (y + h) : ℝ) : ℂ) *
              chi q ((x - y) * φ h) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
        rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_chi]
        have harg : x * φ h + -(y * φ h) = (x - y) * φ h := by ring
        rw [← harg, chi_add]
        ring
      rw [hexp]
      refine Finset.sum_congr rfl fun y _ => ?_
      refine (Fintype.sum_equiv (Equiv.addLeft y) _ _ fun k => ?_).symm
      change (F k y : ℂ) * ((F k (y + h) : ℂ) * chi q (k * φ h)) =
        ((g (y + k) * g (y + k + h) : ℝ) : ℂ) * ((g y * g (y + h) : ℝ) : ℂ) *
          chi q (((y + k) - y) * φ h)
      have hcomm : y + k + h = y + h + k := by ring
      have hsub : (y + k) - y = k := by ring
      dsimp only [F]
      rw [hcomm, hsub]
      push_cast
      ring
    rw [Complex.ofReal_sum]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    calc
      ∑ y : ZMod q, ∑ h : ZMod q, ∑ k : ZMod q,
          (F k y : ℂ) * ((F k (y + h) : ℂ) * chi q (k * φ h))
          = ∑ y : ZMod q, ∑ k : ZMod q, ∑ h : ZMod q,
              (F k y : ℂ) * ((F k (y + h) : ℂ) * chi q (k * φ h)) :=
            Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ k : ZMod q, ∑ y : ZMod q, ∑ h : ZMod q,
            (F k y : ℂ) * ((F k (y + h) : ℂ) * chi q (k * φ h)) := Finset.sum_comm
      _ = ∑ k : ZMod q, ∑ y : ZMod q,
            (F k y : ℂ) * ∑ h : ZMod q, (F k (y + h) : ℂ) * chi q (k * φ h) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.mul_sum]
  have hT_le_sum : T ≤ ∑ k : ZMod q, ∑ y : ZMod q,
      ‖∑ h : ZMod q, (F k (y + h) : ℂ) * chi q (k * φ h)‖ := by
    have hnorm : T = ‖(T : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hTnn]
    rw [hnorm, hT_eq]
    calc
      ‖∑ k : ZMod q, ∑ y : ZMod q,
          (F k y : ℂ) * ∑ h : ZMod q, (F k (y + h) : ℂ) * chi q (k * φ h)‖
          ≤ ∑ k : ZMod q, ‖∑ y : ZMod q,
              (F k y : ℂ) * ∑ h : ZMod q, (F k (y + h) : ℂ) * chi q (k * φ h)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ k : ZMod q, ∑ y : ZMod q,
            ‖(F k y : ℂ) * ∑ h : ZMod q, (F k (y + h) : ℂ) * chi q (k * φ h)‖ :=
            Finset.sum_le_sum fun k _ => norm_sum_le _ _
      _ ≤ ∑ k : ZMod q, ∑ y : ZMod q,
            ‖∑ h : ZMod q, (F k (y + h) : ℂ) * chi q (k * φ h)‖ := by
            refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun y _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            calc
              |F k y| * ‖∑ h : ZMod q, (F k (y + h) : ℂ) * chi q (k * φ h)‖
                  ≤ 1 * ‖∑ h : ZMod q, (F k (y + h) : ℂ) * chi q (k * φ h)‖ :=
                    mul_le_mul_of_nonneg_right (hF k y) (norm_nonneg _)
              _ = ‖∑ h : ZMod q, (F k (y + h) : ℂ) * chi q (k * φ h)‖ := one_mul _
  have hT2_cs : T ^ 2 ≤ (q : ℝ) ^ 2 * ∑ k : ZMod q, ∑ y : ZMod q,
      ‖∑ h : ZMod q, (F k (y + h) : ℂ) * chi q (k * φ h)‖ ^ 2 := by
    calc
      T ^ 2 ≤ (∑ k : ZMod q, ∑ y : ZMod q,
          ‖∑ h : ZMod q, (F k (y + h) : ℂ) * chi q (k * φ h)‖) ^ 2 :=
            pow_le_pow_left₀ hTnn hT_le_sum 2
      _ ≤ (q : ℝ) ^ 2 * ∑ k : ZMod q, ∑ y : ZMod q,
            ‖∑ h : ZMod q, (F k (y + h) : ℂ) * chi q (k * φ h)‖ ^ 2 :=
            sq_sum_prod_le _
  have hinner_le (k : ZMod q) :
      (∑ y : ZMod q, ‖∑ h : ZMod q, (F k (y + h) : ℂ) * chi q (k * φ h)‖ ^ 2) ≤
      (q : ℝ) * ∑ d : ZMod q, ‖∑ h : ZMod q, chi q (k * (φ h - φ (h + d)))‖ := by
    set S_k : ℝ := ∑ y : ZMod q, ‖∑ h : ZMod q, (F k (y + h) : ℂ) * chi q (k * φ h)‖ ^ 2
    have hSknn : 0 ≤ S_k := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hSk_eq : (S_k : ℂ) = ∑ d : ZMod q,
        ((∑ z : ZMod q, F k z * F k (z + d) : ℝ) : ℂ) *
          (∑ h : ZMod q, chi q (k * (φ h - φ (h + d)))) := by
      have hy (y : ZMod q) :
          ((‖∑ h : ZMod q, (F k (y + h) : ℂ) * chi q (k * φ h)‖ ^ 2 : ℝ) : ℂ) =
          ∑ h : ZMod q, ∑ d : ZMod q,
            (F k (y + h) : ℂ) * (F k (y + h + d) : ℂ) * chi q (k * (φ h - φ (h + d))) := by
        rw [← mul_star_eq_norm_sq, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.mul_sum]
        refine (Fintype.sum_equiv (Equiv.addLeft h) _ _ fun d => ?_).symm
        change (F k (y + h) : ℂ) * (F k (y + h + d) : ℂ) * chi q (k * (φ h - φ (h + d))) =
          (F k (y + h) : ℂ) * chi q (k * φ h) *
            star ((F k (y + (h + d)) : ℂ) * chi q (k * φ (h + d)))
        rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_chi]
        have harg : k * φ h + -(k * φ (h + d)) = k * (φ h - φ (h + d)) := by ring
        have harg2 : y + (h + d) = y + h + d := by ring
        rw [harg2, ← harg, chi_add]
        ring
      rw [Complex.ofReal_sum]
      simp_rw [hy]
      rw [Finset.sum_comm]
      calc
        ∑ h : ZMod q, ∑ y : ZMod q, ∑ d : ZMod q,
            (F k (y + h) : ℂ) * (F k (y + h + d) : ℂ) * chi q (k * (φ h - φ (h + d)))
            = ∑ h : ZMod q, ∑ d : ZMod q, ∑ y : ZMod q,
                (F k (y + h) : ℂ) * (F k (y + h + d) : ℂ) * chi q (k * (φ h - φ (h + d))) :=
              Finset.sum_congr rfl fun h _ => Finset.sum_comm
        _ = ∑ h : ZMod q, ∑ d : ZMod q, ∑ z : ZMod q,
              (F k z : ℂ) * (F k (z + d) : ℂ) * chi q (k * (φ h - φ (h + d))) := by
              refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun d _ => ?_
              exact Fintype.sum_equiv (Equiv.addRight h) _ _ fun _ => rfl
        _ = ∑ d : ZMod q, ∑ h : ZMod q,
              ((∑ z : ZMod q, F k z * F k (z + d) : ℝ) : ℂ) * chi q (k * (φ h - φ (h + d))) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun h _ => ?_
              rw [← Finset.sum_mul]
              push_cast
              rfl
        _ = ∑ d : ZMod q, ((∑ z : ZMod q, F k z * F k (z + d) : ℝ) : ℂ) *
              ∑ h : ZMod q, chi q (k * (φ h - φ (h + d))) := by
              refine Finset.sum_congr rfl fun d _ => by rw [← Finset.mul_sum]
    have hnorm : S_k = ‖(S_k : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hSknn]
    rw [hnorm, hSk_eq, Finset.mul_sum]
    calc
      ‖∑ d : ZMod q, ((∑ z : ZMod q, F k z * F k (z + d) : ℝ) : ℂ) *
          ∑ h : ZMod q, chi q (k * (φ h - φ (h + d)))‖
          ≤ ∑ d : ZMod q, ‖((∑ z : ZMod q, F k z * F k (z + d) : ℝ) : ℂ) *
              ∑ h : ZMod q, chi q (k * (φ h - φ (h + d)))‖ := norm_sum_le _ _
      _ ≤ ∑ d : ZMod q, (q : ℝ) * ‖∑ h : ZMod q, chi q (k * (φ h - φ (h + d)))‖ := by
            refine Finset.sum_le_sum fun d _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hW : |∑ z : ZMod q, F k z * F k (z + d)| ≤ (q : ℝ) := by
              calc
                |∑ z : ZMod q, F k z * F k (z + d)|
                    ≤ ∑ z : ZMod q, |F k z * F k (z + d)| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _z : ZMod q, (1 : ℝ) := by
                      refine Finset.sum_le_sum fun z _ => ?_
                      rw [abs_mul]
                      exact mul_le_one₀ (hF k z) (abs_nonneg _) (hF k (z + d))
                _ = (q : ℝ) := by simp [ZMod.card]
            exact mul_le_mul_of_nonneg_right hW (norm_nonneg _)
  have hT2_le : T ^ 2 ≤ (q : ℝ) ^ 3 * ∑ k : ZMod q, ∑ d : ZMod q,
      ‖∑ h : ZMod q, chi q (k * (φ h - φ (h + d)))‖ := by
    calc
      T ^ 2 ≤ (q : ℝ) ^ 2 * ∑ k : ZMod q, ∑ y : ZMod q,
          ‖∑ h : ZMod q, (F k (y + h) : ℂ) * chi q (k * φ h)‖ ^ 2 := hT2_cs
      _ ≤ (q : ℝ) ^ 2 * ∑ k : ZMod q, ((q : ℝ) * ∑ d : ZMod q,
            ‖∑ h : ZMod q, chi q (k * (φ h - φ (h + d)))‖) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hinner_le k) (sq_nonneg _)
      _ = (q : ℝ) ^ 3 * ∑ k : ZMod q, ∑ d : ZMod q,
            ‖∑ h : ZMod q, chi q (k * (φ h - φ (h + d)))‖ := by
            rw [← Finset.mul_sum]
            ring
  have hT4_cs : T ^ 4 ≤ (q : ℝ) ^ 8 * ∑ k : ZMod q, ∑ d : ZMod q,
      ‖∑ h : ZMod q, chi q (k * (φ h - φ (h + d)))‖ ^ 2 := by
    have hsq : T ^ 4 = (T ^ 2) ^ 2 := by ring
    rw [hsq]
    calc
      (T ^ 2) ^ 2 ≤ ((q : ℝ) ^ 3 * ∑ k : ZMod q, ∑ d : ZMod q,
          ‖∑ h : ZMod q, chi q (k * (φ h - φ (h + d)))‖) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg T) hT2_le 2
      _ = (q : ℝ) ^ 6 * (∑ k : ZMod q, ∑ d : ZMod q,
            ‖∑ h : ZMod q, chi q (k * (φ h - φ (h + d)))‖) ^ 2 := by ring
      _ ≤ (q : ℝ) ^ 6 * ((q : ℝ) ^ 2 * ∑ k : ZMod q, ∑ d : ZMod q,
            ‖∑ h : ZMod q, chi q (k * (φ h - φ (h + d)))‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (sq_sum_prod_le _) (by positivity)
      _ = (q : ℝ) ^ 8 * ∑ k : ZMod q, ∑ d : ZMod q,
            ‖∑ h : ZMod q, chi q (k * (φ h - φ (h + d)))‖ ^ 2 := by ring
  have horth :
      (∑ k : ZMod q, ∑ d : ZMod q, ‖∑ h : ZMod q, chi q (k * (φ h - φ (h + d)))‖ ^ 2) =
      (q : ℝ) *
        ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            φ r.1 + φ r.2.1 = φ r.2.2.1 + φ r.2.2.2)).card : ℕ) : ℝ) := by
    have hcard_bij :
        ((Finset.univ : Finset (ZMod q × ZMod q × ZMod q)).filter
          (fun t => φ t.2.1 + φ (t.2.2 + t.1) = φ (t.2.1 + t.1) + φ t.2.2)).card =
        ((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            φ r.1 + φ r.2.1 = φ r.2.2.1 + φ r.2.2.2)).card := by
      refine Finset.card_bij (fun t _ => (t.2.1, t.2.2 + t.1, t.2.1 + t.1, t.2.2)) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact ⟨by ring, ht⟩
      · intro t₁ _ t₂ _ heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨h1, _, h3, h4⟩
        refine Prod.ext ?_ (Prod.ext h1 h4)
        linear_combination h3 - h1
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        refine ⟨(r.2.2.1 - r.1, r.1, r.2.2.2), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 : r.2.2.2 + (r.2.2.1 - r.1) = r.2.1 := by linear_combination -hr.1
          have h2 : r.1 + (r.2.2.1 - r.1) = r.2.2.1 := by ring
          rw [h1, h2]
          exact hr.2
        · refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
          · linear_combination -hr.1
          · ring
    have hC :
        ((∑ k : ZMod q, ∑ d : ZMod q,
            ‖∑ h : ZMod q, chi q (k * (φ h - φ (h + d)))‖ ^ 2 : ℝ) : ℂ) =
        (((q : ℝ) *
          ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q)).filter
            (fun t => φ t.2.1 + φ (t.2.2 + t.1) = φ (t.2.1 + t.1) + φ t.2.2)).card : ℕ) : ℝ) : ℝ) : ℂ) := by
      have hterm (k d : ZMod q) :
          ((‖∑ h : ZMod q, chi q (k * (φ h - φ (h + d)))‖ ^ 2 : ℝ) : ℂ) =
          ∑ a : ZMod q, ∑ b : ZMod q,
            chi q (k * ((φ a + φ (b + d)) - (φ (a + d) + φ b))) := by
        rw [← mul_star_eq_norm_sq, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [star_chi, ← chi_add]
        congr 1
        ring
      rw [Complex.ofReal_sum]
      simp_rw [Complex.ofReal_sum, hterm]
      rw [Finset.sum_comm]
      calc
        ∑ d : ZMod q, ∑ k : ZMod q, ∑ a : ZMod q, ∑ b : ZMod q,
            chi q (k * ((φ a + φ (b + d)) - (φ (a + d) + φ b)))
            = ∑ d : ZMod q, ∑ a : ZMod q, ∑ b : ZMod q,
                ∑ k : ZMod q, chi q (k * ((φ a + φ (b + d)) - (φ (a + d) + φ b))) := by
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ d : ZMod q, ∑ a : ZMod q, ∑ b : ZMod q,
              (if φ a + φ (b + d) = φ (a + d) + φ b then (q : ℂ) else 0) := by
              refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ =>
                Finset.sum_congr rfl fun b _ => ?_
              rw [sum_chi_mul]
              simp only [sub_eq_zero]
        _ = ∑ t : ZMod q × ZMod q × ZMod q,
              (if φ t.2.1 + φ (t.2.2 + t.1) = φ (t.2.1 + t.1) + φ t.2.2 then (q : ℂ) else 0) := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun d _ => by rw [Fintype.sum_prod_type]
        _ = (q : ℂ) *
              (((Finset.univ : Finset (ZMod q × ZMod q × ZMod q)).filter
                (fun t => φ t.2.1 + φ (t.2.2 + t.1) = φ (t.2.1 + t.1) + φ t.2.2)).card : ℂ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ = (((q : ℝ) *
              ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q)).filter
                (fun t => φ t.2.1 + φ (t.2.2 + t.1) = φ (t.2.1 + t.1) + φ t.2.2)).card : ℕ) : ℝ) : ℝ) : ℂ) := by
              push_cast
              rfl
    have hR := Complex.ofReal_injective hC
    rw [hR, hcard_bij]
  rw [horth] at hT4_cs
  calc
    T ^ 4 ≤ (q : ℝ) ^ 8 * ((q : ℝ) *
        ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            φ r.1 + φ r.2.1 = φ r.2.2.1 + φ r.2.2.2)).card : ℕ) : ℝ)) := hT4_cs
    _ = (q : ℝ) ^ 9 *
        ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            φ r.1 + φ r.2.1 = φ r.2.2.1 + φ r.2.2.2)).card : ℕ) : ℝ) := by ring

end OMA.P_GowersU3_H3

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R1_H2_R1.H3 := by
  intro p _ f hf
  have hpoint : ∀ h : ZMod p, ∃ r₀ : ZMod p,
      (∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h) * f (x + h₂) * f (x + h + h₂) *
        f (x + h₃) * f (x + h + h₃) * f (x + h₂ + h₃) * f (x + h + h₂ + h₃)) ≤
      (p : ℝ) *
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          OMA.P_GowersU3_H3.chi p (x * r₀)‖ ^ 2 := by
    intro h
    let g : ZMod p → ℝ := fun x => f x * f (x + h)
    have hg : ∀ x, |g x| ≤ 1 := fun x => by
      dsimp only [g]
      rw [abs_mul]
      exact mul_le_one₀ (hf x) (abs_nonneg _) (hf (x + h))
    obtain ⟨r₀, hr₀⟩ := OMA.P_GowersU3_H3.pointwise_bound p g hg
    refine ⟨r₀, ?_⟩
    have hmatch :
        (∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h) * f (x + h₂) * f (x + h + h₂) *
          f (x + h₃) * f (x + h + h₃) * f (x + h₂ + h₃) * f (x + h + h₂ + h₃)) =
        ∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          g x * g (x + h₂) * g (x + h₃) * g (x + h₂ + h₃) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h₂ _ =>
        Finset.sum_congr rfl fun h₃ _ => ?_
      dsimp only [g]
      have e1 : x + h₂ + h = x + h + h₂ := by ring
      have e2 : x + h₃ + h = x + h + h₃ := by ring
      have e3 : x + h₂ + h₃ + h = x + h + h₂ + h₃ := by ring
      rw [e1, e2, e3]
      ring
    rw [hmatch]
    simpa only [OMA.P_GowersU3_H3.hat, g] using hr₀
  choose ξ hξ using hpoint
  refine ⟨ξ, ?_, ?_⟩
  · rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun h _ => hξ h
  · exact OMA.P_GowersU3_H3.slice_energy_bound p f ξ hf
