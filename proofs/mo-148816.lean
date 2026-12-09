import OMAStatements.S_mo_148816
import Mathlib

open OMA.S_mo_148816

namespace ProofMo148816

noncomputable def l1 {p : ℕ} [NeZero p] (f : ZMod p → ℝ) : ℝ := ∑ x, |f x|

lemma sum_sub_left {p : ℕ} [NeZero p] (f : ZMod p → ℝ) (x : ZMod p) :
    (∑ y : ZMod p, f (x - y)) = ∑ z : ZMod p, f z :=
  Fintype.sum_equiv (Equiv.subLeft x) _ f (fun _ => rfl)

lemma sum_sub_right {p : ℕ} [NeZero p] (f : ZMod p → ℝ) (y : ZMod p) :
    (∑ x : ZMod p, f (x - y)) = ∑ z : ZMod p, f z :=
  Fintype.sum_equiv (Equiv.subRight y) _ f (fun _ => rfl)

lemma l1_conv_le {p : ℕ} [NeZero p] (f g : ZMod p → ℝ) :
    l1 (conv f g) ≤ l1 f * l1 g := by
  calc
    l1 (conv f g)
        = ∑ x : ZMod p, |∑ y : ZMod p, f y * g (x - y)| := rfl
    _ ≤ ∑ x : ZMod p, ∑ y : ZMod p, |f y * g (x - y)| :=
        Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : ZMod p, ∑ y : ZMod p, |f y| * |g (x - y)| := by
        simp only [abs_mul]
    _ = ∑ y : ZMod p, ∑ x : ZMod p, |f y| * |g (x - y)| := Finset.sum_comm
    _ = ∑ y : ZMod p, |f y| * ∑ x : ZMod p, |g (x - y)| := by
        refine Finset.sum_congr rfl fun y _ => by rw [← Finset.mul_sum]
    _ = ∑ y : ZMod p, |f y| * l1 g := by
        refine Finset.sum_congr rfl fun y _ => by rw [sum_sub_right (fun z => |g z|) y]; rfl
    _ = l1 f * l1 g := by rw [← Finset.sum_mul]; rfl

lemma sum_unif {p : ℕ} [NeZero p] : (∑ x : ZMod p, unif p x) = 1 := by
  simp only [unif, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  exact mul_one_div_cancel hp

lemma conv_unif_left {p : ℕ} [NeZero p] (f : ZMod p → ℝ) (hf : ∑ x, f x = 1) :
    conv (unif p) f = unif p := by
  ext x
  simp only [conv, unif, ← Finset.mul_sum, sum_sub_left f x, hf, mul_one]

lemma conv_unif_right {p : ℕ} [NeZero p] (f : ZMod p → ℝ) (hf : ∑ x, f x = 1) :
    conv f (unif p) = unif p := by
  ext x
  simp only [conv, unif, ← Finset.sum_mul, hf, one_mul]

lemma sum_lawSum {p : ℕ} [NeZero p] (μ : ZMod p → ℝ) (hμ : ∑ x, μ x = 1) :
    ∀ n, ∑ x, lawSum μ n x = 1
  | 0 => by simp [lawSum]
  | n + 1 => by
    simp only [lawSum, conv]
    rw [Finset.sum_comm]
    calc
      ∑ y : ZMod p, ∑ x : ZMod p, lawSum μ n y * μ (x - y)
          = ∑ y : ZMod p, lawSum μ n y * ∑ x : ZMod p, μ (x - y) :=
          Finset.sum_congr rfl fun y _ => by rw [← Finset.mul_sum]
      _ = ∑ y : ZMod p, lawSum μ n y * 1 :=
          Finset.sum_congr rfl fun y _ => by rw [sum_sub_right μ y, hμ]
      _ = 1 := by simp [sum_lawSum μ hμ n]

lemma lawSum_one {p : ℕ} [NeZero p] (μ : ZMod p → ℝ) : lawSum μ 1 = μ := by
  ext x
  simp [lawSum, conv, Pi.single_apply]

lemma conv_sub_unif {p : ℕ} [NeZero p] (f g : ZMod p → ℝ) (hf : ∑ x, f x = 1) (hg : ∑ x, g x = 1) :
    (fun x => conv f g x - unif p x) = conv (fun x => f x - unif p x) (fun x => g x - unif p x) := by
  ext x
  simp only [conv]
  have h1 : (∑ y : ZMod p, (f y - unif p y) * (g (x - y) - unif p (x - y))) =
      conv f g x - conv f (unif p) x - conv (unif p) g x + conv (unif p) (unif p) x := by
    simp only [conv, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h1, conv_unif_right f hf, conv_unif_left g hg, conv_unif_right (unif p) sum_unif]
  change conv f g x - unif p x = conv f g x - unif p x - unif p x + unif p x
  ring

lemma l1_lawSum_sub_unif {p : ℕ} [NeZero p] (μ : ZMod p → ℝ) (hμ : ∑ x, μ x = 1) :
    ∀ n, 1 ≤ n → l1 (fun x => lawSum μ n x - unif p x) ≤ l1 (fun x => μ x - unif p x) ^ n
  | 0, hn => by omega
  | 1, _ => by
    rw [lawSum_one, pow_one]
  | n + 2, _ => by
    have ih := l1_lawSum_sub_unif μ hμ (n + 1) (by omega)
    have hsub := conv_sub_unif (lawSum μ (n + 1)) μ (sum_lawSum μ hμ (n + 1)) hμ
    change l1 (fun x => conv (lawSum μ (n + 1)) μ x - unif p x) ≤ _
    rw [hsub]
    calc
      l1 (conv (fun x => lawSum μ (n + 1) x - unif p x) (fun x => μ x - unif p x))
          ≤ l1 (fun x => lawSum μ (n + 1) x - unif p x) * l1 (fun x => μ x - unif p x) :=
          l1_conv_le _ _
      _ ≤ l1 (fun x => μ x - unif p x) ^ (n + 1) * l1 (fun x => μ x - unif p x) := by
          refine mul_le_mul_of_nonneg_right ih ?_
          exact Finset.sum_nonneg fun _ _ => abs_nonneg _
      _ = l1 (fun x => μ x - unif p x) ^ (n + 2) := by rw [← pow_succ]

lemma zmod2_univ : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide

lemma zmod2_sum (f : ZMod 2 → ℝ) : (∑ x : ZMod 2, f x) = f 0 + f 1 := by
  rw [zmod2_univ, Finset.sum_pair (by decide)]

noncomputable def zmod2Law (δ : ℝ) (x : ZMod 2) : ℝ :=
  if x = 0 then 1 / 2 + δ else 1 / 2 - δ

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma lawSum_zmod2 (δ : ℝ) :
    ∀ n (x : ZMod 2), lawSum (zmod2Law δ) n x = if x = 0 then (1 + (2 * δ) ^ n) / 2 else (1 - (2 * δ) ^ n) / 2
  | 0, x => by
    have h01 : (1 : ZMod 2) ≠ 0 := by decide
    have h10 : (0 : ZMod 2) ≠ 1 := by decide
    rcases zmod2_cases x with rfl | rfl
    · simp [lawSum, Pi.single_apply]
    · simp [lawSum, Pi.single_apply, h01, h10]
  | n + 1, x => by
    have ih0 := lawSum_zmod2 δ n 0
    have ih1 := lawSum_zmod2 δ n 1
    simp only at ih0 ih1
    have h01 : (1 : ZMod 2) ≠ 0 := by decide
    have h10 : (0 : ZMod 2) - 1 = 1 := by decide
    have h11 : (1 : ZMod 2) - 1 = 0 := by decide
    rcases zmod2_cases x with rfl | rfl
    · simp only [lawSum, conv, zmod2_sum, sub_zero, h10, ih0, ih1, zmod2Law]
      simp only [↓reduceIte, h01]
      rw [pow_succ]; ring
    · simp only [lawSum, conv, zmod2_sum, sub_zero, h11, ih0, ih1, zmod2Law]
      simp only [↓reduceIte, h01]
      rw [pow_succ]; ring

end ProofMo148816

theorem OMA.solution : type_of% @OMA.S_mo_148816.main := by
  refine ⟨?_, ?_⟩
  · intro p _ μ _ hμsum n hn
    have h := ProofMo148816.l1_lawSum_sub_unif μ hμsum n hn
    have htv : 2 * tv μ (unif p) = ProofMo148816.l1 (fun x => μ x - unif p x) := by
      simp [tv, ProofMo148816.l1]; ring
    have htvn : tv (lawSum μ n) (unif p) = ProofMo148816.l1 (fun x => lawSum μ n x - unif p x) / 2 := rfl
    rw [htvn, htv]
    linarith
  · intro δ hδ0 hδ1
    refine ⟨ProofMo148816.zmod2Law δ, ?_, ?_, ?_, ?_⟩
    · intro x
      rcases ProofMo148816.zmod2_cases x with rfl | rfl <;> simp [ProofMo148816.zmod2Law] <;> linarith
    · rw [ProofMo148816.zmod2_sum]
      simp [ProofMo148816.zmod2Law]; norm_num
    · have h01 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [tv, ProofMo148816.zmod2_sum, unif, ProofMo148816.zmod2Law]
      simp only [↓reduceIte, h01]
      have heq1 : (1 / 2 + δ - 1 / ((2 : ℕ) : ℝ)) = δ := by push_cast; ring
      have heq2 : (1 / 2 - δ - 1 / ((2 : ℕ) : ℝ)) = -δ := by push_cast; ring
      rw [heq1, heq2, abs_neg, abs_of_nonneg hδ0]
      ring
    · intro n
      have h01 : (1 : ZMod 2) ≠ 0 := by decide
      have hn0 := ProofMo148816.lawSum_zmod2 δ n 0
      have hn1 := ProofMo148816.lawSum_zmod2 δ n 1
      simp only [tv, ProofMo148816.zmod2_sum, hn0, hn1, unif]
      simp only [↓reduceIte, h01]
      have hpow : 0 ≤ (2 * δ) ^ n := pow_nonneg (by linarith) n
      have heq1 : (1 + (2 * δ) ^ n) / 2 - 1 / ((2 : ℕ) : ℝ) = (2 * δ) ^ n / 2 := by push_cast; ring
      have heq2 : (1 - (2 * δ) ^ n) / 2 - 1 / ((2 : ℕ) : ℝ) = -((2 * δ) ^ n / 2) := by push_cast; ring
      rw [heq1, heq2, abs_neg, abs_of_nonneg (by linarith)]
      ring
