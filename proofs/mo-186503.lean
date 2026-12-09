import OMAStatements.S_mo_186503
import Mathlib

namespace OMA186503

open Matrix

def Bf {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (z w : Fin d → ℝ) : ℝ :=
  ∑ a, ∑ b, z a * A a b * w b

theorem tensor {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (p q : Fin n → Fin d → ℝ) :
    ∑ u : Fin n → Fin d, ∑ v : Fin n → Fin d,
      (∏ k, p k (u k)) * (∏ k, A (u k) (v k)) * (∏ k, q k (v k)) = ∏ k, Bf A (p k) (q k) := by
  have h1 : ∀ u v : Fin n → Fin d, (∏ k, p k (u k)) * (∏ k, A (u k) (v k)) * (∏ k, q k (v k)) =
      ∏ k, (p k (u k) * A (u k) (v k) * q k (v k)) := by
    intro u v
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp_rw [h1]
  have h2 : ∀ u : Fin n → Fin d, ∑ v : Fin n → Fin d, ∏ k, (p k (u k) * A (u k) (v k) * q k (v k)) =
      ∏ k, ∑ b, (p k (u k) * A (u k) b * q k b) := by
    intro u
    rw [Fintype.prod_sum (fun k b => p k (u k) * A (u k) b * q k b)]
  simp_rw [h2]
  unfold Bf
  rw [Fintype.prod_sum (fun k a => ∑ b, p k a * A a b * q k b)]

theorem quad {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm) (p q : Fin n → Fin d → ℝ)
    (s t : ℝ) :
    ∑ u : Fin n → Fin d, ∑ v : Fin n → Fin d,
      (s * ∏ k, p k (u k) + t * ∏ k, q k (u k)) * (∏ k, A (u k) (v k)) *
        (s * ∏ k, p k (v k) + t * ∏ k, q k (v k)) =
      s ^ 2 * ∏ k, Bf A (p k) (p k) + s * t * ∏ k, Bf A (p k) (q k) +
        s * t * ∏ k, Bf A (q k) (p k) + t ^ 2 * ∏ k, Bf A (q k) (q k) := by
  rw [← tensor A p p, ← tensor A p q, ← tensor A q p, ← tensor A q q]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem Bf_single_left {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (w : Fin d → ℝ) :
    Bf A (Pi.single i 1) w = ∑ b, A i b * w b := by
  unfold Bf
  simp [Pi.single_apply]

theorem Bf_single {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    Bf A (Pi.single i 1) (Pi.single j 1) = A i j := by
  rw [Bf_single_left]
  simp [Pi.single_apply]

theorem Bf_symm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm) (z w : Fin d → ℝ) :
    Bf A z w = Bf A w z := by
  unfold Bf
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  have : A b a = A a b := by
    have := congrFun (congrFun hA a) b
    simpa [Matrix.transpose_apply] using this
  rw [this]; ring

theorem main_aux : ¬ (∃ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ),
      A.IsSymm ∧
      (∀ n : ℕ, 0 < n → ∀ x : (Fin n → Fin d) → ℝ,
        (∀ u, 0 ≤ x u) →
          0 ≤ ∑ u : Fin n → Fin d, ∑ v : Fin n → Fin d,
            x u * (∏ k : Fin n, A (u k) (v k)) * x v) ∧
      (¬ A.PosSemidef) ∧ (¬ ∀ i j, 0 ≤ A i j)) := by
  rintro ⟨d, A, hA, hcop, hnpsd, hneg⟩
  -- copositivity of the bilinear form on nonnegative vectors
  have hQ : ∀ (n : ℕ), 0 < n → ∀ (p q : Fin n → Fin d → ℝ), (∀ k a, 0 ≤ p k a) →
      (∀ k a, 0 ≤ q k a) → ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      0 ≤ s ^ 2 * ∏ k, Bf A (p k) (p k) + s * t * ∏ k, Bf A (p k) (q k) +
        s * t * ∏ k, Bf A (q k) (p k) + t ^ 2 * ∏ k, Bf A (q k) (q k) := by
    intro n hn p q hp hq s t hs ht
    rw [← quad A hA p q s t]
    apply hcop n hn
    intro u
    have h1 : 0 ≤ ∏ k, p k (u k) := Finset.prod_nonneg (fun k _ => hp k _)
    have h2 : 0 ≤ ∏ k, q k (u k) := Finset.prod_nonneg (fun k _ => hq k _)
    positivity
  have hQ1 : ∀ z : Fin d → ℝ, (∀ a, 0 ≤ z a) → 0 ≤ Bf A z z := by
    intro z hz
    have := hQ 1 one_pos (fun _ => z) (fun _ => z) (fun _ => hz) (fun _ => hz) 1 0 zero_le_one le_rfl
    simpa using this
  -- a negative entry
  push Not at hneg
  obtain ⟨i, j, hij⟩ := hneg
  -- a vector with negative form
  have hy : ∃ y : Fin d → ℝ, Bf A y y < 0 := by
    by_contra hc
    push Not at hc
    apply hnpsd
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_iff_isSymm.2 hA, fun x => ?_⟩
    have := hc x
    unfold Bf at this
    simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum]
    convert this using 2
    apply Finset.sum_congr rfl; intro b _
    ring
  obtain ⟨y, hyneg⟩ := hy
  set yp : Fin d → ℝ := fun a => max (y a) 0 with hyp
  set ym : Fin d → ℝ := fun a => max (-y a) 0 with hym
  have hyp0 : ∀ a, 0 ≤ yp a := fun a => le_max_right _ _
  have hym0 : ∀ a, 0 ≤ ym a := fun a => le_max_right _ _
  have hydec : y = fun a => yp a - ym a := by
    funext a
    simp only [hyp, hym]
    rcases le_total 0 (y a) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  set a := Bf A yp yp
  set c := Bf A ym ym
  set b := Bf A yp ym
  have ha : 0 ≤ a := hQ1 yp hyp0
  have hc : 0 ≤ c := hQ1 ym hym0
  have hexp : Bf A y y = a - 2 * b + c := by
    rw [hydec]
    have hs := Bf_symm A hA ym yp
    simp only [a, b, c] at hs ⊢
    unfold Bf at hs ⊢
    rw [← sub_eq_zero]
    have : ∑ x, ∑ x_1, (yp x - ym x) * A x x_1 * (yp x_1 - ym x_1) -
        (∑ a, ∑ b, yp a * A a b * yp b - 2 * ∑ a, ∑ b, yp a * A a b * ym b +
          ∑ a, ∑ b, ym a * A a b * ym b) =
        ∑ a, ∑ b, yp a * A a b * ym b - ∑ a, ∑ b, ym a * A a b * yp b := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro z _
      ring
    rw [this, hs, sub_self]
  have hb : a + c < 2 * b := by linarith
  have hbpos : 0 < b := by linarith
  have hbb : a * c < b ^ 2 := by nlinarith [sq_nonneg (a - c)]
  have hAii : 0 ≤ A i i := by
    have := hQ1 (Pi.single i 1) (fun k => by by_cases h : k = i <;> simp [Pi.single_apply, h])
    rwa [Bf_single] at this
  have hAjj : 0 ≤ A j j := by
    have := hQ1 (Pi.single j 1) (fun k => by by_cases h : k = j <;> simp [Pi.single_apply, h])
    rwa [Bf_single] at this
  have hAji : A j i = A i j := by
    have := Bf_symm A hA (Pi.single i 1) (Pi.single j 1)
    rwa [Bf_single, Bf_single, eq_comm] at this
  have hb2 : 0 < b ^ 2 := by positivity
  set r := a * c / b ^ 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one hb2]; exact hbb
  have hpos : 0 < A i j ^ 2 / (A i i * A j j + 1) := by
    have : 0 < A i j ^ 2 := by nlinarith
    positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hpos hr1
  -- the bound M^2 > P S
  set P := A i i * a ^ m
  set S := A j j * c ^ m
  set M := A i j * b ^ m
  have hM : M < 0 := mul_neg_of_neg_of_pos hij (pow_pos hbpos m)
  have hP : 0 ≤ P := mul_nonneg hAii (pow_nonneg ha m)
  have hS : 0 ≤ S := mul_nonneg hAjj (pow_nonneg hc m)
  have hkey : P * S < M ^ 2 := by
    have e1 : P * S = A i i * A j j * r ^ m * (b ^ m) ^ 2 := by
      simp only [P, S, hr, div_pow, ← mul_pow]
      field_simp
      ring
    have e2 : M ^ 2 = A i j ^ 2 * (b ^ m) ^ 2 := by simp only [M]; ring
    rw [e1, e2]
    have hbm : 0 < (b ^ m) ^ 2 := by positivity
    apply mul_lt_mul_of_pos_right _ hbm
    have hrm : 0 ≤ r ^ m := pow_nonneg hr0 m
    have h3 : A i i * A j j * r ^ m ≤ (A i i * A j j + 1) * r ^ m := by nlinarith
    have h4 : (A i i * A j j + 1) * r ^ m < A i j ^ 2 := by
      rw [lt_div_iff₀ (by positivity)] at hm
      linarith
    linarith
  -- the tensor vectors
  let p : Fin (m + 1) → Fin d → ℝ := Fin.cons (Pi.single i 1) (fun _ => yp)
  let q : Fin (m + 1) → Fin d → ℝ := Fin.cons (Pi.single j 1) (fun _ => ym)
  have hp : ∀ k a, 0 ≤ p k a := by
    intro k a'
    refine Fin.cases ?_ (fun k => ?_) k
    · by_cases h : a' = i <;> simp [p, Pi.single_apply, h]
    · simp only [p, Fin.cons_succ]; exact hyp0 a'
  have hq : ∀ k a, 0 ≤ q k a := by
    intro k a'
    refine Fin.cases ?_ (fun k => ?_) k
    · by_cases h : a' = j <;> simp [q, Pi.single_apply, h]
    · simp only [q, Fin.cons_succ]; exact hym0 a'
  have epp : ∏ k, Bf A (p k) (p k) = P := by
    rw [Fin.prod_univ_succ]
    simp only [p, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Bf_single, P, a]
  have eqq : ∏ k, Bf A (q k) (q k) = S := by
    rw [Fin.prod_univ_succ]
    simp only [q, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Bf_single, S, c]
  have epq : ∏ k, Bf A (p k) (q k) = M := by
    rw [Fin.prod_univ_succ]
    simp only [p, q, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Bf_single, M, b]
  have eqp : ∏ k, Bf A (q k) (p k) = M := by
    rw [Fin.prod_univ_succ]
    simp only [p, q, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Bf_single, M, b, hAji]
    rw [Bf_symm A hA ym yp]
  have hfinal := fun s t hs ht => hQ (m + 1) (Nat.succ_pos m) p q hp hq s t hs ht
  simp only [epp, eqq, epq, eqp] at hfinal
  rcases eq_or_lt_of_le hP with hP0 | hPpos
  · have := hfinal ((S + 1) / (-2 * M)) 1 (div_nonneg (by linarith) (by linarith)) zero_le_one
    rw [← hP0] at this
    have hM0 : M ≠ 0 := hM.ne
    have e : (S + 1) / (-2 * M) * 1 * M = -(S + 1) / 2 := by
      field_simp
    nlinarith [e]
  · have := hfinal (-M) P (by linarith) hP
    nlinarith [mul_pos hPpos (sub_pos.2 hkey)]

end OMA186503

theorem OMA.solution : type_of% @OMA.S_mo_186503.main := OMA186503.main_aux
