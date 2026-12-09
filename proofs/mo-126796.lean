import OMAStatements.S_mo_126796
import Mathlib.Tactic

/-!
# Proof for MathOverflow 126796: The seven-term downward lattice recurrence

Proves all seven parts of `OMA.S_mo_126796.main`:
1. Existence and uniqueness of solutions to the downward recurrence via `height` stabilization.
2. Path-sum representation, exit-distribution representation (`hit`), and nilpotent matrix inverse
   formula `(1 - T)⁻¹ *ᵥ boundaryTerm`.
3. Nonnegativity, normalization, exit localization to non-interior points, and `[0, 1]` bounds
   for `hit` and `solution` under Markov transition weights.
4. Discrete Green's function convolution identity for translation-invariant weights `p`.
5. Multinomial expansion of `(stepPolynomial p ^ j).coeff d` over `piAntidiag univ j`.
6. Boundedness of an affine function on the positive octant forces zero slope.
7. Extreme-value characterization of affine bounds on `[1, top.1] × [1, top.2.1] × [1, top.2.2]`
   at its eight corners.
-/

namespace OMA.P_mo_126796

open Finset
open scoped Matrix
open OMA.S_mo_126796
open OMA.S_mo_126796.GridWalk

/-! ## Section 1: Basic geometry of `step`, `retreat`, `height`, and `next` -/

lemma step_pos (m : Move) : 1 ≤ height (step m) := by
  cases m <;> simp [step, height]

lemma height_step_pos (m : Move) : 0 < height (step m) :=
  step_pos m

lemma step_le_one (m : Move) : (step m).1 ≤ 1 ∧ (step m).2.1 ≤ 1 ∧ (step m).2.2 ≤ 1 := by
  cases m <;> simp [step]

lemma step_le_of_interior {s : Point} (hs : interior s) (m : Move) : step m ≤ s := by
  rcases hs with ⟨h1, h2, h3⟩
  rcases step_le_one m with ⟨m1, m2, m3⟩
  exact ⟨m1.trans h1, m2.trans h2, m3.trans h3⟩

lemma height_retreat_lt {s : Point} (hs : interior s) (m : Move) :
    height (retreat s m) < height s := by
  rcases hs with ⟨h1, h2, h3⟩
  cases m <;> simp only [retreat, step, height] <;> omega

lemma height_retreat_le_pred {s : Point} (hs : interior s) (m : Move) :
    height (retreat s m) ≤ height s - 1 := by
  have := height_retreat_lt hs m
  omega

lemma not_interior_of_height_eq_zero {s : Point} (hs : height s = 0) : ¬ interior s := by
  intro h
  rcases h with ⟨h1, _, _⟩
  simp only [height] at hs
  omega

lemma height_sub_add_of_le {a b : Point} (h : a ≤ b) :
    height (b - a) + height a = height b := by
  rcases h with ⟨h1, h2, h3⟩
  simp only [height, Prod.fst_sub, Prod.snd_sub]
  omega

lemma retreat_eq_sub (s : Point) (m : Move) : retreat s m = s - step m := rfl

lemma height_pos_of_ne_zero {d : Point} (hd : d ≠ (0, 0, 0)) : 0 < height d := by
  rcases d with ⟨a, b, c⟩
  simp only [height]
  by_contra h
  apply hd
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  have hc : c = 0 := by omega
  simp [ha, hb, hc]

/-! ## Section 2: Conjunct 1 - Existence and uniqueness (`IsSolution`) -/

lemma value_succ (p : Point → Move → ℝ) (b : Point → ℝ) (N : ℕ) (s : Point) :
    value p b (N + 1) s =
      if interior s then ∑ m, p s m * value p b N (retreat s m) else b s := rfl

lemma value_succ_of_le (p : Point → Move → ℝ) (b : Point → ℝ) :
    ∀ (N : ℕ) (s : Point), height s ≤ N → value p b (N + 1) s = value p b N s
  | 0, s, hs => by
      have hni : ¬ interior s := not_interior_of_height_eq_zero (by omega)
      simp [value, hni]
  | n + 1, s, hs => by
      by_cases hi : interior s
      · rw [value_succ, value_succ, if_pos hi, if_pos hi]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hm : height (retreat s m) ≤ n := by
          have := height_retreat_le_pred hi m
          omega
        rw [value_succ_of_le p b n (retreat s m) hm]
      · simp [value, hi]

lemma value_add_of_le (p : Point → Move → ℝ) (b : Point → ℝ) (N : ℕ) :
    ∀ (k : ℕ) (s : Point), height s ≤ N → value p b (N + k) s = value p b N s
  | 0, s, _ => rfl
  | k + 1, s, hs => by
      rw [← Nat.add_assoc, value_succ_of_le p b (N + k) s (by omega),
        value_add_of_le p b N k s hs]

lemma value_eq_solution_of_le (p : Point → Move → ℝ) (b : Point → ℝ) {N : ℕ} {s : Point}
    (hs : height s ≤ N) : value p b N s = solution p b s := by
  have hk : N = height s + (N - height s) := by omega
  rw [hk, value_add_of_le p b (height s) (N - height s) s le_rfl]
  rfl

lemma isSolution_solution (p : Point → Move → ℝ) (b : Point → ℝ) :
    IsSolution p b (solution p b) := by
  constructor
  · intro s hni
    unfold solution
    cases hN : height s with
    | zero => simp [value]
    | succ n => simp [value, hni]
  · intro s hi
    have hpos : 0 < height s := by
      rcases hi with ⟨h1, _, _⟩
      simp only [height]
      omega
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    conv_lhs =>
      unfold solution
      rw [hn, value, if_pos hi]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hm : height (retreat s m) ≤ n := by
      have := height_retreat_le_pred hi m
      omega
    rw [value_eq_solution_of_le p b hm]

lemma eq_of_isSolution (p : Point → Move → ℝ) (b f g : Point → ℝ)
    (hf : IsSolution p b f) (hg : IsSolution p b g) :
    ∀ (n : ℕ) (s : Point), height s ≤ n → f s = g s
  | 0, s, hs => by
      have hni : ¬ interior s := not_interior_of_height_eq_zero (by omega)
      rw [hf.1 s hni, hg.1 s hni]
  | n + 1, s, hs => by
      by_cases hi : interior s
      · rw [hf.2 s hi, hg.2 s hi]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hm : height (retreat s m) ≤ n := by
          have := height_retreat_le_pred hi m
          omega
        rw [eq_of_isSolution p b f g hf hg n (retreat s m) hm]
      · rw [hf.1 s hi, hg.1 s hi]

lemma part1 (p : Point → Move → ℝ) (b : Point → ℝ) :
    ∃! f, IsSolution p b f := by
  refine ⟨solution p b, isSolution_solution p b, fun f hf => ?_⟩
  funext s
  exact eq_of_isSolution p b f (solution p b) hf (isSolution_solution p b) (height s) s le_rfl

/-! ## Section 3: Conjunct 2 - Path sum, `hit` sum, and matrix inverse formula -/

private def finSuccEquiv (n : ℕ) : (Move × (Fin n → Move)) ≃ (Fin (n + 1) → Move) where
  toFun p := Fin.cons p.1 p.2
  invFun w := (w 0, Fin.tail w)
  left_inv p := by ext <;> simp
  right_inv w := by exact Fin.cons_self_tail w

lemma sum_fin_moves {n : ℕ} (F : (Fin (n + 1) → Move) → ℝ) :
    ∑ w : Fin (n + 1) → Move, F w =
      ∑ m : Move, ∑ w' : Fin n → Move, F (Fin.cons m w') := by
  rw [← Fintype.sum_equiv (finSuccEquiv n) (fun p => F (Fin.cons p.1 p.2)) F (fun _ => rfl)]
  exact Fintype.sum_prod_type _

lemma part2a (p : Point → Move → ℝ) (b f : Point → ℝ) (hf : IsSolution p b f) :
    ∀ (N : ℕ) (s : Point), (¬ interior s ∨ height s ≤ N) →
      f s = ∑ w : Fin N → Move, weight p N s w * b (endpoint N s w)
  | 0, s, h => by
      have hni : ¬ interior s := by
        rcases h with hni | hs
        · exact hni
        · exact not_interior_of_height_eq_zero (by omega)
      simp [hf.1 s hni, weight, endpoint]
  | n + 1, s, h => by
      rw [sum_fin_moves]
      have hterm : ∀ (m : Move) (w' : Fin n → Move),
          weight p (n + 1) s (Fin.cons m w') * b (endpoint (n + 1) s (Fin.cons m w')) =
            coefficient p s m * (weight p n (next s m) w' * b (endpoint n (next s m) w')) := by
        intro m w'
        simp only [weight, endpoint, Fin.cons_zero, Fin.tail_cons]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      by_cases hi : interior s
      · have hs : height s ≤ n + 1 := h.resolve_left (fun hni => hni hi)
        rw [hf.2 s hi]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hcoeff : coefficient p s m = p s m := if_pos hi
        have hnext : next s m = retreat s m := if_pos hi
        have hm : height (retreat s m) ≤ n := by
          have := height_retreat_le_pred hi m
          omega
        rw [hcoeff, hnext, ← part2a p b f hf n (retreat s m) (Or.inr hm)]
      · rw [hf.1 s hi]
        have hstep : ∀ m : Move,
            coefficient p s m * ∑ w' : Fin n → Move,
              weight p n (next s m) w' * b (endpoint n (next s m) w') =
            if m = .x then b s else 0 := by
          intro m
          have hnext : next s m = s := if_neg hi
          rw [hnext, ← part2a p b f hf n s (Or.inl hi), hf.1 s hi]
          unfold coefficient
          rw [if_neg hi]
          split_ifs <;> ring
        simp [hstep]

lemma part2b (p : Point → Move → ℝ) (b f : Point → ℝ) (hf : IsSolution p b f) (s : Point) :
    f s = ∑ z ∈ exits s, hit p s z * b z := by
  rw [part2a p b f hf (height s) s (Or.inr le_rfl)]
  unfold hit exits
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : endpoint (height s) s w ∈ Finset.univ.image (endpoint (height s) s) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ w)
  have hsum : (∑ z ∈ Finset.univ.image (endpoint (height s) s),
      if endpoint (height s) s w = z then weight p (height s) s w * b z else 0) =
      weight p (height s) s w * b (endpoint (height s) s w) := by
    rw [Finset.sum_eq_single_of_mem (endpoint (height s) s w) hw]
    · simp
    · intro z _ hz
      simp [hz.symm]
  exact hsum.symm

lemma not_interior_endpoint :
    ∀ (N : ℕ) (s : Point) (w : Fin N → Move),
      (¬ interior s ∨ height s ≤ N) → ¬ interior (endpoint N s w)
  | 0, s, w, h => by
      rcases h with hni | hs
      · simpa [endpoint] using hni
      · simp only [endpoint]
        exact not_interior_of_height_eq_zero (by omega)
  | n + 1, s, w, h => by
      simp only [endpoint]
      by_cases hi : interior s
      · have hs : height s ≤ n + 1 := h.resolve_left (fun hni => hni hi)
        have hnext : next s (w 0) = retreat s (w 0) := if_pos hi
        rw [hnext]
        have hm : height (retreat s (w 0)) ≤ n := by
          have := height_retreat_le_pred hi (w 0)
          omega
        exact not_interior_endpoint n (retreat s (w 0)) (Fin.tail w) (Or.inr hm)
      · have hnext : next s (w 0) = s := if_neg hi
        rw [hnext]
        exact not_interior_endpoint n s (Fin.tail w) (Or.inl hi)

lemma cell_interior {s : Point} (u : GridMatrix.Cell s) : interior u.val := by
  have hu := Finset.mem_Icc.mp u.2
  exact ⟨hu.1.1, hu.1.2.1, hu.1.2.2⟩

lemma cell_le {s : Point} (u : GridMatrix.Cell s) : u.val ≤ s :=
  (Finset.mem_Icc.mp u.2).2

lemma retreat_le_self (u : Point) (m : Move) : retreat u m ≤ u := by
  exact ⟨Nat.sub_le _ _, Nat.sub_le _ _, Nat.sub_le _ _⟩

lemma mem_cell_iff_interior {s u : Point} (hus : u ≤ s) :
    u ∈ Finset.Icc (1, 1, 1) s ↔ interior u := by
  rw [Finset.mem_Icc]
  constructor
  · intro h
    exact ⟨h.1.1, h.1.2.1, h.1.2.2⟩
  · intro h
    exact ⟨⟨h.1, h.2.1, h.2.2⟩, hus⟩

lemma transition_pow_height {s : Point} (p : Point → Move → ℝ) :
    ∀ (k : ℕ) (u v : GridMatrix.Cell s),
      (GridMatrix.transition s p ^ k) u v ≠ 0 → height v.val + k ≤ height u.val
  | 0, u, v, h => by
      rw [pow_zero] at h
      have huv : u = v := by
        by_contra hne
        exact h (Matrix.one_apply_ne hne)
      subst huv
      simp
  | k + 1, u, v, h => by
      rw [pow_succ, Matrix.mul_apply] at h
      obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have h1 : (GridMatrix.transition s p ^ k) u w ≠ 0 := left_ne_zero_of_mul hw
      have h2 : GridMatrix.transition s p w v ≠ 0 := right_ne_zero_of_mul hw
      have ih := transition_pow_height p k u w h1
      simp only [GridMatrix.transition, Matrix.of_apply] at h2
      obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
      have hret : retreat w.val m = v.val := by
        by_contra hne
        exact hm (if_neg hne)
      have hlt : height v.val < height w.val := by
        rw [← hret]
        exact height_retreat_lt (cell_interior w) m
      omega

lemma transition_pow_eq_zero (s : Point) (p : Point → Move → ℝ) :
    GridMatrix.transition s p ^ (height s + 1) = 0 := by
  ext u v
  by_contra hne
  have h1 := transition_pow_height p (height s + 1) u v hne
  have hu : height u.val ≤ height s := by
    rcases cell_le u with ⟨h1, h2, h3⟩
    simp only [height]
    omega
  omega

lemma isUnit_det_one_sub_transition (s : Point) (p : Point → Move → ℝ) :
    IsUnit (1 - GridMatrix.transition s p).det := by
  let T := GridMatrix.transition s p
  let N := height s + 1
  let S : Matrix (GridMatrix.Cell s) (GridMatrix.Cell s) ℝ := ∑ j ∈ Finset.range N, T ^ j
  have hmul : S * (1 - T) = 1 := by
    dsimp [S]
    rw [Finset.sum_mul]
    have hterm : ∀ j, T ^ j * (1 - T) = T ^ j - T ^ (j + 1) := by
      intro j
      rw [mul_sub, mul_one, ← pow_succ]
    simp_rw [hterm]
    rw [Finset.sum_range_sub' (fun j => T ^ j) N, pow_zero]
    have hpow : T ^ N = 0 := transition_pow_eq_zero s p
    rw [hpow, sub_zero]
  have hdet : S.det * (1 - T).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨S.det, by rw [mul_comm, hdet]⟩

lemma one_sub_transition_mulVec (s : Point) (p : Point → Move → ℝ) (b f : Point → ℝ)
    (hf : IsSolution p b f) :
    (1 - GridMatrix.transition s p) *ᵥ (fun u : GridMatrix.Cell s => f u.val) =
      GridMatrix.boundaryTerm s p b := by
  ext u
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  have hui : interior u.val := cell_interior u
  have hus : u.val ≤ s := cell_le u
  have hT : (GridMatrix.transition s p *ᵥ (fun v : GridMatrix.Cell s => f v.val)) u =
      ∑ m : Move, if interior (retreat u.val m) then p u.val m * f (retreat u.val m) else 0 := by
    simp only [Matrix.mulVec, dotProduct, GridMatrix.transition, Matrix.of_apply,
      Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hri : interior (retreat u.val m)
    · rw [if_pos hri]
      have hmem : retreat u.val m ∈ Finset.Icc (1, 1, 1) s :=
        (mem_cell_iff_interior ((retreat_le_self u.val m).trans hus)).mpr hri
      let v0 : GridMatrix.Cell s := ⟨retreat u.val m, hmem⟩
      rw [Finset.sum_eq_single v0]
      · simp [v0]
      · intro v _ hv
        have hne : retreat u.val m ≠ v.val := fun heq => hv (Subtype.ext heq.symm)
        simp [hne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ v0))
    · rw [if_neg hri]
      refine Finset.sum_eq_zero fun v _ => ?_
      have hne : retreat u.val m ≠ v.val := by
        intro heq
        apply hri
        rw [heq]
        exact cell_interior v
      simp [hne]
  rw [hT, hf.2 u.val hui, ← Finset.sum_sub_distrib]
  unfold GridMatrix.boundaryTerm
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hri : interior (retreat u.val m)
  · simp [hri]
  · simp [hri, hf.1 _ hri]

lemma part2c (p : Point → Move → ℝ) (b f : Point → ℝ) (hf : IsSolution p b f) (s : Point) :
    (fun u : GridMatrix.Cell s => f u.val) =
      (1 - GridMatrix.transition s p)⁻¹ *ᵥ GridMatrix.boundaryTerm s p b := by
  have hu := isUnit_det_one_sub_transition s p
  rw [← one_sub_transition_mulVec s p b f hf, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

/-! ## Section 4: Conjunct 3 - Stochastic properties of `hit` and `solution` -/

lemma coefficient_nonneg {p : Point → Move → ℝ}
    (hp : ∀ s, interior s → ∀ m, 0 ≤ p s m) (s : Point) (m : Move) :
    0 ≤ coefficient p s m := by
  unfold coefficient
  by_cases hi : interior s
  · rw [if_pos hi]; exact hp s hi m
  · rw [if_neg hi]; split_ifs <;> norm_num

lemma weight_nonneg {p : Point → Move → ℝ}
    (hp : ∀ s, interior s → ∀ m, 0 ≤ p s m) :
    ∀ (N : ℕ) (s : Point) (w : Fin N → Move), 0 ≤ weight p N s w
  | 0, _, _ => by simp [weight]
  | n + 1, s, w => by
      simp only [weight]
      exact mul_nonneg (coefficient_nonneg hp s (w 0))
        (weight_nonneg hp n (next s (w 0)) (Fin.tail w))

lemma part3 (p : Point → Move → ℝ) (hp0 : ∀ s, interior s → ∀ m, 0 ≤ p s m)
    (hp1 : ∀ s, interior s → ∑ m, p s m = 1) (s : Point) :
    (∀ z, 0 ≤ hit p s z) ∧ (∑ z ∈ exits s, hit p s z) = 1 ∧
      (∀ z ∈ exits s, ¬ interior z) ∧
      ∀ b : Point → ℝ, (∀ z, ¬ interior z → 0 ≤ b z ∧ b z ≤ 1) →
        0 ≤ solution p b s ∧ solution p b s ≤ 1 := by
  have hhit_nonneg : ∀ z, 0 ≤ hit p s z := by
    intro z
    unfold hit
    refine Finset.sum_nonneg fun w _ => ?_
    split_ifs
    · exact weight_nonneg hp0 _ _ _
    · exact le_rfl
  have hconst1 : IsSolution p (fun _ => 1) (fun _ => 1) := by
    constructor
    · intro _ _; rfl
    · intro u hu; simp [hp1 u hu]
  have hhit_sum : (∑ z ∈ exits s, hit p s z) = 1 := by
    have h2 := part2b p (fun _ => 1) (fun _ => 1) hconst1 s
    simpa using h2.symm
  have hexits : ∀ z ∈ exits s, ¬ interior z := by
    intro z hz
    simp only [exits, Finset.mem_image, Finset.mem_univ, true_and] at hz
    obtain ⟨w, hw⟩ := hz
    rw [← hw]
    exact not_interior_endpoint (height s) s w (Or.inr le_rfl)
  refine ⟨hhit_nonneg, hhit_sum, hexits, ?_⟩
  intro b hb
  have hsol := part2b p b (solution p b) (isSolution_solution p b) s
  rw [hsol]
  constructor
  · refine Finset.sum_nonneg fun z hz => ?_
    exact mul_nonneg (hhit_nonneg z) (hb z (hexits z hz)).1
  · calc
      ∑ z ∈ exits s, hit p s z * b z
          ≤ ∑ z ∈ exits s, hit p s z * 1 := by
            refine Finset.sum_le_sum fun z hz => ?_
            exact mul_le_mul_of_nonneg_left (hb z (hexits z hz)).2 (hhit_nonneg z)
      _ = 1 := by simp [hhit_sum]

/-! ## Section 5: Conjuncts 5 and 4 - Multinomial expansion and Green's identity -/

lemma prod_single_move (a : Move → Point) (r : Move → ℝ) :
    ∏ m : Move, AddMonoidAlgebra.single (a m) (r m) =
      AddMonoidAlgebra.single (∑ m : Move, a m) (∏ m : Move, r m) := by
  have h : ∀ (S : Finset Move),
      ∏ m ∈ S, AddMonoidAlgebra.single (a m) (r m) =
        AddMonoidAlgebra.single (∑ m ∈ S, a m) (∏ m ∈ S, r m) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [AddMonoidAlgebra.one_def]
    | @insert m s hm ih =>
        rw [Finset.prod_insert hm, Finset.sum_insert hm, Finset.prod_insert hm, ih,
          AddMonoidAlgebra.single_mul_single]
  exact h Finset.univ

lemma coeff_sum_poly {ι : Type*} (s : Finset ι) (f : ι → GridGreen.Polynomial) (d : Point) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, AddMonoidAlgebra.coeff_add,
        Finsupp.coe_add, Pi.add_apply, ih]

lemma coeff_nsmul_poly (n : ℕ) (A : GridGreen.Polynomial) (d : Point) :
    (n • A).coeff d = (n : ℝ) * A.coeff d := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [succ_nsmul, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, ih,
        Nat.cast_add, Nat.cast_one]
      ring

lemma part5 (p : Move → ℝ) (j : ℕ) (d : Point) :
    (GridGreen.stepPolynomial p ^ j).coeff d =
      ∑ k ∈ Finset.univ.piAntidiag j,
        if GridGreen.displacement k = d then GridGreen.weight p k else 0 := by
  unfold GridGreen.stepPolynomial GridGreen.displacement GridGreen.weight
  rw [Finset.sum_pow_eq_sum_piAntidiag, coeff_sum_poly]
  apply Finset.sum_congr (M := ℝ)
  · congr!
  · intro k _
    have hpow : ∀ m : Move,
        (AddMonoidAlgebra.single (step m) (p m)) ^ k m =
          AddMonoidAlgebra.single (k m • step m) (p m ^ k m) :=
      fun m => AddMonoidAlgebra.single_pow (step m) (p m) (k m)
    rw [← nsmul_eq_mul]
    simp_rw [hpow, prod_single_move, coeff_nsmul_poly, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    split_ifs with h <;> simp [eq_comm, h]

lemma stepPolynomial_coeff_ne_zero_le {p : Move → ℝ} {j : ℕ} {d : Point}
    (h : (GridGreen.stepPolynomial p ^ j).coeff d ≠ 0) : j ≤ height d := by
  rw [part5] at h
  obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hdisp : GridGreen.displacement k = d := by
    by_contra hne'
    exact hne (if_neg hne')
  have hsum_k : ∑ m : Move, k m = j := (Finset.mem_piAntidiag.mp hk).1
  rw [← hdisp]
  unfold GridGreen.displacement
  have h_ht : ∀ (S : Finset Move),
      ∑ m ∈ S, k m ≤ height (∑ m ∈ S, k m • step m) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [height]
    | @insert m s hm ih =>
        rw [Finset.sum_insert hm, Finset.sum_insert hm]
        have hadd : ∀ u v : Point, height (u + v) = height u + height v := by
          intro u v; simp [height]; omega
        have hsmul : height (k m • step m) = k m * height (step m) := by
          simp [height]; ring
        rw [hadd, hsmul]
        have h1 : k m ≤ k m * height (step m) :=
          Nat.le_mul_of_pos_right _ (height_step_pos m)
        omega
  simpa [hsum_k] using h_ht Finset.univ

lemma coeff_mul_single_step (A : GridGreen.Polynomial) (m : Move) (r : ℝ) (d : Point) :
    (A * AddMonoidAlgebra.single (step m) r).coeff d =
      if step m ≤ d then A.coeff (d - step m) * r else 0 := by
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  have hinner : ∀ (m₁ : Point) (r₁ : ℝ),
      ((AddMonoidAlgebra.single (step m) r).coeff.sum fun m₂ r₂ =>
        if m₁ + m₂ = d then r₁ * r₂ else 0) =
      if m₁ + step m = d then r₁ * r else 0 := by
    intro m₁ r₁
    rw [Finsupp.sum]
    by_cases hmem : step m ∈ (AddMonoidAlgebra.single (step m) r).coeff.support
    · rw [Finset.sum_eq_single (step m)]
      · simp [AddMonoidAlgebra.coeff_single]
      · intro m₂ hm₂ hne
        have hm20 : (AddMonoidAlgebra.single (step m) r).coeff m₂ ≠ 0 :=
          Finsupp.mem_support_iff.mp hm₂
        simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hne.symm] at hm20
        exact False.elim (hm20 rfl)
      · intro hnot
        exact False.elim (hnot hmem)
    · have hr0 : (AddMonoidAlgebra.single (step m) r).coeff (step m) = 0 :=
        Finsupp.notMem_support_iff.mp hmem
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hr0
      simp [hr0]
  simp_rw [hinner]
  by_cases hmem : d - step m ∈ A.coeff.support
  · rw [Finset.sum_eq_single (d - step m)]
    · by_cases hle : step m ≤ d
      · have hadd : (d - step m) + step m = d := tsub_add_cancel_of_le hle
        simp [hle, hadd]
      · have hne : (d - step m) + step m ≠ d := by
          intro heq
          apply hle
          rw [← heq]
          exact le_add_self
        simp [hle, hne]
    · intro m₁ _ hne
      by_cases heq : m₁ + step m = d
      · exfalso
        apply hne
        calc m₁ = (m₁ + step m) - step m := (add_tsub_cancel_right _ _).symm
          _ = d - step m := by rw [heq]
      · simp [heq]
    · intro hnot
      exact False.elim (hnot hmem)
  · have hA0 : A.coeff (d - step m) = 0 := Finsupp.notMem_support_iff.mp hmem
    have hzero : ∀ m₁ ∈ A.coeff.support,
        (if m₁ + step m = d then A.coeff m₁ * r else 0) = 0 := by
      intro m₁ hm₁
      split_ifs with heq
      · exfalso
        have hm1_eq : m₁ = d - step m := by
          calc m₁ = (m₁ + step m) - step m := (add_tsub_cancel_right _ _).symm
            _ = d - step m := by rw [heq]
        rw [hm1_eq] at hm₁
        exact hmem hm₁
      · rfl
    rw [Finset.sum_eq_zero hzero]
    split_ifs <;> simp [hA0]

lemma green_zero (p : Move → ℝ) : GridGreen.green p (0, 0, 0) = 1 := by
  unfold GridGreen.green
  have hz : height (0, 0, 0) = 0 := by simp [height]
  rw [hz]
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
    AddMonoidAlgebra.one_def]
  change (Finsupp.single (0 : Point) (1 : ℝ)) (0 : Point) = 1
  exact Finsupp.single_eq_same

lemma green_succ (p : Move → ℝ) {d : Point} (hd : d ≠ (0, 0, 0)) :
    GridGreen.green p d =
      ∑ m : Move, if step m ≤ d then p m * GridGreen.green p (d - step m) else 0 := by
  have hpos : 0 < height d := height_pos_of_ne_zero hd
  unfold GridGreen.green
  rw [Finset.sum_range_succ']
  have h0 : (GridGreen.stepPolynomial p ^ 0).coeff d = 0 := by
    rw [pow_zero, AddMonoidAlgebra.one_def]
    change (Finsupp.single (0, 0, 0) (1 : ℝ)) d = 0
    rw [Finsupp.single_apply, if_neg hd.symm]
  rw [h0, add_zero]
  have hstep : ∀ j : ℕ,
      (GridGreen.stepPolynomial p ^ (j + 1)).coeff d =
        ∑ m : Move, if step m ≤ d then
          p m * (GridGreen.stepPolynomial p ^ j).coeff (d - step m) else 0 := by
    intro j
    rw [pow_succ]
    unfold GridGreen.stepPolynomial
    rw [Finset.mul_sum, coeff_sum_poly]
    simp_rw [coeff_mul_single_step]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> ring
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hle : step m ≤ d
  · simp_rw [if_pos hle, ← Finset.mul_sum]
    congr 1
    have hlt : height (d - step m) < height d := by
      have hadd := height_sub_add_of_le hle
      have hspos := height_step_pos m
      omega
    have hle' : height (d - step m) + 1 ≤ height d := hlt
    have hsplit : Finset.range (height d) =
        Finset.range (height (d - step m) + 1) ∪
          (Finset.Ico (height (d - step m) + 1) (height d)) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_union]
    · have hzero : ∑ j ∈ Finset.Ico (height (d - step m) + 1) (height d),
          (GridGreen.stepPolynomial p ^ j).coeff (d - step m) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        by_contra hne
        have := stepPolynomial_coeff_ne_zero_le hne
        omega
      rw [hzero, add_zero]
    · rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2
      omega
  · simp [hle]

lemma lastStep_eq_zero_of_not_interior (p : Move → ℝ) (b : Point → ℝ) {s : Point}
    (hni : ¬ interior s) : GridGreen.lastStep p b s = 0 := by
  simp [GridGreen.lastStep, hni]

lemma conv_eq_of_isSolution (p : Move → ℝ) (b f : Point → ℝ)
    (hf : IsSolution (fun _ => p) b f) :
    ∀ (n : ℕ) (s : Point), interior s → height s ≤ n →
      f s = ∑ d ∈ Finset.Iic s, GridGreen.green p d * GridGreen.lastStep p b (s - d)
  | 0, s, hi, hs => by
      exfalso
      exact not_interior_of_height_eq_zero (by omega) hi
  | n + 1, s, hi, hs => by
      have hsplit : Finset.Iic s = insert (0, 0, 0) ((Finset.Iic s).erase (0, 0, 0)) := by
        refine (Finset.insert_erase ?_).symm
        rw [Finset.mem_Iic]
        exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
      have hconv_decomp :
          ∑ d ∈ Finset.Iic s, GridGreen.green p d * GridGreen.lastStep p b (s - d) =
            GridGreen.lastStep p b s +
              ∑ d ∈ (Finset.Iic s).erase (0, 0, 0),
                (∑ m : Move, if step m ≤ d then
                  p m * GridGreen.green p (d - step m) else 0) *
                  GridGreen.lastStep p b (s - d) := by
        conv_lhs => rw [hsplit]
        rw [Finset.sum_insert (Finset.notMem_erase _ _), green_zero, one_mul]
        have hsub0 : s - (0, 0, 0) = s := by ext <;> simp
        rw [hsub0]
        congr 1
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [green_succ p (Finset.ne_of_mem_erase hd)]
      rw [hconv_decomp]
      simp_rw [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      have hswap : ∀ m : Move,
          ∑ d ∈ (Finset.Iic s).erase (0, 0, 0),
            (if step m ≤ d then
              p m * GridGreen.green p (d - step m) * GridGreen.lastStep p b (s - d) else 0) =
          if interior (retreat s m) then p m * f (retreat s m) else 0 := by
        intro m
        have hms : step m ≤ s := step_le_of_interior hi m
        by_cases hri : interior (retreat s m)
        · rw [if_pos hri]
          have hm_pos : step m ≠ (0, 0, 0) := by
            intro heq
            have := height_step_pos m
            simp [heq, height] at this
          have hbij :
              ∑ d ∈ (Finset.Iic s).erase (0, 0, 0),
                (if step m ≤ d then
                  p m * GridGreen.green p (d - step m) * GridGreen.lastStep p b (s - d) else 0) =
              ∑ d' ∈ Finset.Iic (retreat s m),
                p m * (GridGreen.green p d' * GridGreen.lastStep p b (retreat s m - d')) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun d _ => d - step m) ?_ ?_ ?_ ?_
            · intro d hd
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Iic] at hd
              rw [Finset.mem_Iic, retreat_eq_sub]
              exact tsub_le_tsub_right hd.1.2 (step m)
            · intro d1 hd1 d2 hd2 heq
              simp only [Finset.mem_filter] at hd1 hd2
              calc d1 = (d1 - step m) + step m := (tsub_add_cancel_of_le hd1.2).symm
                _ = (d2 - step m) + step m := by rw [heq]
                _ = d2 := tsub_add_cancel_of_le hd2.2
            · intro d' hd'
              rw [Finset.mem_Iic, retreat_eq_sub] at hd'
              refine ⟨d' + step m, ?_, add_tsub_cancel_right _ _⟩
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Iic]
              refine ⟨⟨?_, ?_⟩, le_add_self⟩
              · intro heq
                apply hm_pos
                have heq1 := (Prod.ext_iff.mp heq).1
                have heq2 := (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).1
                have heq3 := (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).2
                simp only [Prod.fst_add, Prod.snd_add] at heq1 heq2 heq3
                ext <;> dsimp <;> omega
              · calc d' + step m ≤ (s - step m) + step m := add_le_add hd' le_rfl
                  _ = s := tsub_add_cancel_of_le hms
            · intro d hd
              simp only [Finset.mem_filter] at hd
              have hsub : s - d = retreat s m - (d - step m) := by
                rw [retreat_eq_sub]
                have h1 : step m ≤ d := hd.2
                have h2 : d ≤ s := Finset.mem_Iic.mp (Finset.mem_of_mem_erase hd.1)
                rcases h1 with ⟨m1, m2, m3⟩
                rcases h2 with ⟨d1, d2, d3⟩
                ext <;> simp <;> omega
              rw [hsub]
              ring
          rw [hbij, ← Finset.mul_sum]
          have hm_ht : height (retreat s m) ≤ n := by
            have := height_retreat_le_pred hi m
            omega
          rw [← conv_eq_of_isSolution p b f hf n (retreat s m) hri hm_ht]
        · rw [if_neg hri]
          refine Finset.sum_eq_zero fun d hd => ?_
          split_ifs with hmd
          · have hnot : ¬ interior (s - d) := by
              intro hsd
              apply hri
              rw [retreat_eq_sub]
              rcases hmd with ⟨m1, m2, m3⟩
              rcases hsd with ⟨hsd1, hsd2, hsd3⟩
              exact ⟨lt_of_lt_of_le hsd1 (Nat.sub_le_sub_left m1 s.1),
                     lt_of_lt_of_le hsd2 (Nat.sub_le_sub_left m2 s.2.1),
                     lt_of_lt_of_le hsd3 (Nat.sub_le_sub_left m3 s.2.2)⟩
            rw [lastStep_eq_zero_of_not_interior p b hnot, mul_zero]
          · rfl
      simp_rw [hswap]
      simp only [GridGreen.lastStep, if_pos hi]
      rw [← Finset.sum_add_distrib, hf.2 s hi]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hri : interior (retreat s m)
      · simp [hri]
      · simp [hri, hf.1 _ hri]

lemma part4 (p : Move → ℝ) (b f : Point → ℝ)
    (hf : IsSolution (fun _ => p) b f) (s : Point) (hs : interior s) :
    f s = ∑ d ∈ Finset.Iic s, GridGreen.green p d * GridGreen.lastStep p b (s - d) :=
  conv_eq_of_isSolution p b f hf (height s) s hs le_rfl

/-! ## Section 6: Conjuncts 6 and 7 - Bounded affine functions on boxes and octant -/

lemma abs_mul_nat_le_of_bounds {a L : ℝ} (_hL : 0 ≤ L)
    (hb : ∀ n : ℕ, |a * (n : ℝ)| ≤ L) : a = 0 := by
  by_contra hne
  have ha : 0 < |a| := abs_pos.mpr hne
  obtain ⟨n, hn⟩ := exists_nat_gt (L / |a|)
  have hbn := hb n
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [abs_mul, abs_of_nonneg hn0] at hbn
  have h1 : L < |a| * (n : ℝ) := (div_lt_iff₀' ha).mp hn
  linarith

lemma part6 (c : ℝ) (a : ℝ × ℝ × ℝ)
    (hb : ∀ s, interior s → 0 ≤ GridAffine.affine c a s ∧ GridAffine.affine c a s ≤ 1) :
    a = (0, 0, 0) := by
  have hbase := hb (1, 1, 1) ⟨by decide, by decide, by decide⟩
  have ha1 : a.1 = 0 := by
    apply abs_mul_nat_le_of_bounds (L := 1) zero_le_one
    intro n
    have hn := hb (n + 1, 1, 1) ⟨by omega, by simp, by simp⟩
    simp only [GridAffine.affine, Nat.cast_add, Nat.cast_one] at hbase hn
    rw [abs_le]
    constructor <;> linarith
  have ha2 : a.2.1 = 0 := by
    apply abs_mul_nat_le_of_bounds (L := 1) zero_le_one
    intro n
    have hn := hb (1, n + 1, 1) ⟨by simp, by dsimp; omega, by simp⟩
    simp only [GridAffine.affine, Nat.cast_add, Nat.cast_one] at hbase hn
    rw [abs_le]
    constructor <;> linarith
  have ha3 : a.2.2 = 0 := by
    apply abs_mul_nat_le_of_bounds (L := 1) zero_le_one
    intro n
    have hn := hb (1, 1, n + 1) ⟨by simp, by simp, by dsimp; omega⟩
    simp only [GridAffine.affine, Nat.cast_add, Nat.cast_one] at hbase hn
    rw [abs_le]
    constructor <;> linarith
  rcases a with ⟨x, y, z⟩
  simp_all

lemma mul_nat_le_ite {a : ℝ} {x t : ℕ} (hx1 : 1 ≤ x) (hxt : x ≤ t) :
    a * (x : ℝ) ≤ a * ((if 0 ≤ a then t else 1 : ℕ) : ℝ) := by
  have hx1' : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
  have hxt' : (x : ℝ) ≤ (t : ℝ) := by exact_mod_cast hxt
  split_ifs with ha
  · exact mul_le_mul_of_nonneg_left hxt' ha
  · have ha' : a ≤ 0 := le_of_not_ge ha
    simp only [Nat.cast_one]
    exact mul_le_mul_of_nonpos_left hx1' ha'

lemma mul_nat_ite_le {a : ℝ} {x t : ℕ} (hx1 : 1 ≤ x) (hxt : x ≤ t) :
    a * ((if 0 ≤ a then 1 else t : ℕ) : ℝ) ≤ a * (x : ℝ) := by
  have hx1' : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
  have hxt' : (x : ℝ) ≤ (t : ℝ) := by exact_mod_cast hxt
  split_ifs with ha
  · simp only [Nat.cast_one]
    exact mul_le_mul_of_nonneg_left hx1' ha
  · have ha' : a ≤ 0 := le_of_not_ge ha
    exact mul_le_mul_of_nonpos_left hxt' ha'

lemma part7 (top : Point) (htop : interior top) (c : ℝ) (a : ℝ × ℝ × ℝ) (l h : ℝ) :
    (∀ s, GridAffine.inBox top s → l ≤ GridAffine.affine c a s ∧ GridAffine.affine c a s ≤ h) ↔
      (∀ s, GridAffine.corner top s → l ≤ GridAffine.affine c a s ∧ GridAffine.affine c a s ≤ h) := by
  constructor
  · intro hbox s hs
    apply hbox s
    rcases hs with ⟨h1, h2, h3⟩
    rcases htop with ⟨t1, t2, t3⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega
  · intro hcorner s hs
    rcases hs with ⟨⟨hx1, hy1, hz1⟩, hxt, hyt, hzt⟩
    let smax : Point :=
      (if 0 ≤ a.1 then top.1 else 1,
       if 0 ≤ a.2.1 then top.2.1 else 1,
       if 0 ≤ a.2.2 then top.2.2 else 1)
    let smin : Point :=
      (if 0 ≤ a.1 then 1 else top.1,
       if 0 ≤ a.2.1 then 1 else top.2.1,
       if 0 ≤ a.2.2 then 1 else top.2.2)
    have hmax_c : GridAffine.corner top smax := by
      dsimp [smax]
      refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> simp
    have hmin_c : GridAffine.corner top smin := by
      dsimp [smin]
      refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> simp
    have hs_le_max : GridAffine.affine c a s ≤ GridAffine.affine c a smax := by
      unfold GridAffine.affine
      have e1 := mul_nat_le_ite hx1 hxt (a := a.1)
      have e2 := mul_nat_le_ite hy1 hyt (a := a.2.1)
      have e3 := mul_nat_le_ite hz1 hzt (a := a.2.2)
      linarith
    have hmin_le_s : GridAffine.affine c a smin ≤ GridAffine.affine c a s := by
      unfold GridAffine.affine
      have e1 := mul_nat_ite_le hx1 hxt (a := a.1)
      have e2 := mul_nat_ite_le hy1 hyt (a := a.2.1)
      have e3 := mul_nat_ite_le hz1 hzt (a := a.2.2)
      linarith
    exact ⟨(hcorner smin hmin_c).1.trans hmin_le_s, hs_le_max.trans (hcorner smax hmax_c).2⟩

end OMA.P_mo_126796

/-- Solves all seven parts of the downward lattice recurrence problem (`OMA.S_mo_126796.main`). -/
theorem OMA.solution : type_of% @OMA.S_mo_126796.main :=
  ⟨OMA.P_mo_126796.part1,
   fun p b f hf s => ⟨OMA.P_mo_126796.part2a p b f hf (OMA.S_mo_126796.GridWalk.height s) s (Or.inr le_rfl),
     OMA.P_mo_126796.part2b p b f hf s,
     OMA.P_mo_126796.part2c p b f hf s⟩,
   OMA.P_mo_126796.part3,
   OMA.P_mo_126796.part4,
   OMA.P_mo_126796.part5,
   OMA.P_mo_126796.part6,
   OMA.P_mo_126796.part7⟩
