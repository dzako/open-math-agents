import OMAStatements.S_mo_300511
import Mathlib

/-!
# Proof for MathOverflow 300511: Second Euler derivative of `s_λ(x, x⁻¹, 1, ..., 1)` at `x = 1`

We prove `OMA.S_mo_300511.main` by structural induction on `r`:
1. `Antitone` is preserved by `child p c`, and `child p c 0 ≤ p 0`.
2. For `x ≠ 0`, `tableauSchur (r + 2) (letters x x⁻¹ r) p` expands via `multiplicity d r p` into a
   finite nonnegative integer linear combination of symmetric Laurent polynomials
   `baseTerm d x = ∑ k ∈ range (d + 1), x ^ (2 * k - d : ℤ)`.
3. Evaluating `(x * d/dx)^2` at `x = 1` on `x ^ m` gives `m ^ 2`, and
   `∑ k ∈ range (d + 1), (2 * k - d)^2 = 2 * (d + 2).choose 3`.
-/

namespace OMA.P_mo_300511

open OMA.S_mo_300511
open Finset

private lemma antitone_child {n : ℕ} {p : Fin (n + 1) → ℕ} (hp : Antitone p)
    (c : Extensions p) : Antitone (child p c) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hle1 : p j.succ ≤ child p c j := Nat.le_add_right _ _
    have hle2 : child p c j ≤ p j.castSucc := by
      have h1 : p j.succ ≤ p j.castSucc := hp (Fin.castSucc_le_succ j)
      have h2 : (c j).val ≤ p j.castSucc - p j.succ := Nat.le_of_lt_succ (c j).isLt
      change p j.succ + (c j).val ≤ p j.castSucc
      omega
    have hle3 : p j.castSucc ≤ p i.succ := by
      refine hp ?_
      change i.val + 1 ≤ j.val
      exact hlt
    have hle4 : p i.succ ≤ child p c i := Nat.le_add_right _ _
    exact le_trans hle2 (le_trans hle3 hle4)

private lemma child_zero_le {n : ℕ} {p : Fin (n + 2) → ℕ} (hp : Antitone p)
    (c : Extensions p) : child p c 0 ≤ p 0 := by
  have h1 : p (0 : Fin (n + 1)).succ ≤ p (0 : Fin (n + 1)).castSucc :=
    hp (Fin.castSucc_le_succ 0)
  have h2 : (c 0).val ≤ p (0 : Fin (n + 1)).castSucc - p (0 : Fin (n + 1)).succ :=
    Nat.le_of_lt_succ (c 0).isLt
  change p (0 : Fin (n + 1)).succ + (c 0).val ≤ p (0 : Fin (n + 1)).castSucc
  omega

private lemma multiplicity_eq_zero_of_lt {d : ℕ} :
    ∀ (r : ℕ) (p : Fin (r + 2) → ℕ), Antitone p → p 0 < d →
      S_mo_300511.multiplicity d r p = 0
  | 0, p, _, hlt => by
      rw [S_mo_300511.multiplicity, if_neg]
      omega
  | r + 1, p, hp, hlt => by
      rw [S_mo_300511.multiplicity]
      refine Finset.sum_eq_zero fun c _ => ?_
      exact multiplicity_eq_zero_of_lt r (child p c) (antitone_child hp c)
        (lt_of_le_of_lt (child_zero_le hp c) hlt)

private noncomputable def baseTerm (d : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range (d + 1), x ^ ((2 * (k : ℤ) - (d : ℤ)))

private lemma tableauSchur_one (x : Fin 1 → ℝ) (q : Fin 1 → ℕ) :
    tableauSchur 1 x q = x 0 ^ q 0 := by
  simp [tableauSchur, Fin.last]

private lemma tableauSchur_two {x y : ℝ} (p : Fin 2 → ℕ) (hp : Antitone p) :
    tableauSchur 2 ![x, y] p =
      ∑ k ∈ range (p 0 - p 1 + 1), x ^ (p 1 + k) * y ^ (p 0 - k) := by
  rw [tableauSchur]
  let eExt : Extensions p ≃ Fin (p 0 - p 1 + 1) :=
    { toFun := fun c => c 0
      invFun := fun k i => Fin.cast (by fin_cases i; rfl) k
      left_inv := fun c => by ext i; fin_cases i; rfl
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv eExt _ (fun k => x ^ (p 1 + k.val) * y ^ (p 0 - k.val))]
  · rw [← Fin.sum_univ_eq_sum_range (fun k => x ^ (p 1 + k) * y ^ (p 0 - k)) (p 0 - p 1 + 1)]
  · intro c
    have hc : (c 0).val ≤ p 0 - p 1 := Nat.le_of_lt_succ (c 0).isLt
    have hp10 : p 1 ≤ p 0 := hp (by decide)
    rw [tableauSchur_one]
    have h1 : (∑ i : Fin 2, p i) - ∑ i : Fin 1, child p c i = p 0 - (c 0).val := by
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, child, Fin.succ_zero_eq_one, Fin.isValue]
      omega
    have hx0 : (![x, y] : Fin 2 → ℝ) (Fin.castSucc 0) = x := by simp
    have hy1 : (![x, y] : Fin 2 → ℝ) (Fin.last 1) = y := by simp
    have hchild : child p c 0 = p 1 + (c 0).val := by simp [child, Fin.succ_zero_eq_one]
    rw [h1, hx0, hy1, hchild]
    rfl

private lemma tableauSchur_two_baseTerm {x : ℝ} (hx : x ≠ 0) (p : Fin 2 → ℕ) (hp : Antitone p) :
    tableauSchur 2 (letters x x⁻¹ 0) p = baseTerm (p 0 - p 1) x := by
  change tableauSchur 2 ![x, x⁻¹] p = baseTerm (p 0 - p 1) x
  rw [tableauSchur_two p hp, baseTerm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ p 0 - p 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hp10 : p 1 ≤ p 0 := hp (by decide)
  rw [← zpow_natCast x (p 1 + k), ← zpow_natCast x⁻¹ (p 0 - k), inv_zpow, ← zpow_neg,
    ← zpow_add₀ hx]
  congr 1
  omega

private lemma letters_snoc_castSucc {K : Type*} [One K] (x y : K) (r : ℕ) :
    (fun i : Fin (r + 2) => letters x y (r + 1) i.castSucc) = letters x y r := by
  ext i
  simp [letters]

private lemma letters_snoc_last {K : Type*} [One K] (x y : K) (r : ℕ) :
    letters x y (r + 1) (Fin.last (r + 2)) = 1 := by
  simp [letters]

private lemma tableauSchur_eq_multiplicity_sum {x : ℝ} (hx : x ≠ 0) :
    ∀ (r : ℕ) (p : Fin (r + 2) → ℕ), Antitone p →
      tableauSchur (r + 2) (letters x x⁻¹ r) p =
        ∑ d ∈ range (p 0 + 1), (S_mo_300511.multiplicity d r p : ℝ) * baseTerm d x
  | 0, p, hp => by
      rw [tableauSchur_two_baseTerm hx p hp]
      have hmem : p 0 - p 1 ∈ range (p 0 + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))
      rw [Finset.sum_eq_single (p 0 - p 1)]
      · simp [S_mo_300511.multiplicity]
      · intro d _ hne
        rw [S_mo_300511.multiplicity, if_neg hne.symm]
        simp
      · intro hnot
        exact absurd hmem hnot
  | r + 1, p, hp => by
      change (∑ c : Extensions p,
        tableauSchur (r + 2) (fun i => letters x x⁻¹ (r + 1) i.castSucc) (child p c) *
          letters x x⁻¹ (r + 1) (Fin.last (r + 2)) ^ ((∑ i, p i) - ∑ i, child p c i)) = _
      simp only [letters_snoc_castSucc, letters_snoc_last, one_pow, mul_one]
      have ih : ∀ c : Extensions p,
          tableauSchur (r + 2) (letters x x⁻¹ r) (child p c) =
            ∑ d ∈ range (p 0 + 1), (S_mo_300511.multiplicity d r (child p c) : ℝ) * baseTerm d x := by
        intro c
        rw [tableauSchur_eq_multiplicity_sum hx r (child p c) (antitone_child hp c)]
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (child_zero_le hp c))) ?_
        intro d _ hd_not
        have hlt : child p c 0 < d := by
          simpa [Finset.mem_range, Nat.lt_succ_iff] using hd_not
        simp [multiplicity_eq_zero_of_lt r (child p c) (antitone_child hp c) hlt]
      simp_rw [ih]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_mul, S_mo_300511.multiplicity]
      push_cast
      rfl

private lemma hasDerivAt_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using hasDerivAt_const x (0 : ℝ)
  | insert a s ha ih =>
      have hsub : ∀ i ∈ s, HasDerivAt (f i) (f' i) x :=
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have ha_deriv : HasDerivAt (f a) (f' a) x := hf a (Finset.mem_insert_self a s)
      simp_rw [Finset.sum_insert ha]
      exact ha_deriv.add (ih hsub)

private lemma hasDerivAt_zpow_mul {m : ℤ} {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => t ^ m) ((m : ℝ) * x ^ (m - 1)) x := by
  cases m with
  | ofNat k =>
      have hfn : (fun t : ℝ => t ^ (Int.ofNat k)) = fun t : ℝ => t ^ k :=
        funext fun t => zpow_natCast t k
      rw [hfn]
      have hd := hasDerivAt_pow k x
      rcases k with _ | k
      · simpa using hd
      · simpa [← zpow_natCast] using hd
  | negSucc k =>
      have hfn : (fun t : ℝ => t ^ (Int.negSucc k)) = fun t : ℝ => (t ^ (k + 1))⁻¹ := by
        ext t
        rw [Int.negSucc_eq, show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by push_cast; rfl,
          zpow_neg, zpow_natCast]
      rw [hfn]
      have hp : x ^ (k + 1) ≠ 0 := pow_ne_zero _ hx
      have hd := (hasDerivAt_pow (k + 1) x).inv hp
      refine hd.congr_deriv ?_
      have hk1 : (Int.negSucc k : ℝ) = -((k : ℝ) + 1) := by
        rw [Int.negSucc_eq]
        push_cast
        ring
      have hpow : x ^ (Int.negSucc k - 1) = (x ^ (k + 2))⁻¹ := by
        rw [Int.negSucc_eq, show -((k : ℤ) + 1) - 1 = -((k + 2 : ℕ) : ℤ) by push_cast; ring,
          zpow_neg, zpow_natCast]
      rw [hk1, hpow, Nat.add_sub_cancel]
      push_cast
      field_simp [hx]
      ring

private lemma euler_sum_baseTerm {r : ℕ} {p : Fin (r + 2) → ℕ} {x : ℝ} (hx : x ≠ 0) :
    euler (fun t => ∑ d ∈ range (p 0 + 1), (S_mo_300511.multiplicity d r p : ℝ) * baseTerm d t) x =
      ∑ d ∈ range (p 0 + 1), (S_mo_300511.multiplicity d r p : ℝ) *
        (∑ k ∈ range (d + 1), ((2 * (k : ℤ) - (d : ℤ) : ℤ) : ℝ) * x ^ (2 * (k : ℤ) - (d : ℤ))) := by
  have hderiv_term : ∀ d ∈ range (p 0 + 1),
      HasDerivAt (fun t => (S_mo_300511.multiplicity d r p : ℝ) * baseTerm d t)
        ((S_mo_300511.multiplicity d r p : ℝ) *
          (∑ k ∈ range (d + 1), ((2 * (k : ℤ) - (d : ℤ) : ℤ) : ℝ) * x ^ ((2 * (k : ℤ) - (d : ℤ)) - 1))) x :=
    fun d _ => (hasDerivAt_finset_sum (range (d + 1)) fun k _ =>
      hasDerivAt_zpow_mul (m := 2 * (k : ℤ) - (d : ℤ)) hx).const_mul _
  have hderiv : HasDerivAt
      (fun t => ∑ d ∈ range (p 0 + 1), (S_mo_300511.multiplicity d r p : ℝ) * baseTerm d t)
      (∑ d ∈ range (p 0 + 1), (S_mo_300511.multiplicity d r p : ℝ) *
        (∑ k ∈ range (d + 1), ((2 * (k : ℤ) - (d : ℤ) : ℤ) : ℝ) * x ^ ((2 * (k : ℤ) - (d : ℤ)) - 1))) x :=
    hasDerivAt_finset_sum (range (p 0 + 1)) hderiv_term
  rw [euler, hderiv.deriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← mul_assoc, mul_comm x _, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  calc
    x * (((2 * (k : ℤ) - (d : ℤ) : ℤ) : ℝ) * x ^ ((2 * (k : ℤ) - (d : ℤ)) - 1))
        = ((2 * (k : ℤ) - (d : ℤ) : ℤ) : ℝ) * (x ^ (1 : ℤ) * x ^ ((2 * (k : ℤ) - (d : ℤ)) - 1)) := by
            rw [zpow_one]; ring
    _ = ((2 * (k : ℤ) - (d : ℤ) : ℤ) : ℝ) * x ^ (2 * (k : ℤ) - (d : ℤ)) := by
            rw [← zpow_add₀ hx, add_sub_cancel]

private lemma sum_range_id_int (d : ℕ) :
    2 * (∑ k ∈ range (d + 1), (k : ℤ)) = (d : ℤ) * ((d : ℤ) + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring

private lemma sum_range_sq_int (d : ℕ) :
    6 * (∑ k ∈ range (d + 1), (k : ℤ) ^ 2) = (d : ℤ) * ((d : ℤ) + 1) * (2 * (d : ℤ) + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring

private lemma sum_base_sq_eq_choose (d : ℕ) :
    ∑ k ∈ range (d + 1), ((2 * (k : ℤ) - (d : ℤ) : ℤ) : ℝ) ^ 2 = 2 * ((d + 2).choose 3 : ℝ) := by
  have hz : ∑ k ∈ range (d + 1), (2 * (k : ℤ) - (d : ℤ)) ^ 2 =
      2 * ((d + 2).choose 3 : ℤ) := by
    have hexpand : ∑ k ∈ range (d + 1), (2 * (k : ℤ) - (d : ℤ)) ^ 2 =
        4 * (∑ k ∈ range (d + 1), (k : ℤ) ^ 2) - 4 * (d : ℤ) * (∑ k ∈ range (d + 1), (k : ℤ)) +
          ((d : ℤ) + 1) * (d : ℤ) ^ 2 := by
      have h1 : ∀ k ∈ range (d + 1),
          (2 * (k : ℤ) - (d : ℤ)) ^ 2 = 4 * (k : ℤ) ^ 2 - 4 * (d : ℤ) * (k : ℤ) + (d : ℤ) ^ 2 := by
        intro k _; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    have h6 : 6 * (∑ k ∈ range (d + 1), (2 * (k : ℤ) - (d : ℤ)) ^ 2) =
        2 * (d : ℤ) * ((d : ℤ) + 1) * ((d : ℤ) + 2) := by
      have hsq := sum_range_sq_int d
      have hid := sum_range_id_int d
      calc
        6 * (∑ k ∈ range (d + 1), (2 * (k : ℤ) - (d : ℤ)) ^ 2)
            = 4 * (6 * ∑ k ∈ range (d + 1), (k : ℤ) ^ 2) -
                12 * (d : ℤ) * (2 * ∑ k ∈ range (d + 1), (k : ℤ)) +
                6 * ((d : ℤ) + 1) * (d : ℤ) ^ 2 := by
                rw [hexpand]; ring
        _ = 4 * ((d : ℤ) * ((d : ℤ) + 1) * (2 * (d : ℤ) + 1)) -
              12 * (d : ℤ) * ((d : ℤ) * ((d : ℤ) + 1)) +
              6 * ((d : ℤ) + 1) * (d : ℤ) ^ 2 := by
              rw [hsq, hid]
        _ = 2 * (d : ℤ) * ((d : ℤ) + 1) * ((d : ℤ) + 2) := by ring
    have hch : 6 * ((d + 2).choose 3 : ℤ) = (d : ℤ) * ((d : ℤ) + 1) * ((d : ℤ) + 2) := by
      have hnat : 6 * ((d + 2).choose 3) = d * (d + 1) * (d + 2) := by
        rcases d with _ | d
        · decide
        · have hd := Nat.descFactorial_eq_factorial_mul_choose (d + 3) 3
          have hdesc : (d + 3).descFactorial 3 = (d + 3) * (d + 2) * (d + 1) := by
            simp [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_assoc]
            ring
          have hfac : Nat.factorial 3 = 6 := by decide
          rw [hfac] at hd
          have hcomm : (d + 3) * (d + 2) * (d + 1) = (d + 1) * (d + 2) * (d + 3) := by ring
          linarith
      exact_mod_cast hnat
    linarith
  exact_mod_cast hz

private lemma main_body : ∀ (r : ℕ) (p : Fin (r + 2) → ℕ), Antitone p →
    euler (euler (fun x : ℝ => tableauSchur (r + 2) (letters x x⁻¹ r) p)) 1 / 2 =
      ((∑ d ∈ range (p 0 + 1), S_mo_300511.multiplicity d r p * (d + 2).choose 3 : ℕ) : ℝ) := by
  intro r p hp
  let F : ℝ → ℝ := fun x => ∑ d ∈ range (p 0 + 1), (S_mo_300511.multiplicity d r p : ℝ) * baseTerm d x
  let G : ℝ → ℝ := fun x => ∑ d ∈ range (p 0 + 1), (S_mo_300511.multiplicity d r p : ℝ) *
    (∑ k ∈ range (d + 1), ((2 * (k : ℤ) - (d : ℤ) : ℤ) : ℝ) * x ^ (2 * (k : ℤ) - (d : ℤ)))
  have hmem_nhds : {x : ℝ | x ≠ 0} ∈ nhds (1 : ℝ) :=
    isOpen_ne.mem_nhds one_ne_zero
  have heq2 : euler (fun x : ℝ => tableauSchur (r + 2) (letters x x⁻¹ r) p) =ᶠ[nhds (1 : ℝ)] G := by
    filter_upwards [hmem_nhds] with x hx
    have hlocal : (fun t : ℝ => tableauSchur (r + 2) (letters t t⁻¹ r) p) =ᶠ[nhds x] F := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact tableauSchur_eq_multiplicity_sum hy r p hp
    have hderiv_eq : deriv (fun t : ℝ => tableauSchur (r + 2) (letters t t⁻¹ r) p) x = deriv F x :=
      hlocal.deriv_eq
    change x * deriv (fun t : ℝ => tableauSchur (r + 2) (letters t t⁻¹ r) p) x = G x
    rw [hderiv_eq]
    exact euler_sum_baseTerm hx
  have hderivG : HasDerivAt G
      (∑ d ∈ range (p 0 + 1), (S_mo_300511.multiplicity d r p : ℝ) *
        (∑ k ∈ range (d + 1), ((2 * (k : ℤ) - (d : ℤ) : ℤ) : ℝ) ^ 2)) 1 := by
    refine hasDerivAt_finset_sum (range (p 0 + 1)) fun d _ =>
      HasDerivAt.const_mul _ (hasDerivAt_finset_sum (range (d + 1)) fun k _ => ?_)
    have h1 := (hasDerivAt_zpow_mul (m := 2 * (k : ℤ) - (d : ℤ)) one_ne_zero).const_mul
      ((2 * (k : ℤ) - (d : ℤ) : ℤ) : ℝ)
    refine h1.congr_deriv ?_
    rw [one_zpow, mul_one, sq]
  rw [euler, heq2.deriv_eq, hderivG.deriv, one_mul]
  simp_rw [sum_base_sq_eq_choose]
  have hmul2 : ∑ d ∈ range (p 0 + 1), (S_mo_300511.multiplicity d r p : ℝ) * (2 * ((d + 2).choose 3 : ℝ)) =
      (∑ d ∈ range (p 0 + 1), (S_mo_300511.multiplicity d r p : ℝ) * ((d + 2).choose 3 : ℝ)) * 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => by ring
  rw [hmul2, mul_div_cancel_right₀ _ two_ne_zero]
  push_cast
  rfl

end OMA.P_mo_300511

theorem OMA.solution : type_of% @OMA.S_mo_300511.main :=
  OMA.P_mo_300511.main_body

