import OMAStatements.S_mo_278622
import Mathlib

open Polynomial OMA.S_mo_278622 in
theorem mg278622_succ_bounds (b₀ b₁ : ℝ) (u : ℕ) :
    0 ≤ success b₀ b₁ u ∧ success b₀ b₁ u ≤ 1 := by
  unfold success
  have h := Real.exp_pos (-(b₀ + b₁ * u))
  constructor
  · positivity
  · rw [div_le_one (by linarith)]; linarith

open Polynomial OMA.S_mo_278622 in
theorem mg278622_tr_nonneg (M : ℕ) (b₀ b₁ : ℝ) (u v : ℕ) : 0 ≤ transition M b₀ b₁ u v := by
  obtain ⟨h1, h2⟩ := mg278622_succ_bounds b₀ b₁ u
  unfold transition
  split_ifs
  · have : 0 ≤ 1 - success b₀ b₁ u := by linarith
    positivity
  · exact le_refl _

open Polynomial OMA.S_mo_278622 in
theorem mg278622_mass_nonneg (M : ℕ) (b₀ b₁ : ℝ) (t v : ℕ) : 0 ≤ mass M b₀ b₁ t v := by
  induction t generalizing v with
  | zero => simp only [mass]; split_ifs <;> norm_num
  | succ t ih =>
    simp only [mass]
    exact Finset.sum_nonneg fun u _ => mul_nonneg (ih u) (mg278622_tr_nonneg M b₀ b₁ u v)

open Polynomial OMA.S_mo_278622 in
theorem mg278622_tr_row (M : ℕ) (b₀ b₁ : ℝ) (u : ℕ) (hu : u ≤ M) :
    ∑ v ∈ Finset.range (M+1), transition M b₀ b₁ u v = 1 := by
  rw [← Finset.sum_range_add_sum_Ico _ (show u ≤ M+1 by omega), Finset.sum_Ico_eq_sum_range]
  have h0 : ∑ v ∈ Finset.range u, transition M b₀ b₁ u v = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    simp only [Finset.mem_range] at hv
    unfold transition
    rw [if_neg (by omega)]
  rw [h0, zero_add]
  have h1 : ∀ k ∈ Finset.range (M+1-u), transition M b₀ b₁ u (u+k) =
      success b₀ b₁ u ^ k * (1 - success b₀ b₁ u) ^ (M - u - k) * ((M-u).choose k : ℝ) := by
    intro k hk
    simp only [Finset.mem_range] at hk
    unfold transition
    rw [if_pos (by omega)]
    have e1 : u + k - u = k := by omega
    have e2 : M - (u+k) = M - u - k := by omega
    rw [e1, e2]; ring
  rw [Finset.sum_congr rfl h1, show M + 1 - u = M - u + 1 by omega, ← add_pow]
  simp

open Polynomial OMA.S_mo_278622 in
theorem mg278622_mass_sum (M : ℕ) (b₀ b₁ : ℝ) (t : ℕ) :
    ∑ v ∈ Finset.range (M+1), mass M b₀ b₁ t v = 1 := by
  induction t with
  | zero => simp [mass]
  | succ t ih =>
    have e : ∀ v ∈ Finset.range (M+1), mass M b₀ b₁ (t+1) v =
        ∑ u ∈ Finset.range (M+1), mass M b₀ b₁ t u * transition M b₀ b₁ u v := by
      intro v hv
      simp only [Finset.mem_range] at hv
      simp only [mass]
      apply Finset.sum_subset
      · intro u; simp only [Finset.mem_range]; omega
      · intro u _ hu
        simp only [Finset.mem_range] at hu
        unfold transition
        rw [if_neg (by omega), mul_zero]
    rw [Finset.sum_congr rfl e, Finset.sum_comm, ← ih]
    apply Finset.sum_congr rfl
    intro u hu
    simp only [Finset.mem_range] at hu
    rw [← Finset.mul_sum, mg278622_tr_row M b₀ b₁ u (by omega), mul_one]

open Polynomial OMA.S_mo_278622 in
theorem mg278622_mat (M m : ℕ) (b₀ b₁ : ℝ) (t : ℕ) (v : Fin (m+1)) :
    mass M b₀ b₁ t v =
      ((Matrix.of fun i j : Fin (m+1) => transition M b₀ b₁ i j) ^ t) 0 v := by
  induction t generalizing v with
  | zero =>
    rcases v with ⟨v, hv⟩
    cases v <;> simp [mass, Matrix.one_apply, Fin.ext_iff]
  | succ t ih =>
    have hv := v.isLt
    rw [pow_succ, Matrix.mul_apply]
    simp only [mass, Matrix.of_apply, ← ih]
    rw [Fin.sum_univ_eq_sum_range (fun u => mass M b₀ b₁ t u * transition M b₀ b₁ u v)]
    apply Finset.sum_subset
    · intro u; simp only [Finset.mem_range]; omega
    · intro u _ hu
      simp only [Finset.mem_range] at hu
      unfold transition
      rw [if_neg (by omega), mul_zero]

open Polynomial OMA.S_mo_278622 in
theorem mg278622_run_dvd (P : ℝ[X]) (t : ℕ) : P ∣ X^t - (binaryRun P t).1 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    cases t with
    | zero => simp [binaryRun]
    | succ t =>
      obtain ⟨q, hq⟩ := ih ((t+1)/2) (by omega)
      rw [binaryRun]
      dsimp only
      have e : (X : ℝ[X])^(t+1) = (X^((t+1)/2))^2 * X^((t+1)%2) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have hm := modByMonic_add_div ((binaryRun P ((t+1)/2)).1^2 * X^((t+1)%2)) P
      exact ⟨q * (X^((t+1)/2) + (binaryRun P ((t+1)/2)).1) * X^((t+1)%2) +
        ((binaryRun P ((t+1)/2)).1^2 * X^((t+1)%2)) /ₘ P, by
          linear_combination e + (X^((t+1)/2) + (binaryRun P ((t+1)/2)).1) * X^((t+1)%2) * hq
            - hm⟩

open Polynomial OMA.S_mo_278622 in
theorem mg278622_run_cnt (P : ℝ[X]) (t : ℕ) :
    (binaryRun P t).2 = if t = 0 then 0 else t.log2 + 1 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    cases t with
    | zero => simp [binaryRun]
    | succ t =>
      rw [binaryRun]
      dsimp only
      rw [ih ((t+1)/2) (by omega), Nat.log2_def (t+1)]
      split_ifs <;> omega

open Polynomial OMA.S_mo_278622 in
theorem OMA.solution : type_of% @OMA.S_mo_278622.main := by
  intro M m hm b₀ b₁ t
  refine ⟨mg278622_mass_nonneg M b₀ b₁ t, mg278622_mass_sum M b₀ b₁ t, ?_⟩
  intro P R
  let A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := Matrix.of fun i j => transition M b₀ b₁ i j
  have hPA : P = A.charpoly := by
    rw [Matrix.charpoly_of_isUpperTriangular]
    · show characteristic M m b₀ b₁ = _
      unfold characteristic
      apply Finset.prod_congr rfl
      intro u _
      have hu := u.isLt
      congr 2
      show _ = transition M b₀ b₁ u u
      unfold transition
      rw [if_pos ⟨le_refl _, by omega⟩]
      simp
    · intro i j hij
      have h' : (j : ℕ) < i := hij
      show transition M b₀ b₁ i j = 0
      unfold transition
      rw [if_neg (by omega)]
  have hmon : P.Monic := hPA ▸ A.charpoly_monic
  have hdeg : P.natDegree = m+1 := by rw [hPA, Matrix.charpoly_natDegree_eq_dim]; simp
  have hRdeg : R.natDegree ≤ m := by
    show (binaryRun P t).1.natDegree ≤ m
    cases t with
    | zero => simp [binaryRun]
    | succ t =>
      rw [binaryRun]
      dsimp only
      have := natDegree_modByMonic_lt ((binaryRun P ((t+1)/2)).1^2 * X^((t+1)%2)) hmon
        (by intro h; rw [h] at hdeg; simp at hdeg)
      omega
  refine ⟨hRdeg, ?_, mg278622_run_cnt P t⟩
  have hmass : ∀ s, mass M b₀ b₁ s m = (A^s) 0 (Fin.last m) := fun s => by
    have := mg278622_mat M m b₀ b₁ s (Fin.last m); simpa using this
  obtain ⟨q, hq⟩ := mg278622_run_dvd P t
  have hAR : A^t = aeval A R := by
    have h1 : aeval A ((X : ℝ[X])^t) = aeval A R + aeval A P * aeval A q := by
      rw [← map_mul, ← map_add]; congr 1; rw [← hq]
      show X^t = (binaryRun P t).1 + (X^t - (binaryRun P t).1); ring
    rw [hPA, Matrix.aeval_self_charpoly, zero_mul, add_zero] at h1
    simpa using h1
  rw [hmass t, hAR, aeval_eq_sum_range' (n := m+1) (by omega), Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.smul_apply, hmass j, smul_eq_mul]
