import OMAReductions.R_wpc_entropy_influence_conjecture_R2

-- The fourth-moment argument is the usual Boolean-cube hypercontractive estimate.
-- See Ryan O'Donnell, Analysis of Boolean Functions, Chapter 9.

namespace OMA.FourierLowDegree

open S_wpc_entropy_influence_conjecture R_wpc_entropy_influence_conjecture_R2
open scoped BigOperators

noncomputable def avg (n : ℕ) (g : (Fin n → Bool) → ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ x, g x

noncomputable def character {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ j ∈ S, sgn (x j)

noncomputable def coefficient {n : ℕ} (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  avg n (fun x => g x * character S x)

noncomputable def polynomial {n : ℕ} (a : Finset (Fin n) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ S, a S * character S x

lemma avg_add {n : ℕ} (g h : (Fin n → Bool) → ℝ) :
    avg n (fun x => g x + h x) = avg n g + avg n h := by
  simp [avg, Finset.sum_add_distrib, mul_add]

lemma avg_mul {n : ℕ} (c : ℝ) (g : (Fin n → Bool) → ℝ) :
    avg n (fun x => c * g x) = c * avg n g := by
  simp [avg, ← Finset.mul_sum]
  ring

lemma avg_nonneg {n : ℕ} {g : (Fin n → Bool) → ℝ} (h : ∀ x, 0 ≤ g x) :
    0 ≤ avg n g :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => h x)

lemma avg_split {n : ℕ} (i : Fin (n + 1)) (g : (Fin (n + 1) → Bool) → ℝ) :
    avg (n + 1) g =
      avg n (fun x => (g (Fin.insertNth i false x) + g (Fin.insertNth i true x)) / 2) := by
  unfold avg
  rw [sum_insertNth i, ← Finset.sum_div, pow_succ]
  ring

lemma cs_avg {n : ℕ} (g h : (Fin n → Bool) → ℝ) :
    avg n (fun x => g x * h x) ^ 2 ≤
      avg n (fun x => g x ^ 2) * avg n (fun x => h x ^ 2) := by
  unfold avg
  rw [mul_pow, mul_mul_mul_comm, ← pow_two]
  exact mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

lemma character_map {n : ℕ} (i : Fin (n + 1)) (S : Finset (Fin n)) (b : Bool)
    (x : Fin n → Bool) :
    character (S.map (Fin.succAboveEmb i)) (Fin.insertNth i b x) = character S x :=
  prod_map_succAbove i S b x

lemma character_insert_map {n : ℕ} (i : Fin (n + 1)) (S : Finset (Fin n)) (b : Bool)
    (x : Fin n → Bool) :
    character (insert i (S.map (Fin.succAboveEmb i))) (Fin.insertNth i b x) =
      sgn b * character S x := by
  unfold character
  rw [Finset.prod_insert (not_mem_map_succAbove i S), Fin.insertNth_apply_same,
    prod_map_succAbove]

lemma coefficient_map {n : ℕ} (i : Fin (n + 1)) (g : (Fin (n + 1) → Bool) → ℝ)
    (S : Finset (Fin n)) :
    coefficient g (S.map (Fin.succAboveEmb i)) =
      (coefficient (fun x => g (Fin.insertNth i false x)) S +
       coefficient (fun x => g (Fin.insertNth i true x)) S) / 2 := by
  unfold coefficient
  rw [avg_split i]
  simp_rw [character_map]
  unfold avg
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  ring

lemma coefficient_insert_map {n : ℕ} (i : Fin (n + 1)) (g : (Fin (n + 1) → Bool) → ℝ)
    (S : Finset (Fin n)) :
    coefficient g (insert i (S.map (Fin.succAboveEmb i))) =
      (coefficient (fun x => g (Fin.insertNth i false x)) S -
       coefficient (fun x => g (Fin.insertNth i true x)) S) / 2 := by
  unfold coefficient
  rw [avg_split i]
  simp only [character_insert_map, sgn, Bool.false_eq_true, if_false, if_true, one_mul, neg_mul,
    mul_neg, ← sub_eq_add_neg]
  unfold avg
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  ring

lemma parseval_real (n : ℕ) (g : (Fin n → Bool) → ℝ) :
    ∑ S, coefficient g S ^ 2 = avg n (fun x => g x ^ 2) := by
  induction n with
  | zero =>
    have hsets : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty S
    have hcube : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    simp only [coefficient, avg, hsets, hcube, Finset.sum_singleton, character,
      Finset.prod_empty, pow_zero, div_one, one_mul, mul_one]
  | succ n ih =>
    let i : Fin (n + 1) := 0
    rw [sum_finset_split_coord i, sum_filter_not_mem_eq_map i, avg_split i]
    simp_rw [coefficient_map i, coefficient_insert_map i]
    have hstep (a b : ℝ) : ((a + b) / 2) ^ 2 + ((a - b) / 2) ^ 2 =
        (a ^ 2 + b ^ 2) / 2 := by ring
    simp_rw [hstep, ← Finset.sum_div, Finset.sum_add_distrib, ih]
    unfold avg
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    ring

lemma polynomial_split {n : ℕ} (i : Fin (n + 1)) (a : Finset (Fin (n + 1)) → ℝ)
    (b : Bool) (x : Fin n → Bool) :
    polynomial a (Fin.insertNth i b x) =
      polynomial (fun S => a (S.map (Fin.succAboveEmb i))) x +
      sgn b * polynomial (fun S => a (insert i (S.map (Fin.succAboveEmb i)))) x := by
  unfold polynomial
  rw [sum_finset_split_coord i, sum_filter_not_mem_eq_map i, Finset.sum_add_distrib, Finset.mul_sum]
  simp_rw [character_map, character_insert_map]
  congr 1
  apply Finset.sum_congr rfl
  intro S _
  ring

noncomputable def weightedEnergy {n : ℕ} (a : Finset (Fin n) → ℝ) : ℝ :=
  ∑ S, (3 : ℝ) ^ S.card * a S ^ 2

lemma weightedEnergy_nonneg {n : ℕ} (a : Finset (Fin n) → ℝ) : 0 ≤ weightedEnergy a :=
  Finset.sum_nonneg fun S _ => by positivity

lemma weightedEnergy_split {n : ℕ} (i : Fin (n + 1)) (a : Finset (Fin (n + 1)) → ℝ) :
    weightedEnergy a = weightedEnergy (fun S => a (S.map (Fin.succAboveEmb i))) +
      3 * weightedEnergy (fun S => a (insert i (S.map (Fin.succAboveEmb i)))) := by
  unfold weightedEnergy
  rw [sum_finset_split_coord i, sum_filter_not_mem_eq_map i, Finset.sum_add_distrib, Finset.mul_sum]
  simp_rw [Finset.card_insert_of_notMem (not_mem_map_succAbove i _), Finset.card_map, pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro S _
  ring

/-- The fourth moment on the cube is bounded by the square of the weighted coefficient energy. -/
lemma fourthMoment (n : ℕ) (a : Finset (Fin n) → ℝ) :
    avg n (fun x => polynomial a x ^ 4) ≤ weightedEnergy a ^ 2 := by
  induction n with
  | zero =>
    have hsets : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty S
    have hcube : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    simp only [avg, polynomial, character, weightedEnergy, hsets, hcube, Finset.sum_singleton,
      Finset.prod_empty, Finset.card_empty, pow_zero, div_one, one_mul, mul_one]
    rw [← pow_mul]
  | succ n ih =>
    let i : Fin (n + 1) := 0
    let a₀ := fun S : Finset (Fin n) => a (S.map (Fin.succAboveEmb i))
    let a₁ := fun S : Finset (Fin n) => a (insert i (S.map (Fin.succAboveEmb i)))
    let p := polynomial a₀
    let q := polynomial a₁
    let A := weightedEnergy a₀
    let B := weightedEnergy a₁
    have hA : 0 ≤ A := weightedEnergy_nonneg _
    have hB : 0 ≤ B := weightedEnergy_nonneg _
    have hp : avg n (fun x => p x ^ 4) ≤ A ^ 2 := ih a₀
    have hq : avg n (fun x => q x ^ 4) ≤ B ^ 2 := ih a₁
    have hpq : avg n (fun x => p x ^ 2 * q x ^ 2) ≤ A * B := by
      have h := cs_avg (fun x => p x ^ 2) (fun x => q x ^ 2)
      simp only [← pow_mul] at h
      have hprod := mul_le_mul hp hq (avg_nonneg fun x => by positivity)
        (sq_nonneg A)
      norm_num at h
      have ht : avg n (fun x => p x ^ 2 * q x ^ 2) ^ 2 ≤ (A * B) ^ 2 := by
        rw [mul_pow]
        exact h.trans hprod
      exact (le_abs_self _).trans (abs_le_of_sq_le_sq ht (mul_nonneg hA hB))
    rw [avg_split i, weightedEnergy_split i]
    simp_rw [polynomial_split i]
    change avg n (fun x => ((p x + sgn false * q x) ^ 4 +
      (p x + sgn true * q x) ^ 4) / 2) ≤ (A + 3 * B) ^ 2
    have hpoint (u v : ℝ) : ((u + sgn false * v) ^ 4 + (u + sgn true * v) ^ 4) / 2 =
        u ^ 4 + (6 : ℝ) * (u ^ 2 * v ^ 2) + v ^ 4 := by
      simp [sgn]
      ring
    simp_rw [hpoint, avg_add, avg_mul]
    nlinarith only [hp, hq, hpq, sq_nonneg B]

lemma average_polynomial_mul {n : ℕ} (g : (Fin n → Bool) → ℝ)
    (a : Finset (Fin n) → ℝ) :
    avg n (fun x => g x * polynomial a x) = ∑ S, a S * coefficient g S := by
  unfold avg polynomial coefficient
  calc
    _ = (1 / (2 : ℝ) ^ n) * ∑ S : Finset (Fin n), ∑ x : Fin n → Bool,
        g x * (a S * character S x) := by
      congr 1
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      have h (x : Fin n → Bool) : g x * (a S * character S x) =
          a S * (g x * character S x) := by ring
      simp_rw [h, ← Finset.mul_sum]
      unfold avg
      ring

/-- Two Cauchy–Schwarz bounds on the support of the derivative control its low-degree mass. -/
lemma lowDegreeMass {n : ℕ} (g : (Fin n → Bool) → ℝ)
    (hg : ∀ x, g x ^ 3 = g x) (k : ℕ) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ k), coefficient g S ^ 2) ^ 2
      ≤ ((3 : ℝ) ^ k) ^ 2 * (avg n (fun x => g x ^ 2)) ^ 3 := by
  classical
  let s := Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ k)
  let a := fun S : Finset (Fin n) => if S ∈ s then coefficient g S else 0
  let p := polynomial a
  let δ := avg n (fun x => g x ^ 2)
  let m := ∑ S ∈ s, coefficient g S ^ 2
  let T := avg n (fun x => g x ^ 2 * p x ^ 2)
  have hδ : 0 ≤ δ := avg_nonneg fun x => sq_nonneg (g x)
  have hm : 0 ≤ m := Finset.sum_nonneg fun S _ => sq_nonneg _
  have hcorr : avg n (fun x => g x * p x) = m := by
    rw [average_polynomial_mul]
    simp only [a, ite_mul, zero_mul, ← pow_two, Finset.sum_ite_mem, Finset.univ_inter]
    rfl
  have hweight : weightedEnergy a ≤ (3 : ℝ) ^ k * m := by
    unfold weightedEnergy
    have hterm (S : Finset (Fin n)) :
        (3 : ℝ) ^ S.card * a S ^ 2 =
          if S ∈ s then (3 : ℝ) ^ S.card * coefficient g S ^ 2 else 0 := by
      by_cases h : S ∈ s <;> simp [a, h]
    simp_rw [hterm]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    exact Finset.sum_le_sum fun S hS =>
      mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hS).2) (sq_nonneg _)
  have hd4 (x) : (g x ^ 2) ^ 2 = g x ^ 2 := by
    calc
      _ = g x * g x ^ 3 := by ring
      _ = _ := by rw [hg]; ring
  have hc₁ : m ^ 2 ≤ δ * T := by
    have h := cs_avg g (fun x => g x ^ 2 * p x)
    have hleft (x) : g x * (g x ^ 2 * p x) = g x * p x := by
      calc
        _ = g x ^ 3 * p x := by ring
        _ = _ := by rw [hg]
    have hright (x) : (g x ^ 2 * p x) ^ 2 = g x ^ 2 * p x ^ 2 := by
      rw [mul_pow, hd4]
    simp_rw [hleft, hright] at h
    rwa [hcorr] at h
  have hc₂ : T ^ 2 ≤ δ * avg n (fun x => p x ^ 4) := by
    have h := cs_avg (fun x => g x ^ 2) (fun x => p x ^ 2)
    simp_rw [hd4, ← pow_mul] at h
    exact h
  have hfour : avg n (fun x => p x ^ 4) ≤ ((3 : ℝ) ^ k * m) ^ 2 :=
    (fourthMoment n a).trans (pow_le_pow_left₀ (weightedEnergy_nonneg _) hweight 2)
  have hchain : m ^ 2 * m ^ 2 ≤ (((3 : ℝ) ^ k) ^ 2 * δ ^ 3) * m ^ 2 := by
    calc
      _ = (m ^ 2) ^ 2 := by ring
      _ ≤ (δ * T) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hc₁ 2
      _ = δ ^ 2 * T ^ 2 := mul_pow ..
      _ ≤ δ ^ 2 * (δ * avg n (fun x => p x ^ 4)) :=
        mul_le_mul_of_nonneg_left hc₂ (sq_nonneg _)
      _ ≤ δ ^ 2 * (δ * ((3 : ℝ) ^ k * m) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfour hδ) (sq_nonneg _)
      _ = _ := by ring
  change m ^ 2 ≤ ((3 : ℝ) ^ k) ^ 2 * δ ^ 3
  rcases hm.eq_or_lt with hzero | hpos
  · have hh : 0 ≤ ((3 : ℝ) ^ k) ^ 2 * δ ^ 3 := by positivity
    simpa only [← hzero, zero_pow (show 2 ≠ 0 by decide)] using hh
  · exact le_of_mul_le_mul_right hchain (by positivity)

noncomputable def derivative {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1)) (x : Fin n → Bool) : ℝ :=
  (sgn (f (Fin.insertNth i false x)) - sgn (f (Fin.insertNth i true x))) / 2

lemma derivative_cube {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1)) (x : Fin n → Bool) :
    derivative f i x ^ 3 = derivative f i x := by
  unfold derivative
  cases f (Fin.insertNth i false x) <;> cases f (Fin.insertNth i true x) <;> norm_num [sgn]

lemma derivative_coefficient {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1)) (S : Finset (Fin n)) :
    coefficient (derivative f i) S = S_wpc_entropy_influence_conjecture.fourier f (insert i (S.map (Fin.succAboveEmb i))) := by
  rw [fourier_insert_map_succAbove]
  unfold coefficient derivative avg S_wpc_entropy_influence_conjecture.fourier character
  have h (x : Fin n → Bool) :
      (sgn (f (Fin.insertNth i false x)) - sgn (f (Fin.insertNth i true x))) / 2 *
        (∏ j ∈ S, sgn (x j)) =
      (sgn (f (Fin.insertNth i false x)) * (∏ j ∈ S, sgn (x j)) -
       sgn (f (Fin.insertNth i true x)) * (∏ j ∈ S, sgn (x j))) / 2 := by ring
  simp_rw [h]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  ring

lemma sum_filter_degree {n : ℕ} (i : Fin (n + 1)) (k : ℕ)
    (g : Finset (Fin (n + 1)) → ℝ) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) => i ∉ S ∧ S.card ≤ k), g S =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ k),
        g (S.map (Fin.succAboveEmb i)) := by
  have heq : Finset.univ.filter (fun S : Finset (Fin (n + 1)) => i ∉ S ∧ S.card ≤ k) =
      (Finset.univ.filter (fun S : Finset (Fin (n + 1)) => i ∉ S)).filter
        (fun S => S.card ≤ k) := by
    ext S
    simp
  rw [heq, Finset.sum_filter, sum_filter_not_mem_eq_map i, Finset.sum_filter]
  simp [Finset.card_map]

lemma cutoff_pow (δ : ℝ) (hd : 0 < δ) (hd₁ : δ ≤ 1) :
    (3 : ℝ) ^ ⌊(1 / 8 : ℝ) * Real.logb 2 (1 / δ)⌋₊ ≤ δ ^ (-(1 / 4) : ℝ) := by
  let k := ⌊(1 / 8 : ℝ) * Real.logb 2 (1 / δ)⌋₊
  have hlog : 0 ≤ Real.logb 2 (1 / δ) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hd).2 hd₁)
  have hk : (k : ℝ) ≤ (1 / 8 : ℝ) * Real.logb 2 (1 / δ) :=
    Nat.floor_le (by positivity)
  change (3 : ℝ) ^ k ≤ δ ^ (-(1 / 4) : ℝ)
  calc
    _ ≤ (4 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (2 : ℝ) ^ (2 * (k : ℝ)) := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, Real.rpow_two]
      norm_num
    _ ≤ (2 : ℝ) ^ (Real.logb 2 (1 / δ) * (1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
        one_div, ← Real.rpow_neg_eq_inv_rpow]

lemma cutoff_mass (δ m : ℝ) (hd : 0 < δ) (hd₁ : δ ≤ 1)
    (hm : m ^ 2 ≤ ((3 : ℝ) ^ ⌊(1 / 8 : ℝ) * Real.logb 2 (1 / δ)⌋₊) ^ 2 * δ ^ 3) :
    m ≤ δ ^ (5 / 4 : ℝ) := by
  refine (le_abs_self m).trans (abs_le_of_sq_le_sq ?_ (Real.rpow_nonneg hd.le _))
  refine hm.trans ?_
  calc
    _ ≤ (δ ^ (-(1 / 4) : ℝ)) ^ 2 * δ ^ 3 :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (cutoff_pow δ hd hd₁) 2) (by positivity)
    _ = (δ ^ (5 / 4 : ℝ)) ^ 2 := by
      rw [← Real.rpow_mul_natCast hd.le, ← Real.rpow_natCast δ 3,
        ← Real.rpow_add hd, ← Real.rpow_mul_natCast hd.le]
      norm_num

lemma pair_log_bound (a b δ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < δ) :
    b * Real.log ((a + b) / b) ≤ b * Real.log (1 / δ) + δ * (a + b) := by
  rcases hb.eq_or_lt with hb₀ | hb
  · rw [← hb₀]
    simpa using mul_nonneg hd.le ha
  have hpos : 0 < (a + b) / b := div_pos (by linarith) hb
  have hlog := Real.log_le_sub_one_of_pos (mul_pos hpos hd)
  rw [Real.log_mul hpos.ne' hd.ne'] at hlog
  have hinv : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
  rw [hinv]
  have hmul := mul_le_mul_of_nonneg_left hlog hb.le
  have halg : b * (((a + b) / b) * δ - 1) = δ * (a + b) - b := by
    field_simp
  rw [halg, mul_add] at hmul
  linarith

lemma log_quarter_bound {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * x ^ (1 / 4 : ℝ) := by
  let y := x ^ (1 / 4 : ℝ)
  have hy : 0 < y := Real.rpow_pos_of_pos hx _
  have h := Real.log_le_sub_one_of_pos (div_pos hy (by norm_num : (0 : ℝ) < 2))
  rw [Real.log_div hy.ne' (by norm_num)] at h
  have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hylog : Real.log y = (1 / 4 : ℝ) * Real.log x := Real.log_rpow hx _
  linarith

/-- The tangent bound for the logarithm converts the mass bound into an entropy bound. -/
lemma entropyBound {α : Type} (s : Finset α) (a b : α → ℝ) (δ : ℝ)
    (ha : ∀ x ∈ s, 0 ≤ a x) (hb : ∀ x ∈ s, 0 ≤ b x)
    (hd : 0 < δ) (hd₁ : δ ≤ 1)
    (hm : ∑ x ∈ s, b x ≤ δ ^ (5 / 4 : ℝ))
    (htotal : ∑ x ∈ s, (a x + b x) ≤ 1) :
    ∑ x ∈ s, b x * Real.logb 2 ((a x + b x) / b x) ≤ (3 / Real.log 2) * δ := by
  have hlay : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hd).2 hd₁)
  have hlog := log_quarter_bound (x := 1 / δ) (by positivity)
  have hb₀ : 0 ≤ ∑ x ∈ s, b x := Finset.sum_nonneg hb
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkey : δ ^ (5 / 4 : ℝ) * (2 * (1 / δ) ^ (1 / 4 : ℝ)) = 2 * δ := by
    rw [one_div (a := δ), ← Real.rpow_neg_eq_inv_rpow, mul_left_comm, ← Real.rpow_add hd]
    norm_num
  have hmass : (∑ x ∈ s, b x) * Real.log (1 / δ) ≤ 2 * δ :=
    (mul_le_mul_of_nonneg_right hm hlay).trans
      ((mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hd.le _)).trans_eq hkey)
  simp_rw [Real.logb, ← mul_div_assoc]
  rw [← Finset.sum_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right htwo]
  calc
    _ ≤ ∑ x ∈ s, (b x * Real.log (1 / δ) + δ * (a x + b x)) :=
      Finset.sum_le_sum fun x hx => pair_log_bound _ _ _ (ha x hx) (hb x hx) hd
    _ = (∑ x ∈ s, b x) * Real.log (1 / δ) + δ * ∑ x ∈ s, (a x + b x) := by
      rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    _ ≤ 3 * δ := by
      have h := mul_le_mul_of_nonneg_left htotal hd.le
      linarith

end OMA.FourierLowDegree

open OMA.FourierLowDegree OMA.S_wpc_entropy_influence_conjecture
  OMA.R_wpc_entropy_influence_conjecture_R2

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R2.H1 := by
  refine ⟨3 / Real.log 2, ?_⟩
  intro n f i
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let u := Finset.univ.filter (fun S : Finset (Fin (n + 1)) => i ∉ S)
    let a := fun S : Finset (Fin (n + 1)) => S_wpc_entropy_influence_conjecture.fourier f S ^ 2
    let b := fun S : Finset (Fin (n + 1)) => S_wpc_entropy_influence_conjecture.fourier f (insert i S) ^ 2
    let δ := ∑ S ∈ u, b S
    let k := ⌊(1 / 8 : ℝ) * Real.logb 2 (1 / δ)⌋₊
    let s := Finset.univ.filter (fun S : Finset (Fin (n + 1)) => i ∉ S ∧ S.card ≤ k)
    change ∑ S ∈ s, b S * Real.logb 2 ((a S + b S) / b S) ≤ (3 / Real.log 2) * δ
    have hsubset : s ⊆ u := fun S hS =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2.1⟩
    have hfull : ∑ S ∈ u, (a S + b S) = 1 := by
      have h := parseval (n + 1) f
      rwa [sum_finset_split_coord i] at h
    have ha (S) : 0 ≤ a S := sq_nonneg _
    have hb (S) : 0 ≤ b S := sq_nonneg _
    have hδ : 0 ≤ δ := Finset.sum_nonneg fun S _ => hb S
    have hδ₁ : δ ≤ 1 := by
      rw [← hfull]
      exact Finset.sum_le_sum fun S _ => le_add_of_nonneg_left (ha S)
    rcases hδ.eq_or_lt with hzero | hpos
    · have hvanish (S) (hS : S ∈ s) : b S = 0 := by
        have h := Finset.single_le_sum (f := b) (fun T _ => hb T) (hsubset hS)
        exact le_antisymm (h.trans hzero.ge) (hb S)
      have hs : ∑ S ∈ s, b S * Real.logb 2 ((a S + b S) / b S) = 0 :=
        Finset.sum_eq_zero fun S hS => by simp [hvanish S hS]
      rw [hs, ← hzero, mul_zero]
    · have hmass := lowDegreeMass (derivative f i) (derivative_cube f i) k
      rw [← parseval_real n (derivative f i)] at hmass
      simp only [derivative_coefficient] at hmass
      rw [← sum_filter_degree i k b, ← sum_filter_not_mem_eq_map i b] at hmass
      have htotal : ∑ S ∈ s, (a S + b S) ≤ 1 := by
        rw [← hfull]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
          (fun S _ _ => add_nonneg (ha S) (hb S))
      exact entropyBound s a b δ (fun S _ => ha S) (fun S _ => hb S) hpos hδ₁
        (cutoff_mass δ _ hpos hδ₁ hmass) htotal
