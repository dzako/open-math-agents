import OMAStatements.S_mo_382503

open Finset PowerSeries Matrix
open OMA.S_mo_382503
noncomputable section

private theorem rescale_zero_weight (G : PowerSeries ℂ) :
    rescale 0 G = C (coeff 0 G) := by
  ext n
  cases n <;> simp [coeff_C]

private theorem content_zero_weight (G : PowerSeries ℂ) (h : coeff 0 G = 0)
    (k : ℕ) (ks : List ℕ) (hk : 0 < k) : content G 0 (k :: ks) = 0 := by
  rw [content, Finset.prod_eq_zero (i := 0)]
  · simp
  · simpa using hk
  · simpa [rescale_zero_weight] using h

private theorem numerator_coefficient (g d : ℕ) (q : ℂ) :
    (numerator g q).coeff d = if g = 0 ∧ d = 2 then q ^ 2 else 0 := by
  by_cases hg : g = 0 <;> by_cases hd : d = 2 <;>
    simp [numerator, hg, hd, -map_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]

private theorem numerator_differentiable (g : ℕ) (q : ℂ) :
    Differentiable ℂ (fun z : ℂ => (numerator g q).eval z) := by
  exact Polynomial.differentiable (numerator g q)

private theorem rows_nonempty {n : ℕ} (p : Nat.Partition n) (hn : n ≠ 0) :
    rows p ≠ [] := by
  intro h
  have hp : p.parts = 0 := by
    have hsort := congrArg (fun l : List ℕ => (l : Multiset ℕ)) h
    simpa [rows] using hsort
  exact hn (by simpa [hp] using p.parts_sum.symm)

private theorem partition_content_zero (G : PowerSeries ℂ) (h : coeff 0 G = 0)
    {n : ℕ} (hn : n ≠ 0) (p : Nat.Partition n) : content G 0 (rows p) = 0 := by
  cases hrows : rows p with
  | nil => exact False.elim (rows_nonempty p hn hrows)
  | cons k ks =>
    apply content_zero_weight G h k ks
    have hm : k ∈ rows p := by simp [hrows]
    have hpart : k ∈ p.parts := by simpa [rows] using hm
    exact p.parts_pos hpart

private theorem model_positive_zero (G : PowerSeries ℂ) (h : coeff 0 G = 0)
    {d : ℕ} (hd : d ≠ 0) (x y : List (Laurent ℂ)) : model G d d x y = 0 := by
  simp [model, partition_content_zero G h hd, embed]

private theorem counter_first : expSlices (K := ℂ) counterInput 1 1 [1] [1] = 0 := by
  simp [expSlices, convolutionPower, mulSlice, counterInput, Finset.sum_range_succ]

private theorem counter_second : expSlices (K := ℂ) counterInput 2 2 [1] [1] =
    parameter := by
  simp [expSlices, convolutionPower, mulSlice, counterInput, Finset.sum_range_succ, embed]

private theorem rows_sum {n : ℕ} (p : Nat.Partition n) : (rows p).sum = n := by
  change ((rows p : List ℕ) : Multiset ℕ).sum = n
  simpa [rows] using p.parts_sum

private theorem rows_pos {n : ℕ} (p : Nat.Partition n) :
    ∀ k ∈ rows p, 0 < k := by
  intro k hk
  exact p.parts_pos (by simpa [rows] using hk)

private theorem list_eq_singleton_of_sum_one (l : List ℕ)
    (hp : ∀ k ∈ l, 0 < k) (hs : l.sum = 1) : l = [1] := by
  cases l with
  | nil => simp at hs
  | cons a t =>
    have ha := hp a (by simp)
    cases t with
    | nil => simp_all
    | cons b t =>
      have hb := hp b (by simp)
      simp only [List.sum_cons] at hs
      omega

private theorem list_eq_of_sum_two (l : List ℕ)
    (hp : ∀ k ∈ l, 0 < k) (hs : l.sum = 2) : l = [2] ∨ l = [1, 1] := by
  cases l with
  | nil => simp at hs
  | cons a t =>
    have ha := hp a (by simp)
    cases t with
    | nil => simp_all
    | cons b t =>
      have hb := hp b (by simp)
      cases t with
      | nil =>
        simp only [List.sum_cons, List.sum_nil] at hs
        right
        have ha' : a = 1 := by omega
        have hb' : b = 1 := by omega
        simp [ha', hb']
      | cons c t =>
        have hc := hp c (by simp)
        simp only [List.sum_cons] at hs
        omega

private theorem rows_distinguish {n : ℕ} {p q : Nat.Partition n}
    (h : rows p = rows q) : p = q := by
  apply Nat.Partition.ext
  simpa [rows] using congrArg (fun l : List ℕ => (l : Multiset ℕ)) h

private theorem rows_indiscrete {n : ℕ} (hn : n ≠ 0) : rows (Nat.Partition.indiscrete n) = [n] := by
  simp [rows, hn]

private theorem complete_singleton_one (k : ℕ) :
    complete ([1] : List (Laurent ℂ)) k = 1 := by
  simp only [complete, one_pow, one_mul]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j hj hne
    have hj' := Finset.mem_range.mp hj
    have hsub : k - j ≠ 0 := by omega
    simp [hsub]
  · simp

private theorem schur_one_singleton (k : ℕ) : schur ([1] : List (Laurent ℂ)) [k] = 1 := by
  simp [schur, complete_singleton_one]

private theorem schur_two_rows_singleton :
    schur ([1] : List (Laurent ℂ)) [1, 1] = 0 := by
  unfold schur
  rw [Matrix.det_fin_two]
  norm_num [Matrix.of_apply, complete_singleton_one]

private theorem model_singleton (G : PowerSeries ℂ) :
    model G 1 1 [1] [1] = embed (C (coeff 0 G)) := by
  classical
  have hp (p : Nat.Partition 1) : p = Nat.Partition.indiscrete 1 :=
    rows_distinguish ((list_eq_singleton_of_sum_one _ (rows_pos p) (rows_sum p)).trans
      (rows_indiscrete (by decide)).symm)
  simp only [model]
  rw [Finset.sum_eq_single (Nat.Partition.indiscrete 1)]
  · rw [rows_indiscrete (by decide)]
    simp [schur_one_singleton, content]
  · intro p _ h
    exact (h (hp p)).elim
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem model_pair (G : PowerSeries ℂ) :
    model G 2 2 [1] [1] = embed (C (coeff 0 G) * G) := by
  classical
  simp only [model]
  rw [Finset.sum_eq_single (Nat.Partition.indiscrete 2)]
  · rw [rows_indiscrete (by decide)]
    simp [schur_one_singleton, content, Finset.prod_range_succ]
  · intro p _ h
    rcases list_eq_of_sum_two _ (rows_pos p) (rows_sum p) with he | he
    · exact (h (rows_distinguish (he.trans (rows_indiscrete (by decide)).symm))).elim
    · simp [he, schur_two_rows_singleton]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem obstruction : ¬ ∃ G : PowerSeries ℂ, expSlices counterInput = model G := by
  rintro ⟨G, hG⟩
  have he := congrFun (congrFun (congrFun (congrFun hG 1) 1) [1]) [1]
  rw [counter_first, model_singleton] at he
  have h0 : coeff 0 G = 0 := by
    have hc := congrArg (fun z : Laurent ℂ => z.coeff 0) he.symm
    simpa [embed] using hc
  have he := congrFun (congrFun (congrFun (congrFun hG 2) 2) [1]) [1]
  rw [counter_second, model_positive_zero G h0 (by decide)] at he
  have hc := congrArg (fun z : Laurent ℂ => z.coeff 1) he
  simp [parameter, embed] at hc

private theorem model_reconstruct (G : PowerSeries ℂ) : model (candidate (model G)) = model G := by
  by_cases h : coeff 0 G = 0
  · have hz : candidate (model G) = 0 := by
      unfold candidate
      rw [model_singleton, h]
      ext n
      simp [reconstruct, embed]
    rw [hz]
    funext d e x y
    by_cases hde : d = e
    · subst e
      by_cases hd : d = 0
      · subst d
        have hr (p : Nat.Partition 0) : rows p = [] := by
          cases he : rows p with
          | nil => rfl
          | cons k ks =>
            have hp := rows_pos p k (by simp [he])
            have hs := rows_sum p
            rw [he, List.sum_cons] at hs
            omega
        simp [model, hr, content]
      · rw [model_positive_zero G h hd, model_positive_zero 0 (by simp) hd]
    · simp [model, hde]
  · suffices candidate (model G) = G by rw [this]
    unfold candidate
    rw [model_singleton, model_pair]
    ext n
    simpa [reconstruct, embed, coeff_C_mul, h] using
      (mul_div_cancel_left₀ (coeff n G) h)

private theorem recognition (A : Series ℂ) :
    (∃ G : PowerSeries ℂ, expSlices A = model G) ↔
      expSlices A = model (candidate (expSlices A)) := by
  constructor
  · rintro ⟨G, hG⟩
    rw [hG, model_reconstruct]
  · intro h
    exact ⟨_, h⟩

private theorem realize_mul (A B : Series ℂ) (x y : List (Laurent ℂ)) :
    realize (mulSlice A B) x y = realize A x y * realize B x y := by
  ext d e
  rw [PowerSeries.coeff_mul]
  simp only [map_sum, PowerSeries.coeff_mul, realize, PowerSeries.coeff_mk, mulSlice]
  simp_rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private theorem realize_pow (A : Series ℂ) (x y : List (Laurent ℂ)) (r : ℕ) :
    realize (convolutionPower A r) x y = realize A x y ^ r := by
  induction r with
  | zero =>
    ext d e
    by_cases hd : d = 0 <;> by_cases he : e = 0 <;>
      simp [realize, convolutionPower, PowerSeries.coeff_one, hd, he]
  | succ r ih => rw [convolutionPower, realize_mul, ih, pow_succ']

private theorem realize_constant_zero (A : Series ℂ) (x y : List (Laurent ℂ))
    (h : ∀ e, A 0 e x y = 0) : constantCoeff (realize A x y) = 0 := by
  ext e
  simp [realize, h]

private theorem realize_exp (A : Series ℂ) (x y : List (Laurent ℂ))
    (h : ∀ e, A 0 e x y = 0) :
    realize (expSlices A) x y = (exponentialKernel (K := ℂ)).subst (realize A x y) := by
  have hc := realize_constant_zero A x y h
  have hv (r d : ℕ) (hr : d < r) : coeff d (realize A x y ^ r) = 0 := by
    obtain ⟨B, he⟩ := PowerSeries.X_dvd_iff.mpr hc
    rw [he, mul_pow, PowerSeries.coeff_X_pow_mul']
    simp [Nat.not_le.mpr hr]
  apply PowerSeries.ext
  intro d
  apply PowerSeries.ext
  intro e
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hc)]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (d + 1))]
  · simp only [map_sum, smul_eq_mul, exponentialKernel, coeff_map, PowerSeries.coeff_exp,
      scalarHom, RingHom.comp_apply, realize, coeff_mk, expSlices]
    apply Finset.sum_congr rfl
    intro r _
    rw [PowerSeries.coeff_C_mul]
    congr 1
    · simp [embed]
    · have hp := congrArg (fun F : PowerSeries (PowerSeries (Laurent ℂ)) => coeff e (coeff d F))
        (realize_pow A x y r)
      simpa [realize] using hp
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra hn
    exact hr (by simp only [hv r d (by omega), smul_zero])

theorem OMA.solution : type_of% @OMA.S_mo_382503.main :=
  ⟨recognition, realize_exp, numerator_coefficient, numerator_differentiable, obstruction⟩
