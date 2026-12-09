import OMAStatements.S_mo_272457

open scoped BigOperators

namespace OMA.S_mo_272457.Aux

open OMA.S_mo_272457

lemma pair_bound {G : Type*} [Fintype G] [AddCommGroup G] (r : G → ℝ) (hr : IsPMF r)
    (a : ℝ) (ha : ∀ g, a ≤ overlap r g) (x y : G) :
    ∑ z, max (r (z - x) - r (z - y)) 0 ≤ 1 - a := by
  have h1 : ∀ z, max (r (z - x) - r (z - y)) 0 = r (z - x) - min (r (z - x)) (r (z - y)) := by
    intro z
    rcases le_total (r (z - x)) (r (z - y)) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]
  simp only [h1, Finset.sum_sub_distrib]
  have h2 : ∑ z, r (z - x) = 1 := by
    rw [← hr.2]
    exact Fintype.sum_equiv (Equiv.subRight x) _ _ (fun z => rfl)
  have h3 : ∑ z, min (r (z - x)) (r (z - y)) = overlap r (x - y) := by
    unfold overlap
    refine (Fintype.sum_equiv (Equiv.subRight x) _ _ (fun z => ?_))
    simp only [Equiv.subRight_apply]
    congr 2
    abel
  rw [h2, h3]
  linarith [ha (x - y)]

lemma pos_contract {G : Type*} [Fintype G] [AddCommGroup G] (r : G → ℝ) (hr : IsPMF r)
    (a : ℝ) (ha : ∀ g, a ≤ overlap r g) (s : G → ℝ) (hs : ∑ x, s x ≤ 0) :
    ∑ z, max (∑ x, s x * r (z - x)) 0 ≤ (1 - a) * ∑ x, max (s x) 0 := by
  set sp : G → ℝ := fun x => max (s x) 0 with hsp
  set sm : G → ℝ := fun x => max (-s x) 0 with hsm
  have hs_eq : ∀ x, s x = sp x - sm x := by
    intro x; simp only [hsp, hsm]
    rcases le_total (s x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have sp0 : ∀ x, 0 ≤ sp x := fun x => le_max_right _ _
  have sm0 : ∀ x, 0 ≤ sm x := fun x => le_max_right _ _
  set mp := ∑ x, sp x with hmp
  set mm := ∑ x, sm x with hmm
  have hmpm : mp ≤ mm := by
    have : ∑ x, s x = mp - mm := by
      rw [hmp, hmm, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun x _ => hs_eq x)
    linarith
  have mm0 : 0 ≤ mm := Finset.sum_nonneg (fun x _ => sm0 x)
  -- pointwise bound
  have hpt : ∀ z, mm * max (∑ x, s x * r (z - x)) 0 ≤
      ∑ x, ∑ y, sp x * sm y * max (r (z - x) - r (z - y)) 0 := by
    intro z
    have e1 : ∑ x, ∑ y, sp x * sm y * (r (z - x) - r (z - y)) =
        mm * ∑ x, sp x * r (z - x) - mp * ∑ y, sm y * r (z - y) := by
      have ea : ∑ x, ∑ y, sp x * sm y * r (z - x) = mm * ∑ x, sp x * r (z - x) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [hmm, Finset.sum_mul]; refine Finset.sum_congr rfl (fun y _ => ?_); ring
      have eb : ∑ x, ∑ y, sp x * sm y * r (z - y) = mp * ∑ y, sm y * r (z - y) := by
        rw [Finset.mul_sum, Finset.sum_comm]; refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [hmp, Finset.sum_mul]; refine Finset.sum_congr rfl (fun x _ => ?_); ring
      rw [← ea, ← eb, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun y _ => ?_); ring
    have e2 : ∑ x, s x * r (z - x) = ∑ x, sp x * r (z - x) - ∑ y, sm y * r (z - y) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_); rw [hs_eq x]; ring
    have hsmr : 0 ≤ ∑ y, sm y * r (z - y) :=
      Finset.sum_nonneg (fun y _ => mul_nonneg (sm0 y) (hr.1 _))
    have hle : ∑ x, ∑ y, sp x * sm y * (r (z - x) - r (z - y)) ≤
        ∑ x, ∑ y, sp x * sm y * max (r (z - x) - r (z - y)) 0 := by
      refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => ?_))
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg (sp0 x) (sm0 y))
    have hnn : 0 ≤ ∑ x, ∑ y, sp x * sm y * max (r (z - x) - r (z - y)) 0 :=
      Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ =>
        mul_nonneg (mul_nonneg (sp0 x) (sm0 y)) (le_max_right _ _)))
    rw [mul_max_of_nonneg _ _ mm0, mul_zero]
    refine max_le ?_ hnn
    rw [e2]
    nlinarith [e1, hle, mul_le_mul_of_nonneg_right hmpm hsmr]
  have htot : mm * ∑ z, max (∑ x, s x * r (z - x)) 0 ≤ mm * ((1 - a) * mp) := by
    rw [Finset.mul_sum]
    calc ∑ z, mm * max (∑ x, s x * r (z - x)) 0
        ≤ ∑ z, ∑ x, ∑ y, sp x * sm y * max (r (z - x) - r (z - y)) 0 :=
          Finset.sum_le_sum (fun z _ => hpt z)
      _ = ∑ x, ∑ y, sp x * sm y * ∑ z, max (r (z - x) - r (z - y)) 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.mul_sum]
      _ ≤ ∑ x, ∑ y, sp x * sm y * (1 - a) := by
          refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => ?_))
          exact mul_le_mul_of_nonneg_left (pair_bound r hr a ha x y)
            (mul_nonneg (sp0 x) (sm0 y))
      _ = mm * ((1 - a) * mp) := by
          rw [hmp, hmm, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun y _ => ?_); ring
  rcases lt_or_eq_of_le mm0 with hpos | hzero
  · exact le_of_mul_le_mul_left htot hpos
  · have hsm0 : ∀ x, sm x = 0 := by
      intro x
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sm0 x)).1 hzero.symm x
        (Finset.mem_univ _)
    have hmp0 : mp = 0 := le_antisymm (by linarith) (Finset.sum_nonneg (fun x _ => sp0 x))
    have hsp0 : ∀ x, sp x = 0 := by
      intro x
      have := hmp0
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sp0 x)).1 this x (Finset.mem_univ _)
    have : ∀ x, s x = 0 := fun x => by rw [hs_eq x, hsm0 x, hsp0 x]; ring
    rw [hmp0]
    simp [this]

lemma ii1 (p q N : ℝ) (hN : 1 ≤ N) :
    IntervalIntegrable (fun γ : ℝ => max (p - γ * q) 0 / γ) MeasureTheory.volume 1 N := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div (by fun_prop) continuousOn_id
  intro x hx
  rw [Set.uIcc_of_le hN] at hx
  simp only [id]; linarith [hx.1]

lemma ii2 (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    IntervalIntegrable (fun γ : ℝ => max (γ * q - p) 0 / γ) MeasureTheory.volume 0 1 := by
  apply MonotoneOn.intervalIntegrable
  intro u hu v hv huv
  rw [Set.uIcc_of_le zero_le_one] at hu hv
  rcases eq_or_lt_of_le hu.1 with h0 | hupos
  · rw [← h0]; simp only [div_zero]
    exact div_nonneg (le_max_right _ _) hv.1
  · have hvpos : 0 < v := lt_of_lt_of_le hupos huv
    rw [div_le_div_iff₀ hupos hvpos]
    rcases le_total (u * q - p) 0 with h | h
    · rw [max_eq_right h]; simp only [zero_mul]
      exact mul_nonneg (le_max_right _ _) hupos.le
    · have h' : 0 ≤ v * q - p := by nlinarith
      rw [max_eq_left h, max_eq_left h']
      nlinarith

lemma J1_le (p q N : ℝ) (hq : 0 < q) (h : p ≤ q) (hN : 1 ≤ N) :
    (∫ γ in (1:ℝ)..N, max (p - γ * q) 0 / γ) = 0 := by
  refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans intervalIntegral.integral_zero
  intro γ hγ
  rw [Set.uIcc_of_le hN] at hγ
  have : p - γ * q ≤ 0 := by nlinarith [hγ.1]
  simp [max_eq_right this]

lemma J1_gt (p q N : ℝ) (hq : 0 < q) (h : q < p) (hN : p / q ≤ N) :
    (∫ γ in (1:ℝ)..N, max (p - γ * q) 0 / γ) = p * Real.log (p / q) - p + q := by
  have ht : 1 < p / q := by rw [lt_div_iff₀ hq]; linarith
  have hN1 : 1 ≤ N := by linarith
  have hint := ii1 p q N hN1
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := p / q)
    (hint.mono_set (by rw [Set.uIcc_of_le ht.le, Set.uIcc_of_le hN1];
                       exact Set.Icc_subset_Icc le_rfl hN))
    (hint.mono_set (by rw [Set.uIcc_of_le hN, Set.uIcc_of_le hN1];
                       exact Set.Icc_subset_Icc ht.le le_rfl))]
  have e1 : (∫ γ in (1:ℝ)..p / q, max (p - γ * q) 0 / γ) =
      ∫ γ in (1:ℝ)..p / q, (p * γ⁻¹ - q) := by
    apply intervalIntegral.integral_congr
    intro γ hγ
    rw [Set.uIcc_of_le ht.le] at hγ
    have hγ0 : 0 < γ := by linarith [hγ.1]
    have : 0 ≤ p - γ * q := by
      have := hγ.2; rw [le_div_iff₀ hq] at this; linarith
    simp only [max_eq_left this]
    field_simp
  have e2 : (∫ γ in p / q..N, max (p - γ * q) 0 / γ) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans intervalIntegral.integral_zero
    intro γ hγ
    rw [Set.uIcc_of_le hN] at hγ
    have : p - γ * q ≤ 0 := by
      have := hγ.1; rw [div_le_iff₀ hq] at this; linarith
    simp [max_eq_right this]
  rw [e1, e2, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    integral_inv (by rw [Set.uIcc_of_le ht.le]; intro h0; linarith [h0.1]),
    intervalIntegral.integral_const]
  · simp only [div_one, smul_eq_mul]
    field_simp
    ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.inv₀ continuousOn_id
    intro x hx; rw [Set.uIcc_of_le ht.le] at hx; simp only [id]; linarith [hx.1]
  · exact intervalIntegrable_const

lemma J2_ge (p q : ℝ) (hq : 0 < q) (h : q ≤ p) :
    (∫ γ in (0:ℝ)..1, max (γ * q - p) 0 / γ) = 0 := by
  refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans intervalIntegral.integral_zero
  intro γ hγ
  rw [Set.uIcc_of_le zero_le_one] at hγ
  have : γ * q - p ≤ 0 := by nlinarith [hγ.2]
  simp [max_eq_right this]

lemma J2_lt (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) (h : p < q) :
    (∫ γ in (0:ℝ)..1, max (γ * q - p) 0 / γ) = p * Real.log (p / q) - p + q := by
  rcases eq_or_lt_of_le hp with h0 | hp0
  · subst h0
    rw [intervalIntegral.integral_congr_ae (g := fun _ => q)]
    · simp
    · refine Filter.Eventually.of_forall (fun γ hγ => ?_)
      rw [Set.uIoc_of_le zero_le_one] at hγ
      have hγ0 : 0 < γ := hγ.1
      rw [sub_zero, max_eq_left (by positivity)]
      field_simp
  have ht : p / q < 1 := by rw [div_lt_one hq]; exact h
  have ht0 : 0 < p / q := div_pos hp0 hq
  have hint := ii2 p q hp hq.le
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := p / q)
    (hint.mono_set (by rw [Set.uIcc_of_le ht0.le, Set.uIcc_of_le zero_le_one];
                       exact Set.Icc_subset_Icc le_rfl ht.le))
    (hint.mono_set (by rw [Set.uIcc_of_le ht.le, Set.uIcc_of_le zero_le_one];
                       exact Set.Icc_subset_Icc ht0.le le_rfl))]
  have e1 : (∫ γ in (0:ℝ)..p / q, max (γ * q - p) 0 / γ) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans intervalIntegral.integral_zero
    intro γ hγ
    rw [Set.uIcc_of_le ht0.le] at hγ
    have : γ * q - p ≤ 0 := by
      have := hγ.2; rw [le_div_iff₀ hq] at this; linarith
    simp [max_eq_right this]
  have e2 : (∫ γ in p / q..1, max (γ * q - p) 0 / γ) =
      ∫ γ in p / q..1, (q - p * γ⁻¹) := by
    apply intervalIntegral.integral_congr
    intro γ hγ
    rw [Set.uIcc_of_le ht.le] at hγ
    have hγ0 : 0 < γ := by linarith [hγ.1]
    have : 0 ≤ γ * q - p := by
      have := hγ.1; rw [div_le_iff₀ hq] at this; linarith
    simp only [max_eq_left this]
    field_simp
  rw [e1, e2, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    integral_inv (by rw [Set.uIcc_of_le ht.le]; intro h0; linarith [h0.1]),
    intervalIntegral.integral_const]
  · have : Real.log (1 / (p / q)) = - Real.log (p / q) := by
      rw [one_div, Real.log_inv]
    rw [this]
    simp only [smul_eq_mul]
    field_simp
    ring
  · exact intervalIntegrable_const
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.inv₀ continuousOn_id
    intro x hx; rw [Set.uIcc_of_le ht.le] at hx; simp only [id]; linarith [hx.1]

lemma pw (p q N : ℝ) (hp : 0 ≤ p) (hq : 0 < q) (hN1 : 1 ≤ N) (hN : p / q ≤ N) :
    p * Real.log (p / q) - p + q = (∫ γ in (1:ℝ)..N, max (p - γ * q) 0 / γ) +
      ∫ γ in (0:ℝ)..1, max (γ * q - p) 0 / γ := by
  rcases lt_trichotomy p q with h | h | h
  · rw [J1_le p q N hq h.le hN1, J2_lt p q hp hq h]; ring
  · subst h
    rw [J1_le p p N hq le_rfl hN1, J2_ge p p hq le_rfl, div_self hq.ne', Real.log_one]; ring
  · rw [J1_gt p q N hq h hN, J2_ge p q hq h.le]; ring

lemma iisum {G : Type*} [Fintype G] (f : G → ℝ → ℝ) (a b : ℝ)
    (h : ∀ x, IntervalIntegrable (f x) MeasureTheory.volume a b) :
    IntervalIntegrable (fun γ => ∑ x, f x γ) MeasureTheory.volume a b := by
  have := IntervalIntegrable.sum Finset.univ (fun x _ => h x)
  have e : (fun γ => ∑ x, f x γ) = ∑ x ∈ Finset.univ, f x := by
    funext γ; simp [Finset.sum_apply]
  rw [e]; exact this

lemma kl_repr {G : Type*} [Fintype G] (p q : G → ℝ) (hp : IsPMF p) (hq : IsPMF q)
    (hpos : ∀ x, 0 < q x) (N : ℝ) (hN1 : 1 ≤ N) (hN : ∀ x, p x / q x ≤ N) :
    kl p q = (∫ γ in (1:ℝ)..N, ∑ x, max (p x - γ * q x) 0 / γ) +
      ∫ γ in (0:ℝ)..1, ∑ x, max (γ * q x - p x) 0 / γ := by
  rw [intervalIntegral.integral_finsetSum (fun x _ => ii1 _ _ N hN1),
    intervalIntegral.integral_finsetSum (fun x _ => ii2 _ _ (hp.1 x) (hpos x).le),
    ← Finset.sum_add_distrib]
  have : kl p q = ∑ x, (p x * Real.log (p x / q x) - p x + q x) := by
    unfold kl; rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp.2, hq.2]; ring
  rw [this]
  exact Finset.sum_congr rfl (fun x _ => pw _ _ _ (hp.1 x) (hpos x) hN1 (hN x))

lemma shift_sum {G : Type*} [Fintype G] [AddCommGroup G] (r : G → ℝ) (x : G) :
    ∑ z, r (z - x) = ∑ z, r z :=
  Fintype.sum_equiv (Equiv.subRight x) _ _ (fun z => rfl)

lemma conv_sum {G : Type*} [Fintype G] [AddCommGroup G] (f r : G → ℝ) (hr : IsPMF r) :
    ∑ z, convolution f r z = ∑ x, f x := by
  unfold convolution
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← Finset.mul_sum, shift_sum, hr.2, mul_one]

lemma conv_lin {G : Type*} [Fintype G] [AddCommGroup G] (p q r : G → ℝ) (α β : ℝ) (z : G) :
    α * convolution p r z - β * convolution q r z = ∑ x, (α * p x - β * q x) * r (z - x) := by
  unfold convolution
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_); ring

lemma part1 {G : Type*} [Fintype G] [AddCommGroup G] (p q r : G → ℝ)
    (hp : IsPMF p) (hq : IsPMF q) (hr : IsPMF r) (hqpos : ∀ x, 0 < q x)
    (a : ℝ) (ha : ∀ g, a ≤ overlap r g) :
    kl (convolution p r) (convolution q r) ≤ (1 - a) * kl p q := by
  set P := convolution p r with hPdef
  set Q := convolution q r with hQdef
  have hP : IsPMF P := ⟨fun _ => Finset.sum_nonneg (fun x _ => mul_nonneg (hp.1 x) (hr.1 _)),
    by rw [hPdef, conv_sum p r hr, hp.2]⟩
  have hQ : IsPMF Q := ⟨fun _ => Finset.sum_nonneg (fun x _ => mul_nonneg (hq.1 x) (hr.1 _)),
    by rw [hQdef, conv_sum q r hr, hq.2]⟩
  have hQpos : ∀ z, 0 < Q z := by
    intro z
    obtain ⟨w, hw⟩ : ∃ w, 0 < r w := by
      by_contra hcon
      push Not at hcon
      have : ∑ w, r w ≤ 0 := Finset.sum_nonpos (fun w _ => hcon w)
      linarith [hr.2]
    refine Finset.sum_pos' (fun x _ => mul_nonneg (hq.1 x) (hr.1 _)) ⟨z - w, Finset.mem_univ _, ?_⟩
    have : z - (z - w) = w := by abel
    rw [this]; exact mul_pos (hqpos _) hw
  set N := 1 + ∑ x, p x / q x + ∑ z, P z / Q z with hN
  have hs1 : 0 ≤ ∑ x, p x / q x := Finset.sum_nonneg (fun x _ => div_nonneg (hp.1 x) (hqpos x).le)
  have hs2 : 0 ≤ ∑ z, P z / Q z := Finset.sum_nonneg (fun x _ => div_nonneg (hP.1 x) (hQpos x).le)
  have hN1 : 1 ≤ N := by linarith
  have hNp : ∀ x, p x / q x ≤ N := by
    intro x
    have := Finset.single_le_sum (f := fun x => p x / q x)
      (fun x _ => div_nonneg (hp.1 x) (hqpos x).le) (Finset.mem_univ x)
    linarith
  have hNP : ∀ x, P x / Q x ≤ N := by
    intro x
    have := Finset.single_le_sum (f := fun x => P x / Q x)
      (fun x _ => div_nonneg (hP.1 x) (hQpos x).le) (Finset.mem_univ x)
    linarith
  rw [kl_repr P Q hP hQ hQpos N hN1 hNP, kl_repr p q hp hq hqpos N hN1 hNp, mul_add]
  apply add_le_add
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hN1
      (iisum _ _ _ (fun x => ii1 _ _ N hN1))
      ((iisum _ _ _ (fun x => ii1 _ _ N hN1)).const_mul _)
    intro γ hγ
    rw [← Finset.sum_div, ← Finset.sum_div, mul_div_assoc']
    apply div_le_div_of_nonneg_right _ (by linarith [hγ.1])
    have hc := pos_contract r hr a ha (fun x => 1 * p x - γ * q x) (by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2, hq.2]
      nlinarith [hγ.1])
    calc ∑ z, max (P z - γ * Q z) 0
        = ∑ z, max (∑ x, (1 * p x - γ * q x) * r (z - x)) 0 :=
          Finset.sum_congr rfl (fun z _ => by rw [← conv_lin p q r 1 γ z, one_mul])
      _ ≤ (1 - a) * ∑ x, max (1 * p x - γ * q x) 0 := hc
      _ = _ := by simp only [one_mul]
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one
      (iisum _ _ _ (fun x => ii2 _ _ (hP.1 x) (hQpos x).le))
      ((iisum _ _ _ (fun x => ii2 _ _ (hp.1 x) (hqpos x).le)).const_mul _)
    intro γ hγ
    rw [← Finset.sum_div, ← Finset.sum_div, mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hγ.1
    have hc := pos_contract r hr a ha (fun x => γ * q x - 1 * p x) (by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2, hq.2]
      nlinarith [hγ.2])
    calc ∑ z, max (γ * Q z - P z) 0
        = ∑ z, max (∑ x, (γ * q x - 1 * p x) * r (z - x)) 0 :=
          Finset.sum_congr rfl (fun z _ => by rw [← conv_lin q p r γ 1 z, one_mul])
      _ ≤ (1 - a) * ∑ x, max (γ * q x - 1 * p x) 0 := hc
      _ = _ := by simp only [one_mul]

lemma sum2 (f : ZMod 2 → ℝ) : ∑ z, f z = f 0 + f 1 := Fin.sum_univ_two f

noncomputable def rr (ε : ℝ) : ZMod 2 → ℝ := fun z => if z = 0 then 1 - ε else ε

lemma conv_rr (g : ZMod 2 → ℝ) (ε : ℝ) :
    convolution g (rr ε) 0 = g 0 * (1 - ε) + g 1 * ε ∧
    convolution g (rr ε) 1 = g 0 * ε + g 1 * (1 - ε) := by
  unfold convolution rr
  rw [sum2, sum2]
  refine ⟨?_, ?_⟩ <;> simp

lemma conv_rr0 (g : ZMod 2 → ℝ) : convolution g (rr 0) = g := by
  funext z
  have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hz z with h | h <;> subst h
  · rw [(conv_rr g 0).1]; simp
  · rw [(conv_rr g 0).2]; simp

lemma part2 (c : ℝ) (hc : c < 1) :
    ∃ p q r : ZMod 2 → ℝ, IsPMF p ∧ IsPMF q ∧ IsPMF r ∧
        (∀ x, 0 < p x ∧ 0 < q x ∧ 0 < r x) ∧
        p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
        c * kl p q < kl (convolution p r) (convolution q r) := by
  set p : ZMod 2 → ℝ := fun _ => 1/2 with hp
  set q : ZMod 2 → ℝ := fun z => if z = 0 then 1/4 else 3/4 with hq
  have q0 : q 0 = 1/4 := by simp [hq]
  have q1 : q 1 = 3/4 := by simp [hq]
  set F : ℝ → ℝ := fun ε => kl (convolution p (rr ε)) (convolution q (rr ε)) with hF
  have hFe : ∀ ε, F ε =
      (1/2 * (1 - ε) + 1/2 * ε) * Real.log ((1/2 * (1 - ε) + 1/2 * ε) / (1/4 * (1 - ε) + 3/4 * ε)) +
      (1/2 * ε + 1/2 * (1 - ε)) * Real.log ((1/2 * ε + 1/2 * (1 - ε)) / (1/4 * ε + 3/4 * (1 - ε))) := by
    intro ε
    show kl _ _ = _
    unfold kl
    rw [sum2, (conv_rr p ε).1, (conv_rr p ε).2, (conv_rr q ε).1, (conv_rr q ε).2, q0, q1]
  have hklpos : 0 < F 0 := by
    rw [hFe]
    have : Real.log ((1/2 * (1 - 0) + 1/2 * 0) / (1/4 * (1 - 0) + 3/4 * 0)) +
        Real.log ((1/2 * 0 + 1/2 * (1 - 0)) / (1/4 * 0 + 3/4 * (1 - 0))) = Real.log (4/3) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h43 : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
    nlinarith
  have hcont : ContinuousAt F 0 := by
    have : F = fun ε : ℝ =>
      (1/2 * (1 - ε) + 1/2 * ε) * Real.log ((1/2 * (1 - ε) + 1/2 * ε) / (1/4 * (1 - ε) + 3/4 * ε)) +
      (1/2 * ε + 1/2 * (1 - ε)) * Real.log ((1/2 * ε + 1/2 * (1 - ε)) / (1/4 * ε + 3/4 * (1 - ε))) :=
      funext hFe
    rw [this]
    apply ContinuousAt.add
    · apply ContinuousAt.mul (by fun_prop)
      apply ContinuousAt.log (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
      norm_num
    · apply ContinuousAt.mul (by fun_prop)
      apply ContinuousAt.log (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
      norm_num
  have hF0 : F 0 = kl p q := by
    simp only [hF]
    rw [conv_rr0, conv_rr0]
  have hlt : c * F 0 < F 0 := by nlinarith
  have ev1 : ∀ᶠ ε in nhds (0:ℝ), c * F 0 < F ε :=
    hcont.eventually (lt_mem_nhds hlt)
  have ev2 : ∀ᶠ ε in nhds (0:ℝ), ε < 1/4 := Iio_mem_nhds (by norm_num)
  have ev3 : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, ⟨h1, h2⟩, h3⟩ :=
    (((ev1.and ev2).filter_mono nhdsWithin_le_nhds).and ev3).exists
  refine ⟨p, q, rr ε, ⟨fun _ => by norm_num, by rw [sum2]; norm_num⟩,
    ⟨fun z => by simp only [hq]; split_ifs <;> norm_num, by rw [sum2, q0, q1]; norm_num⟩,
    ⟨fun z => by simp only [rr]; split_ifs <;> linarith, by rw [sum2]; simp [rr]⟩,
    fun z => ⟨by norm_num, by simp only [hq]; split_ifs <;> norm_num,
      by simp only [rr]; split_ifs <;> linarith⟩, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrFun h 0; rw [q0] at this; norm_num [hp] at this
  · intro h; have := congrFun h 0; simp [hp, rr] at this; linarith
  · intro h; have := congrFun h 0; simp [rr] at this; rw [q0] at this; linarith
  · rw [← hF0]; exact h1

end OMA.S_mo_272457.Aux

theorem OMA.solution : type_of% @OMA.S_mo_272457.main := by
  exact ⟨fun G _ _ p q r hp hq hr hqpos a _ ha =>
    OMA.S_mo_272457.Aux.part1 p q r hp hq hr hqpos a ha, OMA.S_mo_272457.Aux.part2⟩
