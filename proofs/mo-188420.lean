import OMAStatements.S_mo_188420

open OMA.S_mo_188420

namespace OMA.P_mo_188420

open Set Topology Filter Complex

/-! ### Section 1: The topological invariant G(K) -/

def NZ (K : Set ℂ) : Type := { f : C(K, ℂ) // ∀ z, f z ≠ 0 }

lemma NZ.ext {K : Set ℂ} {f g : NZ K} (h : ∀ z, f.1 z = g.1 z) : f = g :=
  Subtype.ext (ContinuousMap.ext h)

noncomputable instance instCommGroupNZ (K : Set ℂ) : CommGroup (NZ K) where
  mul f g := ⟨f.1 * g.1, fun z => mul_ne_zero (f.2 z) (g.2 z)⟩
  one := ⟨ContinuousMap.const _ 1, fun _ => one_ne_zero⟩
  inv f := ⟨⟨fun z => (f.1 z)⁻¹, f.1.continuous.inv₀ f.2⟩, fun z => inv_ne_zero (f.2 z)⟩
  mul_assoc f g h := NZ.ext fun z => mul_assoc (f.1 z) (g.1 z) (h.1 z)
  one_mul f := NZ.ext fun z => one_mul (f.1 z)
  mul_one f := NZ.ext fun z => mul_one (f.1 z)
  inv_mul_cancel f := NZ.ext fun z => inv_mul_cancel₀ (f.2 z)
  mul_comm f g := NZ.ext fun z => mul_comm (f.1 z) (g.1 z)

@[simp] lemma NZ.coe_one {K : Set ℂ} (z : K) : ((1 : NZ K).1 z) = 1 := rfl
@[simp] lemma NZ.coe_mul {K : Set ℂ} (f g : NZ K) (z : K) : ((f * g).1 z) = f.1 z * g.1 z := rfl
@[simp] lemma NZ.coe_inv {K : Set ℂ} (f : NZ K) (z : K) : ((f⁻¹).1 z) = (f.1 z)⁻¹ := rfl

lemma NZ.coe_pow {K : Set ℂ} (f : NZ K) (k : ℕ) (z : K) : ((f ^ k).1 z) = (f.1 z) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ, ih]

lemma NZ.coe_zpow {K : Set ℂ} (f : NZ K) (n : ℤ) (z : K) : ((f ^ n).1 z) = (f.1 z) ^ n := by
  cases n with
  | ofNat k => simp [NZ.coe_pow]
  | negSucc k => simp [zpow_negSucc, NZ.coe_pow]

lemma NZ.coe_prod {ι : Type*} {K : Set ℂ} (s : Finset ι) (f : ι → NZ K) (z : K) :
    ((∏ i ∈ s, f i).1 z) = ∏ i ∈ s, (f i).1 z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.prod_insert ha, ih]

def ExpSubgroup (K : Set ℂ) : Subgroup (NZ K) where
  carrier := { f | ∃ u : C(K, ℂ), ∀ z, f.1 z = Complex.exp (u z) }
  mul_mem' := by
    rintro f g ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨u + v, fun z => ?_⟩
    simp [hu z, hv z, Complex.exp_add]
  one_mem' := ⟨0, fun _ => by simp⟩
  inv_mem' := by
    rintro f ⟨u, hu⟩
    refine ⟨-u, fun z => ?_⟩
    simp [hu z, Complex.exp_neg]

abbrev CohomG (K : Set ℂ) : Type := NZ K ⧸ ExpSubgroup K

def IsInfCyclic (A : Type*) [Group A] : Prop :=
  ∃ g : A, (∀ n : ℤ, g ^ n = 1 → n = 0) ∧ (∀ x : A, ∃ n : ℤ, x = g ^ n)

noncomputable def pullbackNZ {K₁ K₂ : Set ℂ} (e : K₁ ≃ₜ K₂) : NZ K₂ →* NZ K₁ where
  toFun f := ⟨f.1.comp ⟨e, e.continuous⟩, fun z => f.2 (e z)⟩
  map_one' := NZ.ext fun _ => rfl
  map_mul' _ _ := NZ.ext fun _ => rfl

noncomputable def pullbackG {K₁ K₂ : Set ℂ} (e : K₁ ≃ₜ K₂) : CohomG K₂ ≃* CohomG K₁ :=
  let φ : CohomG K₂ →* CohomG K₁ :=
    QuotientGroup.lift (ExpSubgroup K₂)
      ((QuotientGroup.mk' (ExpSubgroup K₁)).comp (pullbackNZ e))
      (by
        rintro f ⟨u, hu⟩
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff]
        exact ⟨u.comp ⟨e, e.continuous⟩, fun z => hu (e z)⟩)
  let ψ : CohomG K₁ →* CohomG K₂ :=
    QuotientGroup.lift (ExpSubgroup K₁)
      ((QuotientGroup.mk' (ExpSubgroup K₂)).comp (pullbackNZ e.symm))
      (by
        rintro f ⟨u, hu⟩
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff]
        exact ⟨u.comp ⟨e.symm, e.symm.continuous⟩, fun z => hu (e.symm z)⟩)
  { toFun := φ
    invFun := ψ
    left_inv := fun x => by
      induction x using QuotientGroup.induction_on with
      | H f =>
        change QuotientGroup.mk (pullbackNZ e.symm (pullbackNZ e f)) = QuotientGroup.mk f
        congr 1
        exact NZ.ext fun z => by change f.1 (e (e.symm z)) = f.1 z; simp
    right_inv := fun x => by
      induction x using QuotientGroup.induction_on with
      | H f =>
        change QuotientGroup.mk (pullbackNZ e (pullbackNZ e.symm f)) = QuotientGroup.mk f
        congr 1
        exact NZ.ext fun z => by change f.1 (e.symm (e z)) = f.1 z; simp
    map_mul' := φ.map_mul }

lemma isInfCyclic_of_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    IsInfCyclic A ↔ IsInfCyclic B := by
  constructor
  · rintro ⟨g, hord, hgen⟩
    refine ⟨e g, fun n hn => hord n ?_, fun y => ?_⟩
    · apply e.injective
      simpa [map_zpow] using hn
    · rcases hgen (e.symm y) with ⟨n, hn⟩
      refine ⟨n, ?_⟩
      calc y = e (e.symm y) := (e.apply_symm_apply y).symm
        _ = e (g ^ n) := by rw [hn]
        _ = (e g) ^ n := map_zpow e g n
  · rintro ⟨g, hord, hgen⟩
    refine ⟨e.symm g, fun n hn => hord n ?_, fun x => ?_⟩
    · apply e.symm.injective
      simpa [map_zpow] using hn
    · rcases hgen (e x) with ⟨n, hn⟩
      refine ⟨n, ?_⟩
      calc x = e.symm (e x) := (e.symm_apply_apply x).symm
        _ = e.symm (g ^ n) := by rw [hn]
        _ = (e.symm g) ^ n := map_zpow e.symm g n

lemma isInfCyclic_of_homeomorph {K₁ K₂ : Set ℂ} (e : K₁ ≃ₜ K₂) :
    IsInfCyclic (CohomG K₁) ↔ IsInfCyclic (CohomG K₂) :=
  (isInfCyclic_of_mulEquiv (pullbackG e)).symm

/-! ### Section 2: Complex logarithms, lifting, and path increments -/

lemma mem_slitPlane_of_norm_sub_one_lt_one {z : ℂ} (h : ‖z - 1‖ < 1) : z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : (1 - z).re ≤ ‖1 - z‖ := Complex.re_le_norm (1 - z)
  rw [norm_sub_rev] at hre
  have h1 : 1 - z.re ≤ ‖z - 1‖ := by simpa using hre
  linarith

lemma continuousOn_complex_ext {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : IsClosed s) (ht : IsClosed t) {f : X → ℂ}
    (hfs : ContinuousOn f s) (hft : ContinuousOn f t) : ContinuousOn f (s ∪ t) :=
  hfs.union_of_isClosed hft hs ht

lemma exists_lift_Icc {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0) :
    ∃ u : ℝ → ℂ, ContinuousOn u (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (u t) = f t := by
  have hcomp : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hne_set : (Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  have hnorm_cont : ContinuousOn (fun t => ‖f t‖) (Icc 0 1) := continuous_norm.comp_continuousOn hf
  obtain ⟨t₀, ht₀, hmin⟩ := hcomp.exists_isMinOn hne_set hnorm_cont
  have hc : 0 < ‖f t₀‖ := norm_pos_iff.mpr (hne t₀ ht₀)
  have huc : UniformContinuousOn f (Icc 0 1) := hcomp.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_prop⟩ := huc (‖f t₀‖) hc
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h0
    have : N = 0 := Nat.eq_zero_of_not_pos h0
    subst this
    have : (0 : ℝ) < 1 / δ := one_div_pos.mpr hδ
    linarith
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hinv_lt : (1 : ℝ) / N < δ := (div_lt_iff₀ hNreal).mpr ((div_lt_iff₀ hδ).mp hN |>.trans_eq (mul_comm _ _))
  have hstep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |t - s| ≤ 1 / (N : ℝ) →
      f t / f s ∈ Complex.slitPlane := by
    intro s hs t ht hst
    apply mem_slitPlane_of_norm_sub_one_lt_one
    have hfs : f s ≠ 0 := hne s hs
    have hdist : dist (f t) (f s) < ‖f t₀‖ := hδ_prop t ht s hs (by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt hst hinv_lt)
    rw [dist_eq_norm] at hdist
    have hnorm_fs : ‖f t₀‖ ≤ ‖f s‖ := hmin hs
    have heq : f t / f s - 1 = (f t - f s) / f s := by field_simp [hfs]
    rw [heq, norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hfs)).mpr (lt_of_lt_of_le hdist hnorm_fs)
  suffices ∀ k : ℕ, k ≤ N → ∃ u : ℝ → ℂ, ContinuousOn u (Icc 0 ((k : ℝ) / N)) ∧
      ∀ t ∈ Icc (0 : ℝ) ((k : ℝ) / N), Complex.exp (u t) = f t by
    obtain ⟨u, hu, hexp⟩ := this N le_rfl
    rw [div_self hNreal.ne'] at hu hexp
    exact ⟨u, hu, hexp⟩
  intro k hk
  induction k with
  | zero =>
    refine ⟨fun _ => Complex.log (f 0), continuousOn_const, fun t ht => ?_⟩
    simp only [Nat.cast_zero, zero_div, Icc_self, mem_singleton_iff] at ht
    subst ht
    exact Complex.exp_log (hne 0 (by norm_num))
  | succ k ih =>
    obtain ⟨uk, huk, hexpk⟩ := ih (Nat.le_of_succ_le hk)
    set a : ℝ := (k : ℝ) / N
    set b : ℝ := ((k + 1 : ℕ) : ℝ) / N
    have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg k) hNreal.le
    have hab : a ≤ b := div_le_div_of_nonneg_right (by norm_cast; omega) hNreal.le
    have hb1 : b ≤ 1 := (div_le_one hNreal).mpr (by exact_mod_cast hk)
    have ha1 : a ≤ 1 := le_trans hab hb1
    have hba : b - a = 1 / (N : ℝ) := by
      simp only [a, b, Nat.cast_add, Nat.cast_one]
      ring
    let u : ℝ → ℂ := fun t => if t ≤ a then uk t else uk a + Complex.log (f t / f a)
    have hu_left : ContinuousOn u (Icc 0 a) := huk.congr (fun t ht => by simp [u, ht.2])
    have hu_right : ContinuousOn u (Icc a b) := by
      have hagree : EqOn u (fun t => uk a + Complex.log (f t / f a)) (Icc a b) := by
        intro t ht
        by_cases hta : t ≤ a
        · have heq : t = a := le_antisymm hta ht.1
          subst heq
          simp [u, div_self (hne a ⟨ha0, ha1⟩)]
        · simp [u, hta]
      refine ContinuousOn.congr ?_ hagree
      refine continuousOn_const.add (ContinuousOn.clog ?_ ?_)
      · exact (hf.mono (Icc_subset_Icc ha0 hb1)).div continuousOn_const (fun _ _ => hne a ⟨ha0, ha1⟩)
      · intro t ht
        apply hstep a ⟨ha0, ha1⟩ t ⟨le_trans ha0 ht.1, le_trans ht.2 hb1⟩
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1), ← hba]
        linarith [ht.2]
    have hunion : Icc (0 : ℝ) a ∪ Icc a b = Icc 0 b := Icc_union_Icc_eq_Icc ha0 hab
    refine ⟨u, ?_, ?_⟩
    · rw [← hunion]
      exact continuousOn_complex_ext isClosed_Icc isClosed_Icc hu_left hu_right
    · intro t ht
      by_cases hta : t ≤ a
      · simp only [u, if_pos hta]
        exact hexpk t ⟨ht.1, hta⟩
      · simp only [u, if_neg hta]
        rw [Complex.exp_add, hexpk a ⟨ha0, le_rfl⟩, Complex.exp_log]
        · exact mul_div_cancel₀ (f t) (hne a ⟨ha0, ha1⟩)
        · exact div_ne_zero (hne t ⟨ht.1, le_trans ht.2 hb1⟩) (hne a ⟨ha0, ha1⟩)

lemma exists_lift_rect {F : ℝ × ℝ → ℂ}
    (hF : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hne : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, F p ≠ 0) :
    ∃ u : ℝ × ℝ → ℂ, ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Complex.exp (u p) = F p := by
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hne_set : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).Nonempty := ⟨(0, 0), by norm_num⟩
  have hnorm_cont : ContinuousOn (fun p => ‖F p‖) (Icc 0 1 ×ˢ Icc 0 1) :=
    continuous_norm.comp_continuousOn hF
  obtain ⟨p₀, hp₀, hmin⟩ := hcomp.exists_isMinOn hne_set hnorm_cont
  have hc : 0 < ‖F p₀‖ := norm_pos_iff.mpr (hne p₀ hp₀)
  have huc : UniformContinuousOn F (Icc 0 1 ×ˢ Icc 0 1) :=
    hcomp.uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_prop⟩ := huc (‖F p₀‖) hc
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h0
    have : N = 0 := Nat.eq_zero_of_not_pos h0
    subst this
    have : (0 : ℝ) < 1 / δ := one_div_pos.mpr hδ
    linarith
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hinv_lt : (1 : ℝ) / N < δ := (div_lt_iff₀ hNreal).mpr ((div_lt_iff₀ hδ).mp hN |>.trans_eq (mul_comm _ _))
  have hstep : ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |s₂ - s₁| ≤ 1 / (N : ℝ) → F (s₂, t) / F (s₁, t) ∈ Complex.slitPlane := by
    intro s₁ hs₁ s₂ hs₂ t ht hss
    apply mem_slitPlane_of_norm_sub_one_lt_one
    have hFs : F (s₁, t) ≠ 0 := hne (s₁, t) ⟨hs₁, ht⟩
    have hdist : dist (F (s₂, t)) (F (s₁, t)) < ‖F p₀‖ := by
      apply hδ_prop (s₂, t) ⟨hs₂, ht⟩ (s₁, t) ⟨hs₁, ht⟩
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, max_eq_left (abs_nonneg _)]
      exact lt_of_le_of_lt hss hinv_lt
    rw [dist_eq_norm] at hdist
    have hnorm_Fs : ‖F p₀‖ ≤ ‖F (s₁, t)‖ := hmin ⟨hs₁, ht⟩
    have heq : F (s₂, t) / F (s₁, t) - 1 = (F (s₂, t) - F (s₁, t)) / F (s₁, t) := by field_simp [hFs]
    rw [heq, norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hFs)).mpr (lt_of_lt_of_le hdist hnorm_Fs)
  suffices ∀ k : ℕ, k ≤ N → ∃ u : ℝ × ℝ → ℂ,
      ContinuousOn u (Icc 0 ((k : ℝ) / N) ×ˢ Icc 0 1) ∧
      ∀ p ∈ Icc (0 : ℝ) ((k : ℝ) / N) ×ˢ Icc (0 : ℝ) 1, Complex.exp (u p) = F p by
    obtain ⟨u, hu, hexp⟩ := this N le_rfl
    rw [div_self hNreal.ne'] at hu hexp
    exact ⟨u, hu, hexp⟩
  intro k hk
  induction k with
  | zero =>
    have hf0 : ContinuousOn (fun t => F (0, t)) (Icc 0 1) :=
      hF.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨by norm_num, ht⟩)
    obtain ⟨ℓ, hℓ, hexpℓ⟩ := exists_lift_Icc hf0 (fun t ht => hne (0, t) ⟨by norm_num, ht⟩)
    refine ⟨fun p => ℓ p.2, hℓ.comp continuousOn_snd (fun p hp => hp.2), fun p hp => ?_⟩
    simp only [Nat.cast_zero, zero_div, Icc_self, mem_prod, mem_singleton_iff] at hp
    have : p = (0, p.2) := Prod.ext hp.1 rfl
    rw [this]
    exact hexpℓ p.2 hp.2
  | succ k ih =>
    obtain ⟨uk, huk, hexpk⟩ := ih (Nat.le_of_succ_le hk)
    set a : ℝ := (k : ℝ) / N
    set b : ℝ := ((k + 1 : ℕ) : ℝ) / N
    have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg k) hNreal.le
    have hab : a ≤ b := div_le_div_of_nonneg_right (by norm_cast; omega) hNreal.le
    have hb1 : b ≤ 1 := (div_le_one hNreal).mpr (by exact_mod_cast hk)
    have ha1 : a ≤ 1 := le_trans hab hb1
    have hba : b - a = 1 / (N : ℝ) := by
      simp only [a, b, Nat.cast_add, Nat.cast_one]
      ring
    let u : ℝ × ℝ → ℂ := fun p =>
      if p.1 ≤ a then uk p else uk (a, p.2) + Complex.log (F p / F (a, p.2))
    have hu_left : ContinuousOn u (Icc 0 a ×ˢ Icc 0 1) :=
      huk.congr (fun p hp => by simp [u, hp.1.2])
    have hu_right : ContinuousOn u (Icc a b ×ˢ Icc 0 1) := by
      have hagree : EqOn u (fun p => uk (a, p.2) + Complex.log (F p / F (a, p.2)))
          (Icc a b ×ˢ Icc 0 1) := by
        intro p hp
        by_cases hpa : p.1 ≤ a
        · have heq : p.1 = a := le_antisymm hpa hp.1.1
          have hp_eq : p = (a, p.2) := Prod.ext heq rfl
          rw [hp_eq]
          simp only [u, le_rfl, if_true, div_self (hne (a, p.2) ⟨⟨ha0, ha1⟩, hp.2⟩),
            Complex.log_one, add_zero]
        · simp [u, hpa]
      refine ContinuousOn.congr ?_ hagree
      have huk_a : ContinuousOn (fun p : ℝ × ℝ => uk (a, p.2)) (Icc a b ×ˢ Icc 0 1) :=
        huk.comp (continuousOn_const.prodMk continuousOn_snd) (fun p hp => ⟨⟨ha0, le_rfl⟩, hp.2⟩)
      have hF_ab : ContinuousOn F (Icc a b ×ˢ Icc 0 1) :=
        hF.mono (prod_mono (Icc_subset_Icc ha0 hb1) Subset.rfl)
      have hF_a : ContinuousOn (fun p : ℝ × ℝ => F (a, p.2)) (Icc a b ×ˢ Icc 0 1) :=
        hF.comp (continuousOn_const.prodMk continuousOn_snd) (fun p hp => ⟨⟨ha0, ha1⟩, hp.2⟩)
      refine huk_a.add (ContinuousOn.clog (hF_ab.div hF_a ?_) ?_)
      · intro p hp
        exact hne (a, p.2) ⟨⟨ha0, ha1⟩, hp.2⟩
      · intro p hp
        apply hstep a ⟨ha0, ha1⟩ p.1 ⟨le_trans ha0 hp.1.1, le_trans hp.1.2 hb1⟩ p.2 hp.2
        rw [abs_of_nonneg (sub_nonneg.mpr hp.1.1), ← hba]
        linarith [hp.1.2]
    have hunion : (Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) 1) ∪ (Icc a b ×ˢ Icc 0 1) =
        Icc 0 b ×ˢ Icc 0 1 := by
      rw [← union_prod, Icc_union_Icc_eq_Icc ha0 hab]
    refine ⟨u, ?_, ?_⟩
    · rw [← hunion]
      exact continuousOn_complex_ext (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
        hu_left hu_right
    · intro p hp
      by_cases hpa : p.1 ≤ a
      · simp only [u, if_pos hpa]
        exact hexpk p ⟨⟨hp.1.1, hpa⟩, hp.2⟩
      · simp only [u, if_neg hpa]
        rw [Complex.exp_add, hexpk (a, p.2) ⟨⟨ha0, le_rfl⟩, hp.2⟩, Complex.exp_log]
        · exact mul_div_cancel₀ (F p) (hne (a, p.2) ⟨⟨ha0, ha1⟩, hp.2⟩)
        · exact div_ne_zero (hne p ⟨⟨hp.1.1, le_trans hp.1.2 hb1⟩, hp.2⟩)
            (hne (a, p.2) ⟨⟨ha0, ha1⟩, hp.2⟩)

lemma lift_sub_eq_const_of_isPreconnected {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {u v : X → ℂ} (hu : ContinuousOn u s) (hv : ContinuousOn v s)
    (heq : ∀ x ∈ s, Complex.exp (u x) = Complex.exp (v x)) :
    ∀ x ∈ s, ∀ y ∈ s, u x - v x = u y - v y := by
  intro x hx y hy
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  let d : X → ℂ := fun z => (u z - v z) / (2 * Real.pi * Complex.I)
  have hd_cont : ContinuousOn d s := (hu.sub hv).div_const _
  have hd_int : ∀ z ∈ s, ∃ n : ℤ, d z = (n : ℂ) := by
    intro z hz
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (heq z hz)
    refine ⟨n, ?_⟩
    simp only [d, hn, add_sub_cancel_left]
    field_simp [h2pi]
  let U : Set X := { z | ‖d z - d x‖ < 1 / 2 }
  let V : Set X := { z | 1 / 2 < ‖d z - d x‖ }
  have hU : IsOpen (Subtype.val ⁻¹' U : Set s) := by
    have h1 : Continuous (fun z : s => ‖d z - d x‖) :=
      continuous_norm.comp ((continuousOn_iff_continuous_restrict.mp hd_cont).sub continuous_const)
    exact isOpen_lt h1 continuous_const
  have hV : IsOpen (Subtype.val ⁻¹' V : Set s) := by
    have h1 : Continuous (fun z : s => ‖d z - d x‖) :=
      continuous_norm.comp ((continuousOn_iff_continuous_restrict.mp hd_cont).sub continuous_const)
    exact isOpen_lt continuous_const h1
  have hcover : ∀ z : s, z ∈ (Subtype.val ⁻¹' U : Set s) ∨ z ∈ (Subtype.val ⁻¹' V : Set s) := by
    intro z
    obtain ⟨n, hn⟩ := hd_int z z.2
    obtain ⟨m, hm⟩ := hd_int x hx
    by_cases hnm : n = m
    · left
      simp only [mem_preimage, U, mem_ofPred_eq, hn, hm, hnm, sub_self, norm_zero]
      norm_num
    · right
      simp only [mem_preimage, V, mem_ofPred_eq, hn, hm]
      have h1 : (1 : ℝ) ≤ ‖(n : ℂ) - (m : ℂ)‖ := by
        rw [← Int.cast_sub, Complex.norm_intCast]
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hnm)
      linarith
  have hdisj : Disjoint (Subtype.val ⁻¹' U : Set s) (Subtype.val ⁻¹' V : Set s) := by
    rw [Set.disjoint_iff]
    rintro z ⟨hzU, hzV⟩
    simp only [mem_preimage, U, V, mem_ofPred_eq] at hzU hzV
    linarith
  have hs_conn : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  have hxU : (⟨x, hx⟩ : s) ∈ (Subtype.val ⁻¹' U : Set s) := by
    simp [U]
  have hyU : (⟨y, hy⟩ : s) ∈ (Subtype.val ⁻¹' U : Set s) := by
    by_contra hy_not
    have hyV : (⟨y, hy⟩ : s) ∈ (Subtype.val ⁻¹' V : Set s) := (hcover ⟨y, hy⟩).resolve_left hy_not
    have hclopen : IsClopen (Subtype.val ⁻¹' U : Set s) := by
      refine ⟨?_, hU⟩
      rw [← isOpen_compl_iff]
      have : (Subtype.val ⁻¹' U : Set s)ᶜ = (Subtype.val ⁻¹' V : Set s) := by
        ext z
        constructor
        · intro hz; exact (hcover z).resolve_left hz
        · intro hz hzU; exact hdisj.le_bot ⟨hzU, hz⟩
      rw [this]
      exact hV
    have hfull : (Subtype.val ⁻¹' U : Set s) = univ :=
      hclopen.eq_univ ⟨⟨x, hx⟩, hxU⟩
    rw [hfull] at hy_not
    exact hy_not (mem_univ _)
  obtain ⟨n, hn⟩ := hd_int y hy
  obtain ⟨m, hm⟩ := hd_int x hx
  have hnm : n = m := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ ‖(n : ℂ) - (m : ℂ)‖ := by
      rw [← Int.cast_sub, Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
    simp only [mem_preimage, U, mem_ofPred_eq, hn, hm] at hyU
    linarith
  have hd_eq : d x = d y := by rw [hm, hn, hnm]
  simp only [d] at hd_eq
  exact (div_left_inj' h2pi).mp hd_eq

noncomputable def pathInc (f : ℝ → ℂ) (hf : ContinuousOn f (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0) : ℂ :=
  let u := (exists_lift_Icc hf hne).choose
  u 1 - u 0

lemma pathInc_eq_of_lift {f u : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0)
    (hu : ContinuousOn u (Icc 0 1)) (hexp : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (u t) = f t) :
    pathInc f hf hne = u 1 - u 0 := by
  unfold pathInc
  set v := (exists_lift_Icc hf hne).choose
  have hv := (exists_lift_Icc hf hne).choose_spec
  have hconst := lift_sub_eq_const_of_isPreconnected isPreconnected_Icc hv.1 hu
    (fun t ht => by rw [hv.2 t ht, hexp t ht]) 1 (by norm_num) 0 (by norm_num)
  linear_combination hconst

lemma pathInc_congr {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) (hnef : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0)
    (hg : ContinuousOn g (Icc 0 1)) (hneg : ∀ t ∈ Icc (0 : ℝ) 1, g t ≠ 0)
    (heq : EqOn f g (Icc 0 1)) :
    pathInc f hf hnef = pathInc g hg hneg := by
  obtain ⟨u, hu, hexp⟩ := exists_lift_Icc hg hneg
  rw [pathInc_eq_of_lift hf hnef hu (fun t ht => by rw [hexp t ht, heq ht]),
    pathInc_eq_of_lift hg hneg hu hexp]

lemma pathInc_mul {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) (hnef : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0)
    (hg : ContinuousOn g (Icc 0 1)) (hneg : ∀ t ∈ Icc (0 : ℝ) 1, g t ≠ 0) :
    pathInc (fun t => f t * g t) (hf.mul hg) (fun t ht => mul_ne_zero (hnef t ht) (hneg t ht)) =
      pathInc f hf hnef + pathInc g hg hneg := by
  obtain ⟨u, hu, hexpu⟩ := exists_lift_Icc hf hnef
  obtain ⟨v, hv, hexpv⟩ := exists_lift_Icc hg hneg
  rw [pathInc_eq_of_lift hf hnef hu hexpu, pathInc_eq_of_lift hg hneg hv hexpv,
    pathInc_eq_of_lift _ _ (u := fun t => u t + v t) (hu.add hv)
      (fun t ht => by simp [Complex.exp_add, hexpu t ht, hexpv t ht])]
  ring

lemma pathInc_div {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) (hnef : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0)
    (hg : ContinuousOn g (Icc 0 1)) (hneg : ∀ t ∈ Icc (0 : ℝ) 1, g t ≠ 0) :
    pathInc (fun t => f t / g t) (hf.div hg hneg) (fun t ht => div_ne_zero (hnef t ht) (hneg t ht)) =
      pathInc f hf hnef - pathInc g hg hneg := by
  obtain ⟨u, hu, hexpu⟩ := exists_lift_Icc hf hnef
  obtain ⟨v, hv, hexpv⟩ := exists_lift_Icc hg hneg
  rw [pathInc_eq_of_lift hf hnef hu hexpu, pathInc_eq_of_lift hg hneg hv hexpv,
    pathInc_eq_of_lift _ _ (u := fun t => u t - v t) (hu.sub hv)
      (fun t ht => by simp [Complex.exp_sub, hexpu t ht, hexpv t ht])]
  ring

lemma pathInc_zpow {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) (hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0)
    (n : ℤ) :
    pathInc (fun t => f t ^ n) (hf.zpow₀ n (fun t ht => Or.inl (hne t ht)))
      (fun t ht => zpow_ne_zero n (hne t ht)) = (n : ℂ) * pathInc f hf hne := by
  obtain ⟨u, hu, hexpu⟩ := exists_lift_Icc hf hne
  rw [pathInc_eq_of_lift hf hne hu hexpu,
    pathInc_eq_of_lift _ _ (u := fun t => (n : ℂ) * u t) (continuousOn_const.mul hu)
      (fun t ht => by rw [Complex.exp_int_mul, hexpu t ht])]
  ring

lemma pathInc_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Icc 0 1))
    (hne : ∀ i ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, f i t ≠ 0) :
    pathInc (fun t => ∏ i ∈ s, f i t)
      (continuousOn_finsetProd s hf)
      (fun t ht => Finset.prod_ne_zero_iff.mpr (fun i hi => hne i hi t ht)) =
      ∑ i ∈ s.attach, pathInc (f i.1) (hf i.1 i.2) (hne i.1 i.2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.attach_empty, Finset.sum_empty]
    exact (pathInc_eq_of_lift _ _ (u := fun _ => 0) continuousOn_const
      (fun _ _ => Complex.exp_zero)).trans (by ring)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hnea := hne a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, ContinuousOn (f i) (Icc 0 1) :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hnes : ∀ i ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, f i t ≠ 0 :=
      fun i hi => hne i (Finset.mem_insert_of_mem hi)
    rw [pathInc_mul hfa hnea (continuousOn_finsetProd s hfs)
      (fun t ht => Finset.prod_ne_zero_iff.mpr (fun i hi => hnes i hi t ht))]
    rw [ih hfs hnes]
    have hsum : ∑ i ∈ (insert a s).attach, pathInc (f i.1) (hf i.1 i.2) (hne i.1 i.2) =
        pathInc (f a) hfa hnea + ∑ i ∈ s.attach, pathInc (f i.1) (hfs i.1 i.2) (hnes i.1 i.2) := by
      rw [Finset.attach_insert, Finset.sum_insert (by simp [ha])]
      congr 1
      exact (Finset.sum_nbij
        (fun x : {x // x ∈ s} => (⟨x.1, Finset.mem_insert_of_mem x.2⟩ : {x // x ∈ insert a s}))
        (fun x hx => Finset.mem_image_of_mem _ hx)
        (fun x _ y _ h => Subtype.ext (congr_arg (fun t : {x // x ∈ insert a s} => t.1) h))
        (fun y hy => by
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          exact ⟨x, hx, rfl⟩)
        (fun _ _ => rfl)).symm
    rw [hsum]

lemma exp_pathInc {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) (hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0) :
    Complex.exp (pathInc f hf hne) = f 1 / f 0 := by
  obtain ⟨u, hu, hexp⟩ := exists_lift_Icc hf hne
  rw [pathInc_eq_of_lift hf hne hu hexp, Complex.exp_sub, hexp 1 (by norm_num), hexp 0 (by norm_num)]

lemma pathInc_homotopy {F : ℝ × ℝ → ℂ}
    (hF : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hne : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, F p ≠ 0)
    (hloop : ∀ s ∈ Icc (0 : ℝ) 1, F (s, 0) = F (s, 1)) :
    pathInc (fun t => F (0, t))
      (hF.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨by norm_num, ht⟩))
      (fun t ht => hne (0, t) ⟨by norm_num, ht⟩) =
    pathInc (fun t => F (1, t))
      (hF.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨by norm_num, ht⟩))
      (fun t ht => hne (1, t) ⟨by norm_num, ht⟩) := by
  obtain ⟨u, hu, hexp⟩ := exists_lift_rect hF hne
  have hu0 : ContinuousOn (fun t => u (0, t)) (Icc 0 1) :=
    hu.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨by norm_num, ht⟩)
  have hu1 : ContinuousOn (fun t => u (1, t)) (Icc 0 1) :=
    hu.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨by norm_num, ht⟩)
  rw [pathInc_eq_of_lift _ _ hu0 (fun t ht => hexp (0, t) ⟨by norm_num, ht⟩),
    pathInc_eq_of_lift _ _ hu1 (fun t ht => hexp (1, t) ⟨by norm_num, ht⟩)]
  have h1 : ContinuousOn (fun s => u (s, 1)) (Icc 0 1) :=
    hu.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, by norm_num⟩)
  have h0 : ContinuousOn (fun s => u (s, 0)) (Icc 0 1) :=
    hu.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, by norm_num⟩)
  exact lift_sub_eq_const_of_isPreconnected isPreconnected_Icc h1 h0
    (fun s hs => by
      rw [hexp (s, 1) ⟨hs, by norm_num⟩, hexp (s, 0) ⟨hs, by norm_num⟩, hloop s hs])
    0 (by norm_num) 1 (by norm_num)

lemma eq_in_CohomG_of_homotopy {K : Set ℂ} (hK : IsCompact K) (H : ℝ × ℂ → ℂ)
    (hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ K))
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ K, H (s, z) ≠ 0) :
    (QuotientGroup.mk
      ⟨⟨fun z : K => H (0, z.1),
        (hH.comp (continuousOn_const.prodMk continuousOn_id)
          (fun z hz => mem_prod.mpr ⟨mem_Icc.mpr ⟨le_rfl, zero_le_one⟩, hz⟩)).domRestrict⟩,
       fun z => hne 0 (mem_Icc.mpr ⟨le_rfl, zero_le_one⟩) z.1 z.2⟩ : CohomG K) =
    QuotientGroup.mk
      ⟨⟨fun z : K => H (1, z.1),
        (hH.comp (continuousOn_const.prodMk continuousOn_id)
          (fun z hz => mem_prod.mpr ⟨mem_Icc.mpr ⟨zero_le_one, le_rfl⟩, hz⟩)).domRestrict⟩,
       fun z => hne 1 (mem_Icc.mpr ⟨zero_le_one, le_rfl⟩) z.1 z.2⟩ := by
  by_cases hKe : K = ∅
  · subst hKe
    congr 1
    exact NZ.ext fun z => False.elim z.2
  have hKne : K.Nonempty := nonempty_iff_ne_empty.mpr hKe
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ K) := isCompact_Icc.prod hK
  have hne_set : (Icc (0 : ℝ) 1 ×ˢ K).Nonempty := ⟨(0, hKne.some), by norm_num, hKne.some_mem⟩
  obtain ⟨p₀, hp₀, hmin⟩ := hcomp.exists_isMinOn hne_set (continuous_norm.comp_continuousOn hH)
  have hc : 0 < ‖H p₀‖ := norm_pos_iff.mpr (hne p₀.1 hp₀.1 p₀.2 hp₀.2)
  have huc : UniformContinuousOn H (Icc 0 1 ×ˢ K) := hcomp.uniformContinuousOn_of_continuous hH
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_prop⟩ := huc (‖H p₀‖) hc
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h0
    have : N = 0 := Nat.eq_zero_of_not_pos h0
    subst this
    have : (0 : ℝ) < 1 / δ := one_div_pos.mpr hδ
    linarith
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hinv_lt : (1 : ℝ) / N < δ := (div_lt_iff₀ hNreal).mpr ((div_lt_iff₀ hδ).mp hN |>.trans_eq (mul_comm _ _))
  apply QuotientGroup.eq.mpr
  change ∃ u : C(K, ℂ), ∀ z : K, (H (0, z.1))⁻¹ * H (1, z.1) = Complex.exp (u z)
  have hslit : ∀ k ∈ Finset.range N, ∀ z : K,
      H (((k + 1 : ℕ) : ℝ) / N, z.1) / H ((k : ℝ) / N, z.1) ∈ Complex.slitPlane := by
    intro k hk z
    have hkN : k < N := Finset.mem_range.mp hk
    have ha : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg k) hNreal.le, (div_le_one hNreal).mpr (by exact_mod_cast hkN.le)⟩
    have hb : ((k + 1 : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hNreal.le, (div_le_one hNreal).mpr (by exact_mod_cast hkN)⟩
    apply mem_slitPlane_of_norm_sub_one_lt_one
    have hHa : H ((k : ℝ) / N, z.1) ≠ 0 := hne _ ha z.1 z.2
    have hdist : dist (H (((k + 1 : ℕ) : ℝ) / N, z.1)) (H ((k : ℝ) / N, z.1)) < ‖H p₀‖ := by
      apply hδ_prop _ ⟨hb, z.2⟩ _ ⟨ha, z.2⟩
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
      have hdiff : ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / (N : ℝ) := by
        simp only [Nat.cast_add, Nat.cast_one]; ring
      rw [hdiff, abs_of_pos (one_div_pos.mpr hNreal)]
      exact hinv_lt
    rw [dist_eq_norm] at hdist
    have hnorm_Ha : ‖H p₀‖ ≤ ‖H ((k : ℝ) / N, z.1)‖ := hmin ⟨ha, z.2⟩
    have heq : H (((k + 1 : ℕ) : ℝ) / N, z.1) / H ((k : ℝ) / N, z.1) - 1 =
        (H (((k + 1 : ℕ) : ℝ) / N, z.1) - H ((k : ℝ) / N, z.1)) / H ((k : ℝ) / N, z.1) := by
      field_simp [hHa]
    rw [heq, norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hHa)).mpr (lt_of_lt_of_le hdist hnorm_Ha)
  let ufun : K → ℂ := fun z =>
    ∑ k ∈ Finset.range N, Complex.log (H (((k + 1 : ℕ) : ℝ) / N, z.1) / H ((k : ℝ) / N, z.1))
  have hu_cont : Continuous ufun := by
    refine continuous_finset_sum _ fun k hk => ?_
    have hkN : k < N := Finset.mem_range.mp hk
    have ha : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg k) hNreal.le, (div_le_one hNreal).mpr (by exact_mod_cast hkN.le)⟩
    have hb : ((k + 1 : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hNreal.le, (div_le_one hNreal).mpr (by exact_mod_cast hkN)⟩
    have h1 : Continuous (fun z : K => H (((k + 1 : ℕ) : ℝ) / N, z.1)) :=
      (hH.comp (continuousOn_const.prodMk continuousOn_id) (fun z hz => ⟨hb, hz⟩)).domRestrict
    have h2 : Continuous (fun z : K => H ((k : ℝ) / N, z.1)) :=
      (hH.comp (continuousOn_const.prodMk continuousOn_id) (fun z hz => ⟨ha, hz⟩)).domRestrict
    rw [continuous_iff_continuousAt]
    intro z
    exact (h1.div h2 (fun w => hne _ ha w.1 w.2)).continuousAt.clog (hslit k hk z)
  refine ⟨⟨ufun, hu_cont⟩, fun z => ?_⟩
  simp only [ContinuousMap.coe_mk, ufun, Complex.exp_sum]
  have hprod : ∏ k ∈ Finset.range N,
      Complex.exp (Complex.log (H (((k + 1 : ℕ) : ℝ) / N, z.1) / H ((k : ℝ) / N, z.1))) =
      ∏ k ∈ Finset.range N, (H (((k + 1 : ℕ) : ℝ) / N, z.1) / H ((k : ℝ) / N, z.1)) := by
    refine Finset.prod_congr rfl fun k hk => Complex.exp_log (Complex.slitPlane_ne_zero (hslit k hk z))
  rw [hprod]
  have htelesc : ∀ m ≤ N,
      ∏ k ∈ Finset.range m, (H (((k + 1 : ℕ) : ℝ) / N, z.1) / H ((k : ℝ) / N, z.1)) =
      H ((m : ℝ) / N, z.1) / H (0, z.1) := by
    intro m hm
    induction m with
    | zero =>
      simp [div_self (hne 0 (by norm_num) z.1 z.2)]
    | succ m ih =>
      rw [Finset.prod_range_succ, ih (Nat.le_of_succ_le hm)]
      have hm_mem : (m : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg m) hNreal.le, (div_le_one hNreal).mpr (by exact_mod_cast Nat.le_of_succ_le hm)⟩
      have hHm : H ((m : ℝ) / N, z.1) ≠ 0 := hne _ hm_mem z.1 z.2
      field_simp [hHm]
  rw [htelesc N le_rfl, div_self hNreal.ne', div_eq_inv_mul]

/-! ### Section 3: Linear maps (z - p) and connected components of Kᶜ -/

def linNZ (K : Set ℂ) (p : ℂ) (hp : p ∉ K) : NZ K :=
  ⟨⟨fun z : K => z.1 - p, continuous_subtype_val.sub continuous_const⟩,
    fun z h => hp (sub_eq_zero.mp h ▸ z.2)⟩

noncomputable def linClass (K : Set ℂ) (p : ℂ) (hp : p ∉ K) : CohomG K :=
  QuotientGroup.mk (linNZ K p hp)

lemma linClass_eq_of_same_component {K : Set ℂ} (hK : IsCompact K) {p q : ℂ}
    (hp : p ∉ K) (hq : q ∉ K) (hcomp : q ∈ connectedComponentIn Kᶜ p) :
    linClass K p hp = linClass K q hq := by
  have hopen : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have hUopen : IsOpen (connectedComponentIn Kᶜ p) :=
    hopen.connectedComponentIn
  have hUconn : IsConnected (connectedComponentIn Kᶜ p) :=
    ⟨⟨p, mem_connectedComponentIn hp⟩, isPreconnected_connectedComponentIn⟩
  have hUpath : IsPathConnected (connectedComponentIn Kᶜ p) :=
    (hUopen.isConnected_iff_isPathConnected).mp hUconn
  obtain ⟨γ, hγ⟩ := hUpath.joinedIn p (mem_connectedComponentIn hp) q hcomp
  let H : ℝ × ℂ → ℂ := fun x => x.2 - γ ⟨max 0 (min 1 x.1), by
    constructor
    · exact le_max_left 0 _
    · exact max_le (by norm_num) (min_le_left 1 _)⟩
  have hγ_cont : Continuous (fun s : ℝ => (γ ⟨max 0 (min 1 s),
      ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 _)⟩⟩ : ℂ)) :=
    γ.continuous.comp (Continuous.subtype_mk
      (continuous_const.max (continuous_const.min continuous_id)) _)
  have hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ K) :=
    (continuous_snd.sub (hγ_cont.comp continuous_fst)).continuousOn
  have hH_ne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ K, H (s, z) ≠ 0 := by
    intro s hs z hz heq
    have hmem : γ ⟨max 0 (min 1 s), ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 _)⟩⟩ ∈
        connectedComponentIn Kᶜ p := hγ _
    have hnotK : γ ⟨max 0 (min 1 s), ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 _)⟩⟩ ∉ K :=
      connectedComponentIn_subset Kᶜ p hmem
    exact hnotK (sub_eq_zero.mp heq ▸ hz)
  have heqG := eq_in_CohomG_of_homotopy hK H hH_cont hH_ne
  have hL : linClass K p hp = QuotientGroup.mk
      ⟨⟨fun z : K => H (0, z.1),
        (hH_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun z hz => mem_prod.mpr ⟨mem_Icc.mpr ⟨le_rfl, zero_le_one⟩, hz⟩)).domRestrict⟩,
       fun z => hH_ne 0 (mem_Icc.mpr ⟨le_rfl, zero_le_one⟩) z.1 z.2⟩ := by
    unfold linClass
    congr 1
    exact NZ.ext fun z => by
      change z.1 - p = z.1 - γ ⟨max 0 (min 1 0), ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 _)⟩⟩
      have h0 : (⟨max 0 (min 1 (0 : ℝ)), ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 _)⟩⟩ :
          unitInterval) = 0 := by ext; norm_num
      rw [h0, γ.source]
  have hR : linClass K q hq = QuotientGroup.mk
      ⟨⟨fun z : K => H (1, z.1),
        (hH_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun z hz => mem_prod.mpr ⟨mem_Icc.mpr ⟨zero_le_one, le_rfl⟩, hz⟩)).domRestrict⟩,
       fun z => hH_ne 1 (mem_Icc.mpr ⟨zero_le_one, le_rfl⟩) z.1 z.2⟩ := by
    unfold linClass
    congr 1
    exact NZ.ext fun z => by
      change z.1 - q = z.1 - γ ⟨max 0 (min 1 1), ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 _)⟩⟩
      have h1 : (⟨max 0 (min 1 (1 : ℝ)), ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 _)⟩⟩ :
          unitInterval) = 1 := by ext; norm_num
      rw [h1, γ.target]
  rw [hL, hR]
  exact heqG

lemma linClass_eq_one_of_norm_gt {K : Set ℂ} {p : ℂ} (hp : p ∉ K)
    (hgt : ∀ z ∈ K, ‖z‖ < ‖p‖) : linClass K p hp = 1 := by
  by_cases hKe : K = ∅
  · subst hKe
    rw [linClass, QuotientGroup.eq_one_iff]
    exact ⟨0, fun z => False.elim z.2⟩
  have hKne : K.Nonempty := nonempty_iff_ne_empty.mpr hKe
  have hp_pos : 0 < ‖p‖ := lt_of_le_of_lt (norm_nonneg hKne.some) (hgt hKne.some hKne.some_mem)
  have hp_ne : p ≠ 0 := norm_pos_iff.mp hp_pos
  rw [linClass, QuotientGroup.eq_one_iff]
  have hslit : ∀ z : K, 1 - z.1 / p ∈ Complex.slitPlane := by
    intro z
    apply mem_slitPlane_of_norm_sub_one_lt_one
    rw [sub_sub_cancel_left, norm_neg, norm_div]
    exact (div_lt_one hp_pos).mpr (hgt z.1 z.2)
  refine ⟨⟨fun z : K => Complex.log (-p) + Complex.log (1 - z.1 / p), ?_⟩, fun z => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro z
    refine continuousAt_const.add ?_
    exact (continuous_const.sub (continuous_subtype_val.div_const p)).continuousAt.clog (hslit z)
  · simp only [ContinuousMap.coe_mk, linNZ, Complex.exp_add,
      Complex.exp_log (neg_ne_zero.mpr hp_ne),
      Complex.exp_log (Complex.slitPlane_ne_zero (hslit z))]
    field_simp [hp_ne]
    ring

lemma isPathConnected_exterior (R : ℝ) (hR : 0 < R) :
    IsPathConnected { z : ℂ | R < ‖z‖ } := by
  refine ⟨((R + 1 : ℝ) : ℂ), ?_, fun z hz => ?_⟩
  · simp only [mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < R + 1)]
    linarith
  have hz_pos : 0 < ‖z‖ := lt_trans hR hz
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  -- First go from R+1 to max (R+1) ‖z‖ radially, then rotate to z, then go radially
  -- Even simpler: z = ‖z‖ * exp(I * arg z), so interpolate radius linearly and angle linearly!
  let r₀ : ℝ := R + 1
  let r₁ : ℝ := ‖z‖
  let θ : ℝ := z.arg
  let γfun : unitInterval → ℂ := fun t =>
    (((1 - (t : ℝ)) * r₀ + (t : ℝ) * r₁ : ℝ) : ℂ) * Complex.exp (Complex.I * ((t : ℝ) * θ))
  refine ⟨⟨⟨γfun, ?_⟩, ?_, ?_⟩, fun t => ?_⟩
  · fun_prop
  · simp [γfun, r₀]
  · simp only [γfun, Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, Complex.ofReal_one, r₁, θ]
    rw [mul_comm Complex.I]
    exact Complex.norm_mul_exp_arg_mul_I z
  · change R < ‖γfun t‖
    simp only [γfun, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hrad : R < (1 - (t : ℝ)) * r₀ + (t : ℝ) * r₁ := by
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have : (1 - (t : ℝ)) * R + (t : ℝ) * R < (1 - (t : ℝ)) * r₀ + (t : ℝ) * r₁ := by
        by_cases h0 : (t : ℝ) = 0
        · simp [h0, r₀]
        · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm h0)
          have h1 : (1 - (t : ℝ)) * R ≤ (1 - (t : ℝ)) * r₀ :=
            mul_le_mul_of_nonneg_left (by linarith : R ≤ r₀) (by linarith)
          have h2 : (t : ℝ) * R < (t : ℝ) * r₁ := mul_lt_mul_of_pos_left hz ht_pos
          linarith
      linarith
    have hexp_norm : ‖Complex.exp (Complex.I * ((t : ℝ) * θ))‖ = 1 := by
      have : Complex.I * ((t : ℝ) * θ) = ((((t : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp_norm, mul_one, abs_of_pos (lt_trans hR hrad)]
    exact hrad

lemma exists_unbounded_component {K : Set ℂ} (hK : IsCompact K) :
    ∃ (R : ℝ) (_ : 0 < R) (uInf : ConnectedComponents ↥(Kᶜ)),
      (∀ z ∈ K, ‖z‖ < R) ∧
      (∀ p : ↥(Kᶜ), ConnectedComponents.mk p = uInf → linClass K p.1 p.2 = 1) ∧
      (∀ p : ↥(Kᶜ), ConnectedComponents.mk p ≠ uInf → ∀ z ∈ connectedComponentIn Kᶜ p.1, ‖z‖ ≤ R) := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_ball (0 : ℂ)
  let R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKsub : ∀ z ∈ K, ‖z‖ < R := fun z hz =>
    lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hR₀ hz) (le_max_left _ _)
  let E : Set ℂ := { z : ℂ | R < ‖z‖ }
  have hEsub : E ⊆ Kᶜ := fun z hz hzK => not_lt.mpr (le_of_lt (hKsub z hzK)) hz
  have hEconn : IsConnected E := (isPathConnected_exterior R hR).isConnected
  let pInf : ℂ := ((R + 1 : ℝ) : ℂ)
  have hpInfE : pInf ∈ E := by
    simp only [E, mem_ofPred_eq, pInf, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < R + 1)]
    linarith
  have hpInf : pInf ∈ Kᶜ := hEsub hpInfE
  let uInf : ConnectedComponents ↥(Kᶜ) := ConnectedComponents.mk ⟨pInf, hpInf⟩
  have hE_in_comp : E ⊆ connectedComponentIn Kᶜ pInf :=
    hEconn.isPreconnected.subset_connectedComponentIn hpInfE hEsub
  refine ⟨R, hR, uInf, hKsub, ?_, ?_⟩
  · intro p hp
    have hsame : p.1 ∈ connectedComponentIn Kᶜ pInf := by
      have h1 : connectedComponent p = connectedComponent ⟨pInf, hpInf⟩ :=
        ConnectedComponents.coe_eq_coe.mp hp
      have hmem : p ∈ connectedComponent (⟨pInf, hpInf⟩ : ↥(Kᶜ)) := h1 ▸ mem_connectedComponent
      rw [connectedComponentIn_eq_image hpInf]
      exact ⟨p, hmem, rfl⟩
    rw [← linClass_eq_of_same_component hK hpInf p.2 hsame]
    exact linClass_eq_one_of_norm_gt hpInf (fun z hz => lt_trans (hKsub z hz) hpInfE)
  · intro p hp z hz
    by_contra hgt
    push Not at hgt
    have hzE : z ∈ E := hgt
    have hz_inf : z ∈ connectedComponentIn Kᶜ pInf := hE_in_comp hzE
    have hcomp_eq : connectedComponentIn Kᶜ p.1 = connectedComponentIn Kᶜ pInf :=
      (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz_inf).symm
    have hmem : p.1 ∈ connectedComponentIn Kᶜ pInf := hcomp_eq ▸ mem_connectedComponentIn p.2
    apply hp
    rw [ConnectedComponents.coe_eq_coe]
    rw [connectedComponent_eq_iff_mem]
    rw [connectedComponentIn_eq_image hpInf] at hmem
    rcases hmem with ⟨q, hq, hqp⟩
    have : p = q := Subtype.ext hqp.symm
    exact this ▸ hq

/-! ### Section 4: Claim A — Linear independence of bounded components -/

lemma continuous_complex_mk {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => (⟨f x, g x⟩ : ℂ)) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

lemma tietze_complex {K : Set ℂ} (hK : IsClosed K) (g : C(K, ℂ)) :
    ∃ G : C(ℂ, ℂ), ∀ z : K, G z.1 = g z := by
  let gre : C(K, ℝ) := ⟨fun z => (g z).re, Complex.continuous_re.comp g.continuous⟩
  let gim : C(K, ℝ) := ⟨fun z => (g z).im, Complex.continuous_im.comp g.continuous⟩
  obtain ⟨Gre, hGre⟩ := ContinuousMap.exists_restrict_eq hK gre
  obtain ⟨Gim, hGim⟩ := ContinuousMap.exists_restrict_eq hK gim
  refine ⟨⟨fun z => ⟨Gre z, Gim z⟩, continuous_complex_mk Gre.continuous Gim.continuous⟩,
    fun z => ?_⟩
  apply Complex.ext
  · exact congr_arg (fun f : C(K, ℝ) => f z) hGre
  · exact congr_arg (fun f : C(K, ℝ) => f z) hGim

lemma linear_indep_bounded {K : Set ℂ} (hK : IsCompact K) (S : Finset ℂ)
    (hS_notK : ∀ p ∈ S, p ∉ K)
    (hS_bdd : ∀ p ∈ S, Bornology.IsBounded (connectedComponentIn Kᶜ p))
    (hS_disj : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → connectedComponentIn Kᶜ p ≠ connectedComponentIn Kᶜ q)
    (n : ℂ → ℤ)
    (hprod : ∏ p ∈ S.attach, (linClass K p.1 (hS_notK p.1 p.2)) ^ (n p.1) = 1) :
    ∀ p ∈ S, n p = 0 := by
  classical
  -- Extract continuous log g on K for the product
  have hmem : (∏ p ∈ S.attach, (linNZ K p.1 (hS_notK p.1 p.2)) ^ (n p.1)) ∈ ExpSubgroup K := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' (ExpSubgroup K) (∏ p ∈ S.attach, (linNZ K p.1 (hS_notK p.1 p.2)) ^ (n p.1)) = 1
    rw [map_prod]
    convert hprod using 1
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [map_zpow]
    rfl
  obtain ⟨g, hg⟩ := hmem
  obtain ⟨G, hG⟩ := tietze_complex hK.isClosed g
  have hprod_eq : ∀ z ∈ K, ∏ p ∈ S, (z - p) ^ (n p) = Complex.exp (G z) := by
    intro z hz
    have h1 := hg ⟨z, hz⟩
    rw [NZ.coe_prod] at h1
    have h2 : ∏ p ∈ S.attach, ((linNZ K p.1 (hS_notK p.1 p.2) ^ (n p.1)).1 ⟨z, hz⟩) =
        ∏ p ∈ S, (z - p) ^ (n p) := by
      rw [← Finset.prod_attach S]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [NZ.coe_zpow]
      rfl
    rw [h2, ← hG ⟨z, hz⟩] at h1
    exact h1
  intro p₀ hp₀
  set U := connectedComponentIn Kᶜ p₀
  have hopenK : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have hUopen : IsOpen U := hopenK.connectedComponentIn
  have hp₀U : p₀ ∈ U := mem_connectedComponentIn (hS_notK p₀ hp₀)
  have hfrU : frontier U ⊆ K := by
    intro z hz
    rw [hUopen.frontier_eq] at hz
    by_contra hznotK
    have hzV : z ∈ connectedComponentIn Kᶜ z := mem_connectedComponentIn hznotK
    have hVopen : IsOpen (connectedComponentIn Kᶜ z) := hopenK.connectedComponentIn
    obtain ⟨w, hwV, hwU⟩ := mem_closure_iff.mp hz.1 _ hVopen hzV
    have hEq : connectedComponentIn Kᶜ z = U :=
      (connectedComponentIn_eq hwV).trans (connectedComponentIn_eq hwU).symm
    exact hz.2 (hEq ▸ hzV)
  have hother_not_clU : ∀ p ∈ S, p ≠ p₀ → p ∉ closure U := by
    intro p hp hne hcl
    have hVopen : IsOpen (connectedComponentIn Kᶜ p) := hopenK.connectedComponentIn
    have hpV : p ∈ connectedComponentIn Kᶜ p := mem_connectedComponentIn (hS_notK p hp)
    obtain ⟨w, hwV, hwU⟩ := mem_closure_iff.mp hcl _ hVopen hpV
    have hEq : connectedComponentIn Kᶜ p = U :=
      (connectedComponentIn_eq hwV).trans (connectedComponentIn_eq hwU).symm
    exact hS_disj p hp p₀ hp₀ hne hEq
  obtain ⟨R₀, hR₀⟩ := (hS_bdd p₀ hp₀).subset_ball p₀
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.isOpen_iff.mp hUopen p₀ hp₀U
  let ε : ℝ := ε₀ / 2
  have hε_pos : 0 < ε := half_pos hε₀_pos
  have hε_sub : Metric.closedBall p₀ ε ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hε₀_pos)).trans hε₀_sub
  let R : ℝ := max R₀ (ε + 1)
  have hεR : ε < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hUsubR : ∀ z ∈ U, ‖z - p₀‖ < R := fun z hz =>
    lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_eq_norm] using hR₀ hz) (le_max_left _ _)
  -- Define H on ℂ \ {p₀}
  let H : ℂ → ℂ := fun z => if z ∈ U then ∏ p ∈ S, (z - p) ^ (n p) else Complex.exp (G z)
  have hH_on_clU : ∀ z ∈ closure U \ {p₀}, H z = ∏ p ∈ S, (z - p) ^ (n p) := by
    intro z hz
    by_cases hzU : z ∈ U
    · simp [H, hzU]
    · simp only [H, if_neg hzU]
      have hzK : z ∈ K := hfrU (by rw [hUopen.frontier_eq]; exact ⟨hz.1, hzU⟩)
      exact (hprod_eq z hzK).symm
  have hH_ne : ∀ z : ℂ, z ≠ p₀ → H z ≠ 0 := by
    intro z hz
    by_cases hzU : z ∈ U
    · simp only [H, if_pos hzU]
      refine Finset.prod_ne_zero_iff.mpr fun p hp => zpow_ne_zero (n p) ?_
      intro heq
      have hzp : z = p := sub_eq_zero.mp heq
      subst hzp
      by_cases hpp : z = p₀
      · exact hz hpp
      · exact hother_not_clU z hp hpp (subset_closure hzU)
    · simp [H, hzU, Complex.exp_ne_zero]
  have hH_cont : ContinuousOn H ({p₀}ᶜ) := by
    have hcl1 : ContinuousOn H (closure U \ {p₀}) := by
      refine ContinuousOn.congr ?_ hH_on_clU
      refine continuousOn_finsetProd S fun p hp => ?_
      refine (continuousOn_id.sub continuousOn_const).zpow₀ (n p) fun z hz => Or.inl ?_
      intro heq
      have hzp : z = p := sub_eq_zero.mp heq
      subst hzp
      by_cases hpp : z = p₀
      · exact hz.2 hpp
      · exact hother_not_clU z hp hpp hz.1
    have hcl2 : ContinuousOn H Uᶜ :=
      (Complex.continuous_exp.comp G.continuous).continuousOn.congr (fun z hz => by simp only [H, if_neg hz]; rfl)
    -- Paste on {p₀}ᶜ using relative closedness
    rw [continuousOn_iff_continuous_domRestrict]
    let f₁ : Set ↥({p₀}ᶜ : Set ℂ) := Subtype.val ⁻¹' (closure U)
    let f₂ : Set ↥({p₀}ᶜ : Set ℂ) := Subtype.val ⁻¹' (Uᶜ)
    have hf₁_cl : IsClosed f₁ := isClosed_closure.preimage continuous_subtype_val
    have hf₂_cl : IsClosed f₂ := hUopen.isClosed_compl.preimage continuous_subtype_val
    have hf_union : f₁ ∪ f₂ = univ := by
      ext ⟨z, hz⟩
      simp only [mem_union, mem_preimage, f₁, f₂, mem_univ, iff_true]
      by_cases hzU : z ∈ U
      · exact Or.inl (subset_closure hzU)
      · exact Or.inr hzU
    rw [← continuousOn_univ, ← hf_union]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hf₁_cl hf₂_cl
    · exact hcl1.comp continuous_subtype_val.continuousOn (fun z hz => ⟨hz, z.2⟩)
    · exact hcl2.comp continuous_subtype_val.continuousOn (fun z hz => hz)
  -- Homotopy between circle of radius ε and circle of radius R
  let A : ℝ × ℝ → ℂ := fun p =>
    H (p₀ + (((1 - p.1) * ε + p.1 * R : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * p.2))
  have hrad_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (1 - s) * ε + s * R := fun s hs => by
    nlinarith [hs.1, hs.2, hε_pos, hεR]
  have hA_ne_p₀ : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      p₀ + (((1 - p.1) * ε + p.1 * R : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * p.2) ≠ p₀ := by
    intro p hp heq
    have hmul : (((1 - p.1) * ε + p.1 * R : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * p.2) = 0 :=
      add_left_cancel (heq.trans (add_zero p₀).symm)
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact (hrad_pos p.1 hp.1).ne' (Complex.ofReal_eq_zero.mp h1)
    · exact Complex.exp_ne_zero _ h2
  have hA_cont : ContinuousOn A (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    refine hH_cont.comp ?_ (fun p hp => hA_ne_p₀ p hp)
    fun_prop
  have hA_ne : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, A p ≠ 0 :=
    fun p hp => hH_ne _ (hA_ne_p₀ p hp)
  have hA_loop : ∀ s ∈ Icc (0 : ℝ) 1, A (s, 0) = A (s, 1) := by
    intro s _
    simp only [A, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_one, mul_one,
      Complex.exp_two_pi_mul_I]
  have hhom := pathInc_homotopy hA_cont hA_ne hA_loop
  -- At s = 1: outside U, so A(1, t) = exp(G(...)), pathInc = 0
  have hinc1 : pathInc (fun t => A (1, t))
      (hA_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨by norm_num, ht⟩))
      (fun t ht => hA_ne (1, t) ⟨by norm_num, ht⟩) = 0 := by
    have hagree : ∀ t ∈ Icc (0 : ℝ) 1,
        Complex.exp (G (p₀ + (R : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t))) = A (1, t) := by
      intro t _
      have hnotU : p₀ + (R : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) ∉ U := by
        intro hmem
        have hlt := hUsubR _ hmem
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (lt_trans hε_pos hεR)] at hlt
        have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * t)‖ = 1 := by
          have : (2 * Real.pi * Complex.I * (t : ℂ)) = (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hexp1, mul_one] at hlt
        exact lt_irrefl R hlt
      simp only [A, sub_self, zero_mul, one_mul, zero_add, H, if_neg hnotU]
    have hu_cont : ContinuousOn (fun t : ℝ => G (p₀ + (R : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)))
        (Icc 0 1) := by
      refine G.continuous.continuousOn.comp ?_ (mapsTo_univ _ _)
      fun_prop
    rw [pathInc_eq_of_lift _ _ hu_cont hagree]
    simp [Complex.exp_two_pi_mul_I]
  -- At s = 0: inside U, so A(0, t) = ∏ p ∈ S, (p₀ - p + ε * exp(2πit))^(n p)
  have hA0_eq : EqOn (fun t => A (0, t))
      (fun t => ∏ p ∈ S, (p₀ - p + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)) ^ (n p))
      (Icc 0 1) := by
    intro t _
    have hinU : p₀ + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) ∈ U := by
      apply hε_sub
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hε_pos]
      have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * t)‖ = 1 := by
        have : (2 * Real.pi * Complex.I * (t : ℂ)) = (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, mul_one]
    simp only [A, sub_zero, one_mul, zero_mul, add_zero, H, if_pos hinU]
    refine Finset.prod_congr rfl fun p _ => by ring_nf
  have hfac_cont : ∀ p ∈ S,
      ContinuousOn (fun t : ℝ => (p₀ - p + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)) ^ (n p))
        (Icc 0 1) := by
    intro p hp
    refine ContinuousOn.zpow₀ (by fun_prop) (n p) fun t _ => Or.inl ?_
    intro heq
    have : p₀ + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) = p := by linear_combination heq
    have hinU : p₀ + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) ∈ U := by
      apply hε_sub
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hε_pos]
      have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * t)‖ = 1 := by
        have : (2 * Real.pi * Complex.I * (t : ℂ)) = (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, mul_one]
    by_cases hpp : p = p₀
    · subst hpp
      have : (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) = 0 := by linear_combination heq
      rcases mul_eq_zero.mp this with h1 | h2
      · exact hε_pos.ne' (Complex.ofReal_eq_zero.mp h1)
      · exact Complex.exp_ne_zero _ h2
    · exact hother_not_clU p hp hpp (subset_closure (this ▸ hinU))
  have hfac_ne : ∀ p ∈ S, ∀ t ∈ Icc (0 : ℝ) 1,
      (p₀ - p + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)) ^ (n p) ≠ 0 := by
    intro p hp t _
    refine zpow_ne_zero (n p) ?_
    intro heq
    have : p₀ + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) = p := by linear_combination heq
    have hinU : p₀ + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) ∈ U := by
      apply hε_sub
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hε_pos]
      have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * t)‖ = 1 := by
        have : (2 * Real.pi * Complex.I * (t : ℂ)) = (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, mul_one]
    by_cases hpp : p = p₀
    · subst hpp
      have : (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) = 0 := by linear_combination heq
      rcases mul_eq_zero.mp this with h1 | h2
      · exact hε_pos.ne' (Complex.ofReal_eq_zero.mp h1)
      · exact Complex.exp_ne_zero _ h2
    · exact hother_not_clU p hp hpp (subset_closure (this ▸ hinU))
  have hinc0 : pathInc (fun t => A (0, t))
      (hA_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨by norm_num, ht⟩))
      (fun t ht => hA_ne (0, t) ⟨by norm_num, ht⟩) =
      (n p₀ : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [pathInc_congr _ _ (continuousOn_finsetProd S hfac_cont)
      (fun t ht => Finset.prod_ne_zero_iff.mpr (fun p hp => hfac_ne p hp t ht)) hA0_eq]
    rw [pathInc_prod S _ hfac_cont hfac_ne]
    rw [Finset.sum_eq_single ⟨p₀, hp₀⟩]
    · have hlin_ne : ∀ t ∈ Icc (0 : ℝ) 1, p₀ - p₀ + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) ≠ 0 := by
        intro t _
        rw [sub_self, zero_add]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hε_pos.ne') (Complex.exp_ne_zero _)
      rw [pathInc_zpow (by fun_prop) hlin_ne (n p₀)]
      congr 1
      have hlift : ∀ t ∈ Icc (0 : ℝ) 1,
          Complex.exp (Complex.log (ε : ℂ) + 2 * Real.pi * Complex.I * t) =
            p₀ - p₀ + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) := by
        intro t _
        rw [sub_self, zero_add, Complex.exp_add, Complex.exp_log (Complex.ofReal_ne_zero.mpr hε_pos.ne')]
      rw [pathInc_eq_of_lift _ _ (by fun_prop) hlift]
      simp
    · rintro ⟨p, hp⟩ _ hne_sub
      have hne_p : p ≠ p₀ := fun h => hne_sub (Subtype.ext h)
      have hdist_gt : ε < ‖p₀ - p‖ := by
        by_contra hle
        push Not at hle
        have hpU : p ∈ U := hε_sub (by rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hle)
        exact hother_not_clU p hp hne_p (subset_closure hpU)
      have hp0p_ne : p₀ - p ≠ 0 := norm_pos_iff.mp (lt_trans hε_pos hdist_gt)
      have hslit : ∀ t : ℝ, 1 + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) / (p₀ - p) ∈
          Complex.slitPlane := by
        intro t
        apply mem_slitPlane_of_norm_sub_one_lt_one
        rw [add_sub_cancel_left, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hε_pos]
        have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * t)‖ = 1 := by
          have : (2 * Real.pi * Complex.I * (t : ℂ)) = (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hexp1, mul_one]
        exact (div_lt_one (lt_trans hε_pos hdist_gt)).mpr hdist_gt
      have hlin_ne : ∀ t ∈ Icc (0 : ℝ) 1, p₀ - p + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) ≠ 0 := by
        intro t _
        have h1 := Complex.slitPlane_ne_zero (hslit t)
        intro heq
        apply h1
        have : 1 + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) / (p₀ - p) =
            (p₀ - p + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)) / (p₀ - p) := by
          field_simp [hp0p_ne]
        rw [this, heq, zero_div]
      rw [pathInc_zpow (by fun_prop) hlin_ne (n p)]
      have hlift_cont : ContinuousOn
          (fun t : ℝ => Complex.log (p₀ - p) +
            Complex.log (1 + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) / (p₀ - p))) (Icc 0 1) := by
        refine continuousOn_const.add (ContinuousOn.clog (by fun_prop) (fun t _ => hslit t))
      have hlift : ∀ t ∈ Icc (0 : ℝ) 1,
          Complex.exp (Complex.log (p₀ - p) +
            Complex.log (1 + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) / (p₀ - p))) =
          p₀ - p + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) := by
        intro t _
        rw [Complex.exp_add, Complex.exp_log hp0p_ne, Complex.exp_log (Complex.slitPlane_ne_zero (hslit t))]
        field_simp [hp0p_ne]
      rw [pathInc_eq_of_lift _ _ hlift_cont hlift]
      simp [Complex.exp_two_pi_mul_I]
    · intro hnot; exact False.elim (hnot (Finset.mem_attach S ⟨p₀, hp₀⟩))
  have hzero : (n p₀ : ℂ) * (2 * Real.pi * Complex.I) = 0 := by
    rw [← hinc0, hhom, hinc1]
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right h2pi)

/-! ### Section 5: Claim B — Grid extension and generation by (z - c) -/

def gridQ (h : ℝ) (i j : ℤ) : Set ℂ :=
  { z : ℂ | (i : ℝ) * h ≤ z.re ∧ z.re ≤ ((i + 1 : ℤ) : ℝ) * h ∧
            (j : ℝ) * h ≤ z.im ∧ z.im ≤ ((j + 1 : ℤ) : ℝ) * h }

def gridV (h : ℝ) (i j : ℤ) : ℂ := ⟨(i : ℝ) * h, (j : ℝ) * h⟩
noncomputable def gridC (h : ℝ) (i j : ℤ) : ℂ := ⟨((i : ℝ) + 1 / 2) * h, ((j : ℝ) + 1 / 2) * h⟩
def edgeH (h : ℝ) (i j : ℤ) (t : ℝ) : ℂ := ⟨((i : ℝ) + t) * h, (j : ℝ) * h⟩
def edgeV (h : ℝ) (i j : ℤ) (t : ℝ) : ℂ := ⟨(i : ℝ) * h, ((j : ℝ) + t) * h⟩

lemma continuous_edgeH (h : ℝ) (i j : ℤ) : Continuous (edgeH h i j) :=
  continuous_complex_mk ((continuous_const.add continuous_id).mul continuous_const) continuous_const

lemma continuous_edgeV (h : ℝ) (i j : ℤ) : Continuous (edgeV h i j) :=
  continuous_complex_mk continuous_const ((continuous_const.add continuous_id).mul continuous_const)

lemma isClosed_gridQ (h : ℝ) (i j : ℤ) : IsClosed (gridQ h i j) := by
  have h1 : IsClosed { z : ℂ | (i : ℝ) * h ≤ z.re } := isClosed_le continuous_const Complex.continuous_re
  have h2 : IsClosed { z : ℂ | z.re ≤ ((i + 1 : ℤ) : ℝ) * h } := isClosed_le Complex.continuous_re continuous_const
  have h3 : IsClosed { z : ℂ | (j : ℝ) * h ≤ z.im } := isClosed_le continuous_const Complex.continuous_im
  have h4 : IsClosed { z : ℂ | z.im ≤ ((j + 1 : ℤ) : ℝ) * h } := isClosed_le Complex.continuous_im continuous_const
  convert (h1.inter h2).inter (h3.inter h4) using 1
  ext z
  simp [gridQ, and_assoc]

lemma exists_lift_gridQ {h : ℝ} (hh : 0 < h) (i j : ℤ) {f : ℂ → ℂ}
    (hf : ContinuousOn f (gridQ h i j)) (hne : ∀ z ∈ gridQ h i j, f z ≠ 0) :
    ∃ u : ℂ → ℂ, ContinuousOn u (gridQ h i j) ∧ ∀ z ∈ gridQ h i j, Complex.exp (u z) = f z := by
  let φ : ℝ × ℝ → ℂ := fun p => ⟨((i : ℝ) + p.1) * h, ((j : ℝ) + p.2) * h⟩
  let ψ : ℂ → ℝ × ℝ := fun z => (z.re / h - i, z.im / h - j)
  have hφ_maps : MapsTo φ (Icc 0 1 ×ˢ Icc 0 1) (gridQ h i j) := by
    rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩
    simp only [gridQ, mem_ofPred_eq, φ, Int.cast_add, Int.cast_one]
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hψ_maps : MapsTo ψ (gridQ h i j) (Icc 0 1 ×ˢ Icc 0 1) := by
    intro z ⟨h1, h2, h3, h4⟩
    simp only [Int.cast_add, Int.cast_one] at h2 h4
    simp only [ψ, mem_prod, mem_Icc]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [sub_nonneg, le_div_iff₀ hh]; exact h1
    · rw [sub_le_iff_le_add, div_le_iff₀ hh]; linarith
    · rw [sub_nonneg, le_div_iff₀ hh]; exact h3
    · rw [sub_le_iff_le_add, div_le_iff₀ hh]; linarith
  have hφψ : ∀ z : ℂ, φ (ψ z) = z := by
    intro z
    apply Complex.ext <;> simp [φ, ψ, hh.ne']
  have hF_cont : ContinuousOn (f ∘ φ) (Icc 0 1 ×ˢ Icc 0 1) :=
    hf.comp (continuous_complex_mk
      ((continuous_const.add continuous_fst).mul continuous_const)
      ((continuous_const.add continuous_snd).mul continuous_const)).continuousOn hφ_maps
  obtain ⟨v, hv, hexpv⟩ := exists_lift_rect hF_cont (fun p hp => hne _ (hφ_maps hp))
  have hψ_cont : Continuous ψ :=
    ((Complex.continuous_re.div_const h).sub continuous_const).prodMk
      ((Complex.continuous_im.div_const h).sub continuous_const)
  refine ⟨v ∘ ψ, hv.comp hψ_cont.continuousOn hψ_maps, fun z hz => ?_⟩
  simpa [Function.comp_apply, hφψ z] using hexpv (ψ z) (hψ_maps hz)

lemma sqInc_zero_of_continuousOn_gridQ {h : ℝ} (hh : 0 < h) (i j : ℤ) {f : ℂ → ℂ}
    (hf : ContinuousOn f (gridQ h i j)) (hne : ∀ z ∈ gridQ h i j, f z ≠ 0) :
    pathInc (fun t => f (edgeH h i j t))
      (hf.comp (continuous_edgeH h i j).continuousOn
        (fun t ht => by simp only [gridQ, edgeH, mem_ofPred_eq, Int.cast_add, Int.cast_one]; exact ⟨by nlinarith [ht.1], by nlinarith [ht.2], by nlinarith, by nlinarith⟩))
      (fun t ht => hne _ (by simp only [gridQ, edgeH, mem_ofPred_eq, Int.cast_add, Int.cast_one]; exact ⟨by nlinarith [ht.1], by nlinarith [ht.2], by nlinarith, by nlinarith⟩)) +
    pathInc (fun t => f (edgeV h (i + 1) j t))
      (hf.comp (continuous_edgeV h (i + 1) j).continuousOn
        (fun t ht => by simp only [gridQ, edgeV, mem_ofPred_eq, Int.cast_add, Int.cast_one]; exact ⟨by nlinarith, by nlinarith, by nlinarith [ht.1], by nlinarith [ht.2]⟩))
      (fun t ht => hne _ (by simp only [gridQ, edgeV, mem_ofPred_eq, Int.cast_add, Int.cast_one]; exact ⟨by nlinarith, by nlinarith, by nlinarith [ht.1], by nlinarith [ht.2]⟩)) -
    pathInc (fun t => f (edgeH h i (j + 1) t))
      (hf.comp (continuous_edgeH h i (j + 1)).continuousOn
        (fun t ht => by simp only [gridQ, edgeH, mem_ofPred_eq, Int.cast_add, Int.cast_one]; exact ⟨by nlinarith [ht.1], by nlinarith [ht.2], by nlinarith, by nlinarith⟩))
      (fun t ht => hne _ (by simp only [gridQ, edgeH, mem_ofPred_eq, Int.cast_add, Int.cast_one]; exact ⟨by nlinarith [ht.1], by nlinarith [ht.2], by nlinarith, by nlinarith⟩)) -
    pathInc (fun t => f (edgeV h i j t))
      (hf.comp (continuous_edgeV h i j).continuousOn
        (fun t ht => by simp only [gridQ, edgeV, mem_ofPred_eq, Int.cast_add, Int.cast_one]; exact ⟨by nlinarith, by nlinarith, by nlinarith [ht.1], by nlinarith [ht.2]⟩))
      (fun t ht => hne _ (by simp only [gridQ, edgeV, mem_ofPred_eq, Int.cast_add, Int.cast_one]; exact ⟨by nlinarith, by nlinarith, by nlinarith [ht.1], by nlinarith [ht.2]⟩)) = 0 := by
  obtain ⟨u, hu, hexp⟩ := exists_lift_gridQ hh i j hf hne
  have h1 : edgeH h i j 0 = gridV h i j := by apply Complex.ext <;> simp [edgeH, gridV]
  have h2 : edgeH h i j 1 = gridV h (i + 1) j := by apply Complex.ext <;> simp [edgeH, gridV]
  have h3 : edgeV h (i + 1) j 0 = gridV h (i + 1) j := by apply Complex.ext <;> simp [edgeV, gridV]
  have h4 : edgeV h (i + 1) j 1 = gridV h (i + 1) (j + 1) := by apply Complex.ext <;> simp [edgeV, gridV]
  have h5 : edgeH h i (j + 1) 0 = gridV h i (j + 1) := by apply Complex.ext <;> simp [edgeH, gridV]
  have h6 : edgeH h i (j + 1) 1 = gridV h (i + 1) (j + 1) := by apply Complex.ext <;> simp [edgeH, gridV]
  have h7 : edgeV h i j 0 = gridV h i j := by apply Complex.ext <;> simp [edgeV, gridV]
  have h8 : edgeV h i j 1 = gridV h i (j + 1) := by apply Complex.ext <;> simp [edgeV, gridV]
  rw [pathInc_eq_of_lift _ _ (hu.comp (continuous_edgeH h i j).continuousOn
        (fun t ht => by simp only [gridQ, edgeH, mem_ofPred_eq, Int.cast_add, Int.cast_one]; exact ⟨by nlinarith [ht.1], by nlinarith [ht.2], by nlinarith, by nlinarith⟩))
        (fun t ht => hexp _ (by simp only [gridQ, edgeH, mem_ofPred_eq, Int.cast_add, Int.cast_one]; exact ⟨by nlinarith [ht.1], by nlinarith [ht.2], by nlinarith, by nlinarith⟩)),
      pathInc_eq_of_lift _ _ (hu.comp (continuous_edgeV h (i + 1) j).continuousOn
        (fun t ht => by simp only [gridQ, edgeV, mem_ofPred_eq, Int.cast_add, Int.cast_one]; exact ⟨by nlinarith, by nlinarith, by nlinarith [ht.1], by nlinarith [ht.2]⟩))
        (fun t ht => hexp _ (by simp only [gridQ, edgeV, mem_ofPred_eq, Int.cast_add, Int.cast_one]; exact ⟨by nlinarith, by nlinarith, by nlinarith [ht.1], by nlinarith [ht.2]⟩)),
      pathInc_eq_of_lift _ _ (hu.comp (continuous_edgeH h i (j + 1)).continuousOn
        (fun t ht => by simp only [gridQ, edgeH, mem_ofPred_eq, Int.cast_add, Int.cast_one]; exact ⟨by nlinarith [ht.1], by nlinarith [ht.2], by nlinarith, by nlinarith⟩))
        (fun t ht => hexp _ (by simp only [gridQ, edgeH, mem_ofPred_eq, Int.cast_add, Int.cast_one]; exact ⟨by nlinarith [ht.1], by nlinarith [ht.2], by nlinarith, by nlinarith⟩)),
      pathInc_eq_of_lift _ _ (hu.comp (continuous_edgeV h i j).continuousOn
        (fun t ht => by simp only [gridQ, edgeV, mem_ofPred_eq, Int.cast_add, Int.cast_one]; exact ⟨by nlinarith, by nlinarith, by nlinarith [ht.1], by nlinarith [ht.2]⟩))
        (fun t ht => hexp _ (by simp only [gridQ, edgeV, mem_ofPred_eq, Int.cast_add, Int.cast_one]; exact ⟨by nlinarith, by nlinarith, by nlinarith [ht.1], by nlinarith [ht.2]⟩))]
  simp only [Function.comp_apply, h1, h2, h3, h4, h5, h6, h7, h8]
  ring

lemma log_one_add_I_sub_log_one_sub_I :
    Complex.log (1 + Complex.I) - Complex.log (1 - Complex.I) = Real.pi / 2 * Complex.I := by
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : Complex.exp ((Real.log (Real.sqrt 2) : ℂ) + (Real.pi / 4 : ℝ) * Complex.I) = 1 + Complex.I := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hsqrt, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    apply Complex.ext
    · simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, one_re, zero_mul, sub_zero,
        mul_zero, add_zero]
      linarith [show Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 by nlinarith]
    · simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, one_im, zero_mul, add_zero,
        mul_one, mul_zero]
      linarith [show Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 by nlinarith]
  have h2 : Complex.exp ((Real.log (Real.sqrt 2) : ℂ) + (-(Real.pi / 4) : ℝ) * Complex.I) = 1 - Complex.I := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hsqrt, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    apply Complex.ext
    · simp only [sub_re, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, one_re, zero_mul,
        sub_zero, mul_zero, add_zero]
      linarith [show Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 by nlinarith]
    · simp only [sub_im, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, one_im, zero_mul,
        add_zero, mul_one, mul_zero]
      linarith [show Real.sqrt 2 * (-(Real.sqrt 2 / 2)) = -1 by nlinarith]
  have hlog1 : Complex.log (1 + Complex.I) = (Real.log (Real.sqrt 2) : ℂ) + (Real.pi / 4 : ℝ) * Complex.I := by
    rw [← h1, Complex.log_exp]
    · simp; linarith [Real.pi_pos]
    · simp; linarith [Real.pi_pos]
  have hlog2 : Complex.log (1 - Complex.I) = (Real.log (Real.sqrt 2) : ℂ) + (-(Real.pi / 4) : ℝ) * Complex.I := by
    rw [← h2, Complex.log_exp]
    · simp; linarith [Real.pi_pos]
    · simp; linarith [Real.pi_pos]
  rw [hlog1, hlog2]
  push_cast
  ring

lemma sqInc_center {h : ℝ} (hh : 0 < h) (i j : ℤ)
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, edgeH h i j t - gridC h i j ≠ 0)
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, edgeV h (i + 1) j t - gridC h i j ≠ 0)
    (h3 : ∀ t ∈ Icc (0 : ℝ) 1, edgeH h i (j + 1) t - gridC h i j ≠ 0)
    (h4 : ∀ t ∈ Icc (0 : ℝ) 1, edgeV h i j t - gridC h i j ≠ 0) :
    pathInc (fun t => edgeH h i j t - gridC h i j) ((continuous_edgeH h i j).sub continuous_const).continuousOn h1 +
    pathInc (fun t => edgeV h (i + 1) j t - gridC h i j) ((continuous_edgeV h (i + 1) j).sub continuous_const).continuousOn h2 -
    pathInc (fun t => edgeH h i (j + 1) t - gridC h i j) ((continuous_edgeH h i (j + 1)).sub continuous_const).continuousOn h3 -
    pathInc (fun t => edgeV h i j t - gridC h i j) ((continuous_edgeV h i j).sub continuous_const).continuousOn h4 =
    2 * Real.pi * Complex.I := by
  have hh2 : (0 : ℝ) < h / 2 := half_pos hh
  have hh2c : ((h / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh2.ne'
  -- Helper: compute pathInc of t ↦ c * (1 + (a + b * t) * I) for constant c ≠ 0
  have hline : ∀ (c : ℂ) (hc : c ≠ 0) (a b : ℝ)
      (hne : ∀ t ∈ Icc (0 : ℝ) 1, c * (1 + ((a + b * t : ℝ) : ℂ) * Complex.I) ≠ 0),
      pathInc (fun t => c * (1 + ((a + b * t : ℝ) : ℂ) * Complex.I)) (by fun_prop) hne =
        Complex.log (1 + ((a + b : ℝ) : ℂ) * Complex.I) - Complex.log (1 + (a : ℂ) * Complex.I) := by
    intro c hc a b hne
    have hslit : ∀ t : ℝ, 1 + ((a + b * t : ℝ) : ℂ) * Complex.I ∈ Complex.slitPlane := by
      intro t
      rw [Complex.mem_slitPlane_iff]
      left
      simp
    have hcont : ContinuousOn (fun t : ℝ => Complex.log c + Complex.log (1 + ((a + b * t : ℝ) : ℂ) * Complex.I))
        (Icc 0 1) :=
      continuousOn_const.add (ContinuousOn.clog (by fun_prop) (fun t _ => hslit t))
    rw [pathInc_eq_of_lift _ _ hcont (fun t _ => by
      rw [Complex.exp_add, Complex.exp_log hc, Complex.exp_log (Complex.slitPlane_ne_zero (hslit t))])]
    simp
  -- Bottom edge: edgeH h i j t - gridC h i j = (-I * (h/2)) * (1 + (-1 + 2t)*I)
  have hbot_eq : EqOn (fun t => edgeH h i j t - gridC h i j)
      (fun t => (-Complex.I * ((h / 2 : ℝ) : ℂ)) * (1 + ((-1 + 2 * t : ℝ) : ℂ) * Complex.I)) (Icc 0 1) := by
    intro t _
    apply Complex.ext
    · simp [edgeH, gridC]; ring
    · simp [edgeH, gridC]; ring
  -- Right edge: edgeV h (i+1) j t - gridC h i j = (h/2) * (1 + (-1 + 2t)*I)
  have hright_eq : EqOn (fun t => edgeV h (i + 1) j t - gridC h i j)
      (fun t => ((h / 2 : ℝ) : ℂ) * (1 + ((-1 + 2 * t : ℝ) : ℂ) * Complex.I)) (Icc 0 1) := by
    intro t _
    apply Complex.ext
    · simp [edgeV, gridC]; ring
    · simp [edgeV, gridC]; ring
  -- Top edge: edgeH h i (j+1) t - gridC h i j = (I * (h/2)) * (1 + (1 + (-2)*t)*I)
  have htop_eq : EqOn (fun t => edgeH h i (j + 1) t - gridC h i j)
      (fun t => (Complex.I * ((h / 2 : ℝ) : ℂ)) * (1 + ((1 + (-2) * t : ℝ) : ℂ) * Complex.I)) (Icc 0 1) := by
    intro t _
    apply Complex.ext
    · simp [edgeH, gridC]; ring
    · simp [edgeH, gridC]; ring
  -- Left edge: edgeV h i j t - gridC h i j = (-(h/2)) * (1 + (1 + (-2)*t)*I)
  have hleft_eq : EqOn (fun t => edgeV h i j t - gridC h i j)
      (fun t => (-((h / 2 : ℝ) : ℂ)) * (1 + ((1 + (-2) * t : ℝ) : ℂ) * Complex.I)) (Icc 0 1) := by
    intro t _
    apply Complex.ext
    · simp [edgeV, gridC]; ring
    · simp [edgeV, gridC]; ring
  have hne_pos : ∀ c : ℂ, c ≠ 0 → ∀ a b : ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
      c * (1 + ((a + b * t : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    intro c hc a b t _
    refine mul_ne_zero hc ?_
    intro heq
    have := congr_arg Complex.re heq
    simp at this
  rw [pathInc_congr _ _ (by fun_prop) (hne_pos _ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hh2c) (-1) 2) hbot_eq,
      pathInc_congr _ _ (by fun_prop) (hne_pos _ hh2c (-1) 2) hright_eq,
      pathInc_congr _ _ (by fun_prop) (hne_pos _ (mul_ne_zero Complex.I_ne_zero hh2c) 1 (-2)) htop_eq,
      pathInc_congr _ _ (by fun_prop) (hne_pos _ (neg_ne_zero.mpr hh2c) 1 (-2)) hleft_eq]
  rw [hline _ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hh2c) (-1) 2 _,
      hline _ hh2c (-1) 2 _,
      hline _ (mul_ne_zero Complex.I_ne_zero hh2c) 1 (-2) _,
      hline _ (neg_ne_zero.mpr hh2c) 1 (-2) _]
  norm_num
  have hsub := log_one_add_I_sub_log_one_sub_I
  have h_eq : (1 + -Complex.I : ℂ) = 1 - Complex.I := by ring
  rw [h_eq]
  linear_combination 4 * hsub

lemma gridC_not_mem_edgeH {h : ℝ} (hh : 0 < h) (a b i j : ℤ) (t : ℝ) :
    edgeH h i j t ≠ gridC h a b := by
  intro heq
  have him := congr_arg Complex.im heq
  simp only [edgeH, gridC] at him
  have h1 : (j : ℝ) = (b : ℝ) + 1 / 2 := mul_right_cancel₀ hh.ne' him
  have h2 : (2 * j : ℤ) = 2 * b + 1 := by
    have : ((2 * j : ℤ) : ℝ) = ((2 * b + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact Int.cast_injective this
  omega

lemma gridC_not_mem_edgeV {h : ℝ} (hh : 0 < h) (a b i j : ℤ) (t : ℝ) :
    edgeV h i j t ≠ gridC h a b := by
  intro heq
  have hre := congr_arg Complex.re heq
  simp only [edgeV, gridC] at hre
  have h1 : (i : ℝ) = (a : ℝ) + 1 / 2 := mul_right_cancel₀ hh.ne' hre
  have h2 : (2 * i : ℤ) = 2 * a + 1 := by
    have : ((2 * i : ℤ) : ℝ) = ((2 * a + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact Int.cast_injective this
  omega

lemma gridC_not_mem_gridQ_of_ne {h : ℝ} (hh : 0 < h) {a b i j : ℤ} (hne : (a, b) ≠ (i, j)) :
    gridC h a b ∉ gridQ h i j := by
  intro ⟨h1, h2, h3, h4⟩
  simp only [gridC, Int.cast_add, Int.cast_one] at h1 h2 h3 h4
  have ha1 : (i : ℝ) ≤ (a : ℝ) + 1 / 2 := le_of_mul_le_mul_right h1 hh
  have ha2 : (a : ℝ) + 1 / 2 ≤ (i : ℝ) + 1 := le_of_mul_le_mul_right h2 hh
  have hb1 : (j : ℝ) ≤ (b : ℝ) + 1 / 2 := le_of_mul_le_mul_right h3 hh
  have hb2 : (b : ℝ) + 1 / 2 ≤ (j : ℝ) + 1 := le_of_mul_le_mul_right h4 hh
  have hai : a = i := by
    have hlt1 : (i : ℤ) - 1 < a := by
      have : ((i - 1 : ℤ) : ℝ) < (a : ℝ) := by push_cast; linarith
      exact Int.cast_lt.mp this
    have hlt2 : a < (i : ℤ) + 1 := by
      have : (a : ℝ) < ((i + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact Int.cast_lt.mp this
    omega
  have hbj : b = j := by
    have hlt1 : (j : ℤ) - 1 < b := by
      have : ((j - 1 : ℤ) : ℝ) < (b : ℝ) := by push_cast; linarith
      exact Int.cast_lt.mp this
    have hlt2 : b < (j : ℤ) + 1 := by
      have : (b : ℝ) < ((j + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact Int.cast_lt.mp this
    omega
  exact hne (Prod.ext hai hbj)

lemma continuousOn_finset_biUnion_of_isClosed {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (A : ι → Set X) (hA : ∀ i ∈ s, IsClosed (A i))
    {f : X → ℂ} (hf : ∀ i ∈ s, ContinuousOn f (A i)) :
    ContinuousOn f (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hunion : (⋃ i ∈ insert a s, A i) = A a ∪ ⋃ i ∈ s, A i := by
      ext x; simp
    rw [hunion]
    have hcl_s : IsClosed (⋃ i ∈ s, A i) :=
      s.finite_toSet.isClosed_biUnion fun i hi => hA i (Finset.mem_insert_of_mem hi)
    exact continuousOn_complex_ext (hA a (Finset.mem_insert_self a s)) hcl_s
      (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hA i (Finset.mem_insert_of_mem hi))
          (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma sum_Ico_int_succ {a b : ℤ} (hab : a ≤ b) (f : ℤ → ℂ) :
    ∑ x ∈ Finset.Ico a (b + 1), f x = (∑ x ∈ Finset.Ico a b, f x) + f b := by
  have h1 : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert (by simp), add_comm]

lemma generation_by_linClass {K : Set ℂ} (hK : IsCompact K) (x : CohomG K) :
    ∃ (S : Finset ℂ) (hS : ∀ p ∈ S, p ∉ K) (d : ℂ → ℤ),
      x = ∏ p ∈ S.attach, (linClass K p.1 (hS p.1 p.2)) ^ (d p.1) := by
  classical
  induction x using QuotientGroup.induction_on with
  | H f =>
  by_cases hKe : K = ∅
  · subst hKe
    refine ⟨∅, fun _ h => False.elim (Finset.notMem_empty _ h), fun _ => 0, ?_⟩
    simp only [Finset.attach_empty, Finset.prod_empty]
    rw [QuotientGroup.eq_one_iff]
    exact ⟨0, fun z => False.elim z.2⟩
  have hKne : K.Nonempty := nonempty_iff_ne_empty.mpr hKe
  obtain ⟨F₀, hF₀⟩ := tietze_complex hK.isClosed f.1
  -- Find δ > 0 such that F₀ ≠ 0 on δ-thickening of K
  have hWopen : IsOpen { z : ℂ | F₀ z ≠ 0 } :=
    isOpen_ne.preimage F₀.continuous
  have hKsubW : K ⊆ { z : ℂ | F₀ z ≠ 0 } := fun z hz => by
    rw [mem_ofPred_eq, hF₀ ⟨z, hz⟩]
    exact f.2 ⟨z, hz⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hK.exists_thickening_subset_open hWopen hKsubW
  let h : ℝ := δ / 4
  have hh : 0 < h := by positivity
  -- Bound K inside (-M*h, M*h)²
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_ball (0 : ℂ)
  obtain ⟨M, hM⟩ := exists_nat_gt ((max R₀ 1) / h)
  have hMpos : 0 < M := by
    by_contra h0
    have : M = 0 := Nat.eq_zero_of_not_pos h0
    subst this
    have : (0 : ℝ) < max R₀ 1 / h := div_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hh
    linarith
  have hKbound : ∀ z ∈ K, |z.re| < (M : ℝ) * h ∧ |z.im| < (M : ℝ) * h := by
    intro z hz
    have hnorm : ‖z‖ < max R₀ 1 :=
      lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hR₀ hz) (le_max_left _ _)
    have hMh : max R₀ 1 < (M : ℝ) * h := (div_lt_iff₀ hh).mp hM
    exact ⟨lt_of_le_of_lt (Complex.abs_re_le_norm z) (lt_trans hnorm hMh),
           lt_of_le_of_lt (Complex.abs_im_le_norm z) (lt_trans hnorm hMh)⟩
  let grid : Finset (ℤ × ℤ) := Finset.Ico (-(M : ℤ)) M ×ˢ Finset.Ico (-(M : ℤ)) M
  let good : ℤ × ℤ → Prop := fun p => (gridQ h p.1 p.2 ∩ K).Nonempty
  let goodGrid : Finset (ℤ × ℤ) := grid.filter good
  let badGrid : Finset (ℤ × ℤ) := grid.filter (fun p => ¬ good p)
  let Nset : Set ℂ := ⋃ p ∈ goodGrid, gridQ h p.1 p.2
  -- K ⊆ Nset
  have hKsubN : K ⊆ Nset := by
    intro z hz
    have ⟨hre, him⟩ := hKbound z hz
    set i : ℤ := ⌊z.re / h⌋
    set j : ℤ := ⌊z.im / h⌋
    have hi_le : (i : ℝ) ≤ z.re / h := Int.floor_le (z.re / h)
    have hi_lt : z.re / h < (i : ℝ) + 1 := Int.lt_floor_add_one (z.re / h)
    have hj_le : (j : ℝ) ≤ z.im / h := Int.floor_le (z.im / h)
    have hj_lt : z.im / h < (j : ℝ) + 1 := Int.lt_floor_add_one (z.im / h)
    have hzQ : z ∈ gridQ h i j := by
      simp only [gridQ, mem_ofPred_eq, Int.cast_add, Int.cast_one]
      exact ⟨(le_div_iff₀ hh).mp hi_le, le_of_lt ((div_lt_iff₀ hh).mp hi_lt),
             (le_div_iff₀ hh).mp hj_le, le_of_lt ((div_lt_iff₀ hh).mp hj_lt)⟩
    have hi_mem : i ∈ Finset.Ico (-(M : ℤ)) M := by
      rw [Finset.mem_Ico]
      constructor
      · have h1 : (-(M : ℤ) : ℝ) < z.re / h := by
          rw [lt_div_iff₀ hh]; push_cast; linarith [(abs_lt.mp hre).1]
        have h2 : (-(M : ℤ) : ℝ) < (i : ℝ) + 1 := lt_trans h1 hi_lt
        have h3 : -(M : ℤ) < i + 1 := by exact_mod_cast h2
        omega
      · have h1 : z.re / h < (M : ℝ) := (div_lt_iff₀ hh).mpr (abs_lt.mp hre).2
        have h2 : (i : ℝ) < (M : ℝ) := lt_of_le_of_lt hi_le h1
        exact_mod_cast h2
    have hj_mem : j ∈ Finset.Ico (-(M : ℤ)) M := by
      rw [Finset.mem_Ico]
      constructor
      · have h1 : (-(M : ℤ) : ℝ) < z.im / h := by
          rw [lt_div_iff₀ hh]; push_cast; linarith [(abs_lt.mp him).1]
        have h2 : (-(M : ℤ) : ℝ) < (j : ℝ) + 1 := lt_trans h1 hj_lt
        have h3 : -(M : ℤ) < j + 1 := by exact_mod_cast h2
        omega
      · have h1 : z.im / h < (M : ℝ) := (div_lt_iff₀ hh).mpr (abs_lt.mp him).2
        have h2 : (j : ℝ) < (M : ℝ) := lt_of_le_of_lt hj_le h1
        exact_mod_cast h2
    have hp_good : (i, j) ∈ goodGrid :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi_mem, hj_mem⟩, ⟨z, hzQ, hz⟩⟩
    exact mem_biUnion hp_good hzQ
  -- F₀ ≠ 0 on Nset
  have hF₀_ne_N : ∀ z ∈ Nset, F₀ z ≠ 0 := by
    intro z hz
    obtain ⟨p, hp, hzQ⟩ := mem_iUnion₂.mp hz
    obtain ⟨w, hwQ, hwK⟩ := (Finset.mem_filter.mp hp).2
    have hre_diff : |z.re - w.re| ≤ h := by
      rw [abs_le]
      simp only [gridQ, mem_ofPred_eq, Int.cast_add, Int.cast_one] at hzQ hwQ
      constructor <;> linarith
    have him_diff : |z.im - w.im| ≤ h := by
      rw [abs_le]
      simp only [gridQ, mem_ofPred_eq, Int.cast_add, Int.cast_one] at hzQ hwQ
      constructor <;> linarith
    have hdist : dist z w < δ := by
      rw [dist_eq_norm]
      have hle : ‖z - w‖ ≤ |z.re - w.re| + |z.im - w.im| := by
        simpa using Complex.norm_le_abs_re_add_abs_im (z - w)
      have : h + h < δ := by simp only [h]; linarith
      linarith
    exact hδ_sub (Metric.mem_thickening_iff.mpr ⟨w, hwK, hdist⟩)
  -- Define F on vertices and edges
  let Fv : ℤ → ℤ → ℂ := fun i j => if gridV h i j ∈ Nset then F₀ (gridV h i j) else 1
  have hFv_ne : ∀ i j, Fv i j ≠ 0 := by
    intro i j
    by_cases hv : gridV h i j ∈ Nset
    · simp only [Fv, if_pos hv]; exact hF₀_ne_N _ hv
    · simp [Fv, hv]
  let FH : ℤ → ℤ → ℝ → ℂ := fun i j t =>
    if ∀ s ∈ Icc (0 : ℝ) 1, edgeH h i j s ∈ Nset then F₀ (edgeH h i j t)
    else Complex.exp ((1 - (t : ℂ)) * Complex.log (Fv i j) + (t : ℂ) * Complex.log (Fv (i + 1) j))
  let FV : ℤ → ℤ → ℝ → ℂ := fun i j t =>
    if ∀ s ∈ Icc (0 : ℝ) 1, edgeV h i j s ∈ Nset then F₀ (edgeV h i j t)
    else Complex.exp ((1 - (t : ℂ)) * Complex.log (Fv i j) + (t : ℂ) * Complex.log (Fv i (j + 1)))
  have hFH_cont : ∀ i j, ContinuousOn (FH i j) (Icc 0 1) := by
    intro i j
    by_cases hcond : ∀ s ∈ Icc (0 : ℝ) 1, edgeH h i j s ∈ Nset
    · simp only [FH, if_pos hcond]
      exact (F₀.continuous.comp (continuous_edgeH h i j)).continuousOn
    · simp only [FH, if_neg hcond]
      fun_prop
  have hFV_cont : ∀ i j, ContinuousOn (FV i j) (Icc 0 1) := by
    intro i j
    by_cases hcond : ∀ s ∈ Icc (0 : ℝ) 1, edgeV h i j s ∈ Nset
    · simp only [FV, if_pos hcond]
      exact (F₀.continuous.comp (continuous_edgeV h i j)).continuousOn
    · simp only [FV, if_neg hcond]
      fun_prop
  have hFH_ne : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, FH i j t ≠ 0 := by
    intro i j t ht
    by_cases hcond : ∀ s ∈ Icc (0 : ℝ) 1, edgeH h i j s ∈ Nset
    · simp only [FH, if_pos hcond]; exact hF₀_ne_N _ (hcond t ht)
    · simp only [FH, if_neg hcond]; exact Complex.exp_ne_zero _
  have hFV_ne : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, FV i j t ≠ 0 := by
    intro i j t ht
    by_cases hcond : ∀ s ∈ Icc (0 : ℝ) 1, edgeV h i j s ∈ Nset
    · simp only [FV, if_pos hcond]; exact hF₀_ne_N _ (hcond t ht)
    · simp only [FV, if_neg hcond]; exact Complex.exp_ne_zero _
  have hFH_0 : ∀ i j, FH i j 0 = Fv i j := by
    intro i j
    have he0 : edgeH h i j 0 = gridV h i j := by apply Complex.ext <;> simp [edgeH, gridV]
    by_cases hcond : ∀ s ∈ Icc (0 : ℝ) 1, edgeH h i j s ∈ Nset
    · have hv : gridV h i j ∈ Nset := he0 ▸ hcond 0 (by norm_num)
      simp only [FH, if_pos hcond, Fv, if_pos hv, he0]
    · simp only [FH, if_neg hcond, Complex.ofReal_zero, sub_zero, one_mul, zero_mul, add_zero,
        Complex.exp_log (hFv_ne i j)]
  have hFH_1 : ∀ i j, FH i j 1 = Fv (i + 1) j := by
    intro i j
    have he1 : edgeH h i j 1 = gridV h (i + 1) j := by apply Complex.ext <;> simp [edgeH, gridV]
    by_cases hcond : ∀ s ∈ Icc (0 : ℝ) 1, edgeH h i j s ∈ Nset
    · have hv : gridV h (i + 1) j ∈ Nset := he1 ▸ hcond 1 (by norm_num)
      simp only [FH, if_pos hcond, Fv, if_pos hv, he1]
    · simp only [FH, if_neg hcond, Complex.ofReal_one, sub_self, zero_mul, one_mul, zero_add,
        Complex.exp_log (hFv_ne (i + 1) j)]
  have hFV_0 : ∀ i j, FV i j 0 = Fv i j := by
    intro i j
    have he0 : edgeV h i j 0 = gridV h i j := by apply Complex.ext <;> simp [edgeV, gridV]
    by_cases hcond : ∀ s ∈ Icc (0 : ℝ) 1, edgeV h i j s ∈ Nset
    · have hv : gridV h i j ∈ Nset := he0 ▸ hcond 0 (by norm_num)
      simp only [FV, if_pos hcond, Fv, if_pos hv, he0]
    · simp only [FV, if_neg hcond, Complex.ofReal_zero, sub_zero, one_mul, zero_mul, add_zero,
        Complex.exp_log (hFv_ne i j)]
  have hFV_1 : ∀ i j, FV i j 1 = Fv i (j + 1) := by
    intro i j
    have he1 : edgeV h i j 1 = gridV h i (j + 1) := by apply Complex.ext <;> simp [edgeV, gridV]
    by_cases hcond : ∀ s ∈ Icc (0 : ℝ) 1, edgeV h i j s ∈ Nset
    · have hv : gridV h i (j + 1) ∈ Nset := he1 ▸ hcond 1 (by norm_num)
      simp only [FV, if_pos hcond, Fv, if_pos hv, he1]
    · simp only [FV, if_neg hcond, Complex.ofReal_one, sub_self, zero_mul, one_mul, zero_add,
        Complex.exp_log (hFv_ne i (j + 1))]
  -- Define winding number d(i, j) for each square
  let sqF : ℤ × ℤ → ℂ := fun p =>
    pathInc (FH p.1 p.2) (hFH_cont p.1 p.2) (hFH_ne p.1 p.2) +
    pathInc (FV (p.1 + 1) p.2) (hFV_cont (p.1 + 1) p.2) (hFV_ne (p.1 + 1) p.2) -
    pathInc (FH p.1 (p.2 + 1)) (hFH_cont p.1 (p.2 + 1)) (hFH_ne p.1 (p.2 + 1)) -
    pathInc (FV p.1 p.2) (hFV_cont p.1 p.2) (hFV_ne p.1 p.2)
  have hsqF_int : ∀ p : ℤ × ℤ, ∃ d : ℤ, sqF p = (d : ℂ) * (2 * Real.pi * Complex.I) := by
    intro p
    have hexp1 : Complex.exp (sqF p) = Complex.exp 0 := by
      simp only [sqF, Complex.exp_sub, Complex.exp_add, exp_pathInc, Complex.exp_zero,
        hFH_0, hFH_1, hFV_0, hFV_1]
      have h1 := hFv_ne p.1 p.2
      have h2 := hFv_ne (p.1 + 1) p.2
      have h3 := hFv_ne (p.1 + 1) (p.2 + 1)
      have h4 := hFv_ne p.1 (p.2 + 1)
      field_simp [h1, h2, h3, h4]
    obtain ⟨d, hd⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp1
    exact ⟨d, by simpa using hd⟩
  let d : ℤ × ℤ → ℤ := fun p => (hsqF_int p).choose
  have hd_spec : ∀ p : ℤ × ℤ, sqF p = (d p : ℂ) * (2 * Real.pi * Complex.I) :=
    fun p => (hsqF_int p).choose_spec
  -- For good squares in goodGrid, sqF p = 0
  have hsqF_good : ∀ p ∈ goodGrid, sqF p = 0 := by
    intro p hp
    have hQsubN : gridQ h p.1 p.2 ⊆ Nset := fun z hz => mem_biUnion hp hz
    have he1 : ∀ s ∈ Icc (0 : ℝ) 1, edgeH h p.1 p.2 s ∈ Nset := fun s hs => hQsubN
      (by simp only [gridQ, edgeH, mem_ofPred_eq, Int.cast_add, Int.cast_one]; exact ⟨by nlinarith [hs.1], by nlinarith [hs.2], by nlinarith, by nlinarith⟩)
    have he2 : ∀ s ∈ Icc (0 : ℝ) 1, edgeV h (p.1 + 1) p.2 s ∈ Nset := fun s hs => hQsubN
      (by simp only [gridQ, edgeV, mem_ofPred_eq, Int.cast_add, Int.cast_one]; exact ⟨by nlinarith, by nlinarith, by nlinarith [hs.1], by nlinarith [hs.2]⟩)
    have he3 : ∀ s ∈ Icc (0 : ℝ) 1, edgeH h p.1 (p.2 + 1) s ∈ Nset := fun s hs => hQsubN
      (by simp only [gridQ, edgeH, mem_ofPred_eq, Int.cast_add, Int.cast_one]; exact ⟨by nlinarith [hs.1], by nlinarith [hs.2], by nlinarith, by nlinarith⟩)
    have he4 : ∀ s ∈ Icc (0 : ℝ) 1, edgeV h p.1 p.2 s ∈ Nset := fun s hs => hQsubN
      (by simp only [gridQ, edgeV, mem_ofPred_eq, Int.cast_add, Int.cast_one]; exact ⟨by nlinarith, by nlinarith, by nlinarith [hs.1], by nlinarith [hs.2]⟩)
    have h0 := sqInc_zero_of_continuousOn_gridQ hh p.1 p.2 F₀.continuous.continuousOn
      (fun z hz => hF₀_ne_N z (hQsubN hz))
    simp only [sqF]
    rw [← h0]
    congr 1
    · congr 1
      · congr 1
        · exact pathInc_congr _ _ _ _ (fun t _ => by simp only [FH, if_pos he1])
        · exact pathInc_congr _ _ _ _ (fun t _ => by simp only [FV, if_pos he2])
      · exact pathInc_congr _ _ _ _ (fun t _ => by simp only [FH, if_pos he3])
    · exact pathInc_congr _ _ _ _ (fun t _ => by simp only [FV, if_pos he4])
  -- Define P(z) = ∏ q ∈ badGrid, (z - gridC h q.1 q.2) ^ (d q)
  let P : ℂ → ℂ := fun z => ∏ q ∈ badGrid, (z - gridC h q.1 q.2) ^ (d q)
  have hP_ne_edgeH : ∀ i j t, P (edgeH h i j t) ≠ 0 := fun i j t =>
    Finset.prod_ne_zero_iff.mpr fun q _ =>
      zpow_ne_zero (d q) (sub_ne_zero.mpr (gridC_not_mem_edgeH hh q.1 q.2 i j t))
  have hP_ne_edgeV : ∀ i j t, P (edgeV h i j t) ≠ 0 := fun i j t =>
    Finset.prod_ne_zero_iff.mpr fun q _ =>
      zpow_ne_zero (d q) (sub_ne_zero.mpr (gridC_not_mem_edgeV hh q.1 q.2 i j t))
  have hP_ne_gridQ_good : ∀ p ∈ goodGrid, ∀ z ∈ gridQ h p.1 p.2, P z ≠ 0 := by
    intro p hp z hz
    refine Finset.prod_ne_zero_iff.mpr fun q hq => zpow_ne_zero (d q) (sub_ne_zero.mpr ?_)
    intro heq
    subst heq
    have hne_pq : q ≠ p := by
      intro hqp; subst hqp
      exact (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hp).2
    exact gridC_not_mem_gridQ_of_ne hh hne_pq hz
  have hP_cont_edgeH : ∀ i j, ContinuousOn (fun t => P (edgeH h i j t)) (Icc 0 1) := by
    intro i j
    refine continuousOn_finsetProd badGrid fun q _ => ?_
    exact ((continuous_edgeH h i j).continuousOn.sub continuousOn_const).zpow₀ (d q)
      (fun t _ => Or.inl (sub_ne_zero.mpr (gridC_not_mem_edgeH hh q.1 q.2 i j t)))
  have hP_cont_edgeV : ∀ i j, ContinuousOn (fun t => P (edgeV h i j t)) (Icc 0 1) := by
    intro i j
    refine continuousOn_finsetProd badGrid fun q _ => ?_
    exact ((continuous_edgeV h i j).continuousOn.sub continuousOn_const).zpow₀ (d q)
      (fun t _ => Or.inl (sub_ne_zero.mpr (gridC_not_mem_edgeV hh q.1 q.2 i j t)))
  -- Define HH and HV
  let HH : ℤ → ℤ → ℝ → ℂ := fun i j t => FH i j t / P (edgeH h i j t)
  let HV : ℤ → ℤ → ℝ → ℂ := fun i j t => FV i j t / P (edgeV h i j t)
  have hHH_cont : ∀ i j, ContinuousOn (HH i j) (Icc 0 1) :=
    fun i j => (hFH_cont i j).div (hP_cont_edgeH i j) (fun t _ => hP_ne_edgeH i j t)
  have hHV_cont : ∀ i j, ContinuousOn (HV i j) (Icc 0 1) :=
    fun i j => (hFV_cont i j).div (hP_cont_edgeV i j) (fun t _ => hP_ne_edgeV i j t)
  have hHH_ne : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, HH i j t ≠ 0 :=
    fun i j t ht => div_ne_zero (hFH_ne i j t ht) (hP_ne_edgeH i j t)
  have hHV_ne : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, HV i j t ≠ 0 :=
    fun i j t ht => div_ne_zero (hFV_ne i j t ht) (hP_ne_edgeV i j t)
  -- For EVERY square p ∈ grid, sqInc of (HH, HV) is 0!
  have hsqH_zero : ∀ p ∈ grid,
      pathInc (HH p.1 p.2) (hHH_cont p.1 p.2) (hHH_ne p.1 p.2) +
      pathInc (HV (p.1 + 1) p.2) (hHV_cont (p.1 + 1) p.2) (hHV_ne (p.1 + 1) p.2) -
      pathInc (HH p.1 (p.2 + 1)) (hHH_cont p.1 (p.2 + 1)) (hHH_ne p.1 (p.2 + 1)) -
      pathInc (HV p.1 p.2) (hHV_cont p.1 p.2) (hHV_ne p.1 p.2) = 0 := by
    intro p hp
    have hdiv1 := pathInc_div (hFH_cont p.1 p.2) (hFH_ne p.1 p.2) (hP_cont_edgeH p.1 p.2) (fun t _ => hP_ne_edgeH p.1 p.2 t)
    have hdiv2 := pathInc_div (hFV_cont (p.1 + 1) p.2) (hFV_ne (p.1 + 1) p.2) (hP_cont_edgeV (p.1 + 1) p.2) (fun t _ => hP_ne_edgeV (p.1 + 1) p.2 t)
    have hdiv3 := pathInc_div (hFH_cont p.1 (p.2 + 1)) (hFH_ne p.1 (p.2 + 1)) (hP_cont_edgeH p.1 (p.2 + 1)) (fun t _ => hP_ne_edgeH p.1 (p.2 + 1) t)
    have hdiv4 := pathInc_div (hFV_cont p.1 p.2) (hFV_ne p.1 p.2) (hP_cont_edgeV p.1 p.2) (fun t _ => hP_ne_edgeV p.1 p.2 t)
    change pathInc (fun t => FH p.1 p.2 t / P (edgeH h p.1 p.2 t)) _ _ +
      pathInc (fun t => FV (p.1 + 1) p.2 t / P (edgeV h (p.1 + 1) p.2 t)) _ _ -
      pathInc (fun t => FH p.1 (p.2 + 1) t / P (edgeH h p.1 (p.2 + 1) t)) _ _ -
      pathInc (fun t => FV p.1 p.2 t / P (edgeV h p.1 p.2 t)) _ _ = 0
    rw [hdiv1, hdiv2, hdiv3, hdiv4]
    -- Compute sqInc of P around p
    have hsqP :
        pathInc (fun t => P (edgeH h p.1 p.2 t)) (hP_cont_edgeH p.1 p.2) (fun t _ => hP_ne_edgeH p.1 p.2 t) +
        pathInc (fun t => P (edgeV h (p.1 + 1) p.2 t)) (hP_cont_edgeV (p.1 + 1) p.2) (fun t _ => hP_ne_edgeV (p.1 + 1) p.2 t) -
        pathInc (fun t => P (edgeH h p.1 (p.2 + 1) t)) (hP_cont_edgeH p.1 (p.2 + 1)) (fun t _ => hP_ne_edgeH p.1 (p.2 + 1) t) -
        pathInc (fun t => P (edgeV h p.1 p.2 t)) (hP_cont_edgeV p.1 p.2) (fun t _ => hP_ne_edgeV p.1 p.2 t) =
        sqF p := by
      have hprod1 := pathInc_prod badGrid (fun q t => (edgeH h p.1 p.2 t - gridC h q.1 q.2) ^ (d q))
        (fun q _ => ((continuous_edgeH h p.1 p.2).continuousOn.sub continuousOn_const).zpow₀ (d q)
          (fun t _ => Or.inl (sub_ne_zero.mpr (gridC_not_mem_edgeH hh q.1 q.2 p.1 p.2 t))))
        (fun q _ t _ => zpow_ne_zero (d q) (sub_ne_zero.mpr (gridC_not_mem_edgeH hh q.1 q.2 p.1 p.2 t)))
      have hprod2 := pathInc_prod badGrid (fun q t => (edgeV h (p.1 + 1) p.2 t - gridC h q.1 q.2) ^ (d q))
        (fun q _ => ((continuous_edgeV h (p.1 + 1) p.2).continuousOn.sub continuousOn_const).zpow₀ (d q)
          (fun t _ => Or.inl (sub_ne_zero.mpr (gridC_not_mem_edgeV hh q.1 q.2 (p.1 + 1) p.2 t))))
        (fun q _ t _ => zpow_ne_zero (d q) (sub_ne_zero.mpr (gridC_not_mem_edgeV hh q.1 q.2 (p.1 + 1) p.2 t)))
      have hprod3 := pathInc_prod badGrid (fun q t => (edgeH h p.1 (p.2 + 1) t - gridC h q.1 q.2) ^ (d q))
        (fun q _ => ((continuous_edgeH h p.1 (p.2 + 1)).continuousOn.sub continuousOn_const).zpow₀ (d q)
          (fun t _ => Or.inl (sub_ne_zero.mpr (gridC_not_mem_edgeH hh q.1 q.2 p.1 (p.2 + 1) t))))
        (fun q _ t _ => zpow_ne_zero (d q) (sub_ne_zero.mpr (gridC_not_mem_edgeH hh q.1 q.2 p.1 (p.2 + 1) t)))
      have hprod4 := pathInc_prod badGrid (fun q t => (edgeV h p.1 p.2 t - gridC h q.1 q.2) ^ (d q))
        (fun q _ => ((continuous_edgeV h p.1 p.2).continuousOn.sub continuousOn_const).zpow₀ (d q)
          (fun t _ => Or.inl (sub_ne_zero.mpr (gridC_not_mem_edgeV hh q.1 q.2 p.1 p.2 t))))
        (fun q _ t _ => zpow_ne_zero (d q) (sub_ne_zero.mpr (gridC_not_mem_edgeV hh q.1 q.2 p.1 p.2 t)))
      rw [hprod1, hprod2, hprod3, hprod4, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      have hterm : ∀ q ∈ badGrid.attach,
          pathInc (fun t => (edgeH h p.1 p.2 t - gridC h q.1.1 q.1.2) ^ (d q.1))
            (((continuous_edgeH h p.1 p.2).continuousOn.sub continuousOn_const).zpow₀ (d q.1)
              (fun t _ => Or.inl (sub_ne_zero.mpr (gridC_not_mem_edgeH hh q.1.1 q.1.2 p.1 p.2 t))))
            (fun t _ => zpow_ne_zero (d q.1) (sub_ne_zero.mpr (gridC_not_mem_edgeH hh q.1.1 q.1.2 p.1 p.2 t))) +
          pathInc (fun t => (edgeV h (p.1 + 1) p.2 t - gridC h q.1.1 q.1.2) ^ (d q.1))
            (((continuous_edgeV h (p.1 + 1) p.2).continuousOn.sub continuousOn_const).zpow₀ (d q.1)
              (fun t _ => Or.inl (sub_ne_zero.mpr (gridC_not_mem_edgeV hh q.1.1 q.1.2 (p.1 + 1) p.2 t))))
            (fun t _ => zpow_ne_zero (d q.1) (sub_ne_zero.mpr (gridC_not_mem_edgeV hh q.1.1 q.1.2 (p.1 + 1) p.2 t))) -
          pathInc (fun t => (edgeH h p.1 (p.2 + 1) t - gridC h q.1.1 q.1.2) ^ (d q.1))
            (((continuous_edgeH h p.1 (p.2 + 1)).continuousOn.sub continuousOn_const).zpow₀ (d q.1)
              (fun t _ => Or.inl (sub_ne_zero.mpr (gridC_not_mem_edgeH hh q.1.1 q.1.2 p.1 (p.2 + 1) t))))
            (fun t _ => zpow_ne_zero (d q.1) (sub_ne_zero.mpr (gridC_not_mem_edgeH hh q.1.1 q.1.2 p.1 (p.2 + 1) t))) -
          pathInc (fun t => (edgeV h p.1 p.2 t - gridC h q.1.1 q.1.2) ^ (d q.1))
            (((continuous_edgeV h p.1 p.2).continuousOn.sub continuousOn_const).zpow₀ (d q.1)
              (fun t _ => Or.inl (sub_ne_zero.mpr (gridC_not_mem_edgeV hh q.1.1 q.1.2 p.1 p.2 t))))
            (fun t _ => zpow_ne_zero (d q.1) (sub_ne_zero.mpr (gridC_not_mem_edgeV hh q.1.1 q.1.2 p.1 p.2 t))) =
          if q.1 = p then (d p : ℂ) * (2 * Real.pi * Complex.I) else 0 := by
        rintro ⟨q, _⟩ _
        dsimp only
        rw [pathInc_zpow (f := fun t => edgeH h p.1 p.2 t - gridC h q.1 q.2)
              ((continuous_edgeH h p.1 p.2).continuousOn.sub continuousOn_const)
              (fun t _ => sub_ne_zero.mpr (gridC_not_mem_edgeH hh q.1 q.2 p.1 p.2 t)) (d q),
            pathInc_zpow (f := fun t => edgeV h (p.1 + 1) p.2 t - gridC h q.1 q.2)
              ((continuous_edgeV h (p.1 + 1) p.2).continuousOn.sub continuousOn_const)
              (fun t _ => sub_ne_zero.mpr (gridC_not_mem_edgeV hh q.1 q.2 (p.1 + 1) p.2 t)) (d q),
            pathInc_zpow (f := fun t => edgeH h p.1 (p.2 + 1) t - gridC h q.1 q.2)
              ((continuous_edgeH h p.1 (p.2 + 1)).continuousOn.sub continuousOn_const)
              (fun t _ => sub_ne_zero.mpr (gridC_not_mem_edgeH hh q.1 q.2 p.1 (p.2 + 1) t)) (d q),
            pathInc_zpow (f := fun t => edgeV h p.1 p.2 t - gridC h q.1 q.2)
              ((continuous_edgeV h p.1 p.2).continuousOn.sub continuousOn_const)
              (fun t _ => sub_ne_zero.mpr (gridC_not_mem_edgeV hh q.1 q.2 p.1 p.2 t)) (d q)]
        by_cases hqp : q = p
        · subst hqp
          rw [if_pos rfl]
          have hcent := sqInc_center hh q.1 q.2
            (fun t _ => sub_ne_zero.mpr (gridC_not_mem_edgeH hh q.1 q.2 q.1 q.2 t))
            (fun t _ => sub_ne_zero.mpr (gridC_not_mem_edgeV hh q.1 q.2 (q.1 + 1) q.2 t))
            (fun t _ => sub_ne_zero.mpr (gridC_not_mem_edgeH hh q.1 q.2 q.1 (q.2 + 1) t))
            (fun t _ => sub_ne_zero.mpr (gridC_not_mem_edgeV hh q.1 q.2 q.1 q.2 t))
          linear_combination (d q : ℂ) * hcent
        · rw [if_neg hqp]
          have h0 := sqInc_zero_of_continuousOn_gridQ hh p.1 p.2
            (f := fun z => z - gridC h q.1 q.2)
            (continuousOn_id.sub continuousOn_const)
            (fun z hz heq => by
              have hzq : z = gridC h q.1 q.2 := sub_eq_zero.mp heq
              subst hzq
              exact gridC_not_mem_gridQ_of_ne hh hqp hz)
          linear_combination (d q : ℂ) * h0
      rw [Finset.sum_congr rfl hterm]
      have hsum_attach : ∑ q ∈ badGrid.attach, (if q.1 = p then (d p : ℂ) * (2 * Real.pi * Complex.I) else 0) =
          ∑ q ∈ badGrid, (if q = p then (d p : ℂ) * (2 * Real.pi * Complex.I) else 0) :=
        Finset.sum_attach badGrid (fun q => if q = p then (d p : ℂ) * (2 * Real.pi * Complex.I) else 0)
      rw [hsum_attach]
      by_cases hp_bad : p ∈ badGrid
      · rw [Finset.sum_ite_eq' badGrid p, if_pos hp_bad, ← hd_spec p]
      · rw [Finset.sum_ite_eq' badGrid p, if_neg hp_bad]
        have hp_good : p ∈ goodGrid := by
          rw [Finset.mem_filter]
          refine ⟨hp, ?_⟩
          by_contra hng
          exact hp_bad (Finset.mem_filter.mpr ⟨hp, hng⟩)
        exact (hsqF_good p hp_good).symm
    linear_combination -hsqP
  -- Define uVert on all grid vertices [-M, M] × [-M, M]
  let u₀ : ℂ := Complex.log (Fv (-(M : ℤ)) (-(M : ℤ)) / P (gridV h (-(M : ℤ)) (-(M : ℤ))))
  let uVert : ℤ → ℤ → ℂ := fun i j =>
    u₀ + (∑ a ∈ Finset.Ico (-(M : ℤ)) i, pathInc (HH a (-(M : ℤ))) (hHH_cont a (-(M : ℤ))) (hHH_ne a (-(M : ℤ)))) +
         (∑ b ∈ Finset.Ico (-(M : ℤ)) j, pathInc (HV i b) (hHV_cont i b) (hHV_ne i b))
  have huVert_V : ∀ i j, -(M : ℤ) ≤ j →
      uVert i (j + 1) - uVert i j = pathInc (HV i j) (hHV_cont i j) (hHV_ne i j) := by
    intro i j hj
    simp only [uVert]
    rw [sum_Ico_int_succ hj]
    ring
  have huVert_H : ∀ i j, -(M : ℤ) ≤ i → i < M → -(M : ℤ) ≤ j → j ≤ M →
      uVert (i + 1) j - uVert i j = pathInc (HH i j) (hHH_cont i j) (hHH_ne i j) := by
    intro i j hi1 hi2 hj1 hj2
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hj1)
    have hj_eq : j = -(M : ℤ) + n := by omega
    clear hn
    subst hj_eq
    induction n with
    | zero =>
      simp only [Nat.cast_zero, add_zero, uVert, Finset.Ico_self, Finset.sum_empty]
      rw [sum_Ico_int_succ hi1]
      ring
    | succ k ih =>
      have hk1 : -(M : ℤ) ≤ -(M : ℤ) + k := by omega
      have hk2 : -(M : ℤ) + k < M := by omega
      have hih := ih (by omega) (by omega)
      have hstep : -(M : ℤ) + ((k + 1 : ℕ) : ℤ) = (-(M : ℤ) + k) + 1 := by omega
      rw [hstep]
      have hV1 := huVert_V (i + 1) (-(M : ℤ) + k) hk1
      have hV2 := huVert_V i (-(M : ℤ) + k) hk1
      have hsq := hsqH_zero (i, -(M : ℤ) + k)
        (Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hi1, hi2⟩, Finset.mem_Ico.mpr ⟨hk1, hk2⟩⟩)
      linear_combination hih + hV1 - hV2 + hsq
  have hexp_uVert : ∀ i j, -(M : ℤ) ≤ i → i ≤ M → -(M : ℤ) ≤ j → j ≤ M →
      Complex.exp (uVert i j) = Fv i j / P (gridV h i j) := by
    intro i j hi1 hi2 hj1 hj2
    have hP_ne_v : ∀ a b, P (gridV h a b) ≠ 0 := fun a b => by
      have : gridV h a b = edgeH h a b 0 := by apply Complex.ext <;> simp [gridV, edgeH]
      rw [this]; exact hP_ne_edgeH a b 0
    have hHH0 : ∀ a b, HH a b 0 = Fv a b / P (gridV h a b) := fun a b => by
      have : edgeH h a b 0 = gridV h a b := by apply Complex.ext <;> simp [gridV, edgeH]
      simp [HH, hFH_0, this]
    have hHH1 : ∀ a b, HH a b 1 = Fv (a + 1) b / P (gridV h (a + 1) b) := fun a b => by
      have : edgeH h a b 1 = gridV h (a + 1) b := by apply Complex.ext <;> simp [gridV, edgeH]
      simp [HH, hFH_1, this]
    have hHV0 : ∀ a b, HV a b 0 = Fv a b / P (gridV h a b) := fun a b => by
      have : edgeV h a b 0 = gridV h a b := by apply Complex.ext <;> simp [gridV, edgeV]
      simp [HV, hFV_0, this]
    have hHV1 : ∀ a b, HV a b 1 = Fv a (b + 1) / P (gridV h a (b + 1)) := fun a b => by
      have : edgeV h a b 1 = gridV h a (b + 1) := by apply Complex.ext <;> simp [gridV, edgeV]
      simp [HV, hFV_1, this]
    -- First by induction on i at j = -M
    have hbot : ∀ i', -(M : ℤ) ≤ i' → i' ≤ M →
        Complex.exp (uVert i' (-(M : ℤ))) = Fv i' (-(M : ℤ)) / P (gridV h i' (-(M : ℤ))) := by
      intro i' hi'1 hi'2
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hi'1)
      have hi'_eq : i' = -(M : ℤ) + n := by omega
      clear hn
      subst hi'_eq
      induction n with
      | zero =>
        simp only [Nat.cast_zero, add_zero, uVert, Finset.Ico_self, Finset.sum_empty, u₀]
        exact Complex.exp_log (div_ne_zero (hFv_ne _ _) (hP_ne_v _ _))
      | succ k ih =>
        have hstep : -(M : ℤ) + ((k + 1 : ℕ) : ℤ) = (-(M : ℤ) + k) + 1 := by omega
        rw [hstep]
        have hdiff := huVert_H (-(M : ℤ) + k) (-(M : ℤ)) (by omega) (by omega) le_rfl (by omega)
        have heq : uVert ((-(M : ℤ) + k) + 1) (-(M : ℤ)) =
            uVert (-(M : ℤ) + k) (-(M : ℤ)) +
              pathInc (HH (-(M : ℤ) + k) (-(M : ℤ))) (hHH_cont _ _) (hHH_ne _ _) := by
          linear_combination hdiff
        rw [heq, Complex.exp_add, ih (by omega) (by omega), exp_pathInc, hHH0, hHH1]
        have hne_prev := div_ne_zero (hFv_ne (-(M : ℤ) + k) (-(M : ℤ))) (hP_ne_v (-(M : ℤ) + k) (-(M : ℤ)))
        exact mul_div_cancel₀ _ hne_prev
    -- Now by induction on j
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hj1)
    have hj_eq : j = -(M : ℤ) + m := by omega
    clear hm
    subst hj_eq
    induction m with
    | zero =>
      simpa using hbot i hi1 hi2
    | succ k ih =>
      have hstep : -(M : ℤ) + ((k + 1 : ℕ) : ℤ) = (-(M : ℤ) + k) + 1 := by omega
      rw [hstep]
      have hdiff := huVert_V i (-(M : ℤ) + k) (by omega)
      have heq : uVert i ((-(M : ℤ) + k) + 1) =
          uVert i (-(M : ℤ) + k) +
            pathInc (HV i (-(M : ℤ) + k)) (hHV_cont _ _) (hHV_ne _ _) := by
        linear_combination hdiff
      rw [heq, Complex.exp_add, ih (by omega) (by omega), exp_pathInc, hHV0, hHV1]
      have hne_prev := div_ne_zero (hFv_ne i (-(M : ℤ) + k)) (hP_ne_v i (-(M : ℤ) + k))
      exact mul_div_cancel₀ _ hne_prev
  -- Now construct a continuous lift u_sq p on each good square p ∈ goodGrid agreeing with uVert at all 4 corners!
  have hexists_usq : ∀ p ∈ goodGrid, ∃ u : ℂ → ℂ,
      ContinuousOn u (gridQ h p.1 p.2) ∧
      (∀ z ∈ gridQ h p.1 p.2, Complex.exp (u z) = F₀ z / P z) ∧
      u (gridV h p.1 p.2) = uVert p.1 p.2 ∧
      u (gridV h (p.1 + 1) p.2) = uVert (p.1 + 1) p.2 ∧
      u (gridV h p.1 (p.2 + 1)) = uVert p.1 (p.2 + 1) ∧
      u (gridV h (p.1 + 1) (p.2 + 1)) = uVert (p.1 + 1) (p.2 + 1) := by
    intro p hp
    have hp_grid : p ∈ grid := (Finset.mem_filter.mp hp).1
    have ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_grid
    have ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hp1
    have ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hp2
    have hQsubN : gridQ h p.1 p.2 ⊆ Nset := fun z hz => mem_biUnion hp hz
    have hP_cont_Q : ContinuousOn P (gridQ h p.1 p.2) := by
      refine continuousOn_finsetProd badGrid fun q hq => ?_
      refine (continuousOn_id.sub continuousOn_const).zpow₀ (d q) fun z hz => Or.inl ?_
      intro heq
      have hne_qp : q ≠ p := by
        intro hqp; subst hqp
        exact (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hp).2
      have hzq : z = gridC h q.1 q.2 := sub_eq_zero.mp heq
      subst hzq
      exact gridC_not_mem_gridQ_of_ne hh hne_qp hz
    have hFP_cont : ContinuousOn (fun z => F₀ z / P z) (gridQ h p.1 p.2) :=
      F₀.continuous.continuousOn.div hP_cont_Q (hP_ne_gridQ_good p hp)
    have hFP_ne : ∀ z ∈ gridQ h p.1 p.2, F₀ z / P z ≠ 0 :=
      fun z hz => div_ne_zero (hF₀_ne_N z (hQsubN hz)) (hP_ne_gridQ_good p hp z hz)
    obtain ⟨u₁, hu₁_cont, hu₁_exp⟩ := exists_lift_gridQ hh p.1 p.2 hFP_cont hFP_ne
    let c₀ : ℂ := uVert p.1 p.2 - u₁ (gridV h p.1 p.2)
    let u : ℂ → ℂ := fun z => u₁ z + c₀
    have hv00 : gridV h p.1 p.2 ∈ gridQ h p.1 p.2 := by
      simp only [gridQ, gridV, mem_ofPred_eq, Int.cast_add, Int.cast_one]
      exact ⟨le_rfl, by nlinarith, le_rfl, by nlinarith⟩
    have hexp_c₀ : Complex.exp c₀ = 1 := by
      simp only [c₀, Complex.exp_sub, hexp_uVert p.1 p.2 hi1 (by omega) hj1 (by omega),
        hu₁_exp _ hv00, Fv, if_pos (hQsubN hv00)]
      exact div_self (hFP_ne _ hv00)
    have hu_exp : ∀ z ∈ gridQ h p.1 p.2, Complex.exp (u z) = F₀ z / P z := by
      intro z hz
      simp only [u, Complex.exp_add, hexp_c₀, mul_one, hu₁_exp z hz]
    have hu_cont : ContinuousOn u (gridQ h p.1 p.2) := hu₁_cont.add continuousOn_const
    have hu00 : u (gridV h p.1 p.2) = uVert p.1 p.2 := by simp [u, c₀]
    -- Check the other 3 corners via pathInc along edges!
    have heH1 : ∀ s ∈ Icc (0 : ℝ) 1, edgeH h p.1 p.2 s ∈ gridQ h p.1 p.2 := fun s hs => by
      simp only [gridQ, edgeH, mem_ofPred_eq, Int.cast_add, Int.cast_one]
      exact ⟨by nlinarith [hs.1], by nlinarith [hs.2], by nlinarith, by nlinarith⟩
    have heV1 : ∀ s ∈ Icc (0 : ℝ) 1, edgeV h p.1 p.2 s ∈ gridQ h p.1 p.2 := fun s hs => by
      simp only [gridQ, edgeV, mem_ofPred_eq, Int.cast_add, Int.cast_one]
      exact ⟨by nlinarith, by nlinarith, by nlinarith [hs.1], by nlinarith [hs.2]⟩
    have heV2 : ∀ s ∈ Icc (0 : ℝ) 1, edgeV h (p.1 + 1) p.2 s ∈ gridQ h p.1 p.2 := fun s hs => by
      simp only [gridQ, edgeV, mem_ofPred_eq, Int.cast_add, Int.cast_one]
      exact ⟨by nlinarith, by nlinarith, by nlinarith [hs.1], by nlinarith [hs.2]⟩
    have hHH_eq : ∀ s ∈ Icc (0 : ℝ) 1, HH p.1 p.2 s = F₀ (edgeH h p.1 p.2 s) / P (edgeH h p.1 p.2 s) := by
      intro s _; simp only [HH, FH, if_pos (fun t ht => hQsubN (heH1 t ht))]
    have hHV1_eq : ∀ s ∈ Icc (0 : ℝ) 1, HV p.1 p.2 s = F₀ (edgeV h p.1 p.2 s) / P (edgeV h p.1 p.2 s) := by
      intro s _; simp only [HV, FV, if_pos (fun t ht => hQsubN (heV1 t ht))]
    have hHV2_eq : ∀ s ∈ Icc (0 : ℝ) 1, HV (p.1 + 1) p.2 s = F₀ (edgeV h (p.1 + 1) p.2 s) / P (edgeV h (p.1 + 1) p.2 s) := by
      intro s _; simp only [HV, FV, if_pos (fun t ht => hQsubN (heV2 t ht))]
    have h10 : u (gridV h (p.1 + 1) p.2) = uVert (p.1 + 1) p.2 := by
      have hinc := pathInc_eq_of_lift (hHH_cont p.1 p.2) (hHH_ne p.1 p.2)
        (hu_cont.comp (continuous_edgeH h p.1 p.2).continuousOn heH1)
        (fun s hs => by rw [Function.comp_apply, hu_exp _ (heH1 s hs), hHH_eq s hs])
      simp only [Function.comp_apply] at hinc
      have he0 : edgeH h p.1 p.2 0 = gridV h p.1 p.2 := by apply Complex.ext <;> simp [edgeH, gridV]
      have he1 : edgeH h p.1 p.2 1 = gridV h (p.1 + 1) p.2 := by apply Complex.ext <;> simp [edgeH, gridV]
      rw [he0, he1, hu00] at hinc
      have hdiff := huVert_H p.1 p.2 hi1 hi2 hj1 (by omega)
      linear_combination -hinc - hdiff
    have h01 : u (gridV h p.1 (p.2 + 1)) = uVert p.1 (p.2 + 1) := by
      have hinc := pathInc_eq_of_lift (hHV_cont p.1 p.2) (hHV_ne p.1 p.2)
        (hu_cont.comp (continuous_edgeV h p.1 p.2).continuousOn heV1)
        (fun s hs => by rw [Function.comp_apply, hu_exp _ (heV1 s hs), hHV1_eq s hs])
      simp only [Function.comp_apply] at hinc
      have he0 : edgeV h p.1 p.2 0 = gridV h p.1 p.2 := by apply Complex.ext <;> simp [edgeV, gridV]
      have he1 : edgeV h p.1 p.2 1 = gridV h p.1 (p.2 + 1) := by apply Complex.ext <;> simp [edgeV, gridV]
      rw [he0, he1, hu00] at hinc
      have hdiff := huVert_V p.1 p.2 hj1
      linear_combination -hinc - hdiff
    have h11 : u (gridV h (p.1 + 1) (p.2 + 1)) = uVert (p.1 + 1) (p.2 + 1) := by
      have hinc := pathInc_eq_of_lift (hHV_cont (p.1 + 1) p.2) (hHV_ne (p.1 + 1) p.2)
        (hu_cont.comp (continuous_edgeV h (p.1 + 1) p.2).continuousOn heV2)
        (fun s hs => by rw [Function.comp_apply, hu_exp _ (heV2 s hs), hHV2_eq s hs])
      simp only [Function.comp_apply] at hinc
      have he0 : edgeV h (p.1 + 1) p.2 0 = gridV h (p.1 + 1) p.2 := by apply Complex.ext <;> simp [edgeV, gridV]
      have he1 : edgeV h (p.1 + 1) p.2 1 = gridV h (p.1 + 1) (p.2 + 1) := by apply Complex.ext <;> simp [edgeV, gridV]
      rw [he0, he1, h10] at hinc
      have hdiff := huVert_V (p.1 + 1) p.2 hj1
      linear_combination -hinc - hdiff
    exact ⟨u, hu_cont, hu_exp, hu00, h10, h01, h11⟩
  -- Choose u_sq for each p ∈ goodGrid
  let uSq : (p : ℤ × ℤ) → p ∈ goodGrid → ℂ → ℂ := fun p hp => (hexists_usq p hp).choose
  -- Show any two uSq agree on their intersection
  have huSq_agree : ∀ p₁ (hp₁ : p₁ ∈ goodGrid) p₂ (hp₂ : p₂ ∈ goodGrid),
      ∀ z ∈ gridQ h p₁.1 p₁.2 ∩ gridQ h p₂.1 p₂.2, uSq p₁ hp₁ z = uSq p₂ hp₂ z := by
    intro p₁ hp₁ p₂ hp₂ z ⟨hz1, hz2⟩
    have hspec1 := (hexists_usq p₁ hp₁).choose_spec
    have hspec2 := (hexists_usq p₂ hp₂).choose_spec
    -- The intersection is convex (hence preconnected) and contains gridV h (max p₁.1 p₂.1) (max p₁.2 p₂.2)
    have hconv : Convex ℝ (gridQ h p₁.1 p₁.2 ∩ gridQ h p₂.1 p₂.2) := by
      have hQconv : ∀ a b : ℤ, Convex ℝ (gridQ h a b) := by
        intro a b x hx y hy c d hc hd hcd
        simp only [gridQ, mem_ofPred_eq, smul_re, smul_im, add_re, add_im, smul_eq_mul] at hx hy ⊢
        rcases hx with ⟨hx1, hx2, hx3, hx4⟩
        rcases hy with ⟨hy1, hy2, hy3, hy4⟩
        exact ⟨
          by linarith [mul_le_mul_of_nonneg_left hx1 hc, mul_le_mul_of_nonneg_left hy1 hd,
            show c * ((a : ℝ) * h) + d * ((a : ℝ) * h) = (a : ℝ) * h by rw [← add_mul, hcd, one_mul]],
          by linarith [mul_le_mul_of_nonneg_left hx2 hc, mul_le_mul_of_nonneg_left hy2 hd,
            show c * (((a + 1 : ℤ) : ℝ) * h) + d * (((a + 1 : ℤ) : ℝ) * h) = ((a + 1 : ℤ) : ℝ) * h by
              rw [← add_mul, hcd, one_mul]],
          by linarith [mul_le_mul_of_nonneg_left hx3 hc, mul_le_mul_of_nonneg_left hy3 hd,
            show c * ((b : ℝ) * h) + d * ((b : ℝ) * h) = (b : ℝ) * h by rw [← add_mul, hcd, one_mul]],
          by linarith [mul_le_mul_of_nonneg_left hx4 hc, mul_le_mul_of_nonneg_left hy4 hd,
            show c * (((b + 1 : ℤ) : ℝ) * h) + d * (((b + 1 : ℤ) : ℝ) * h) = ((b + 1 : ℤ) : ℝ) * h by
              rw [← add_mul, hcd, one_mul]]⟩
      exact (hQconv p₁.1 p₁.2).inter (hQconv p₂.1 p₂.2)
    set mi : ℤ := max p₁.1 p₂.1
    set mj : ℤ := max p₁.2 p₂.2
    have hmi1 : mi = p₁.1 ∨ mi = p₁.1 + 1 := by
      have h1 : (p₁.1 : ℝ) * h ≤ z.re := hz1.1
      have h2 : z.re ≤ ((p₁.1 + 1 : ℤ) : ℝ) * h := hz1.2.1
      have h3 : (p₂.1 : ℝ) * h ≤ z.re := hz2.1
      have h4 : z.re ≤ ((p₂.1 + 1 : ℤ) : ℝ) * h := hz2.2.1
      have hle : (p₂.1 : ℤ) ≤ p₁.1 + 1 := by
        have : (p₂.1 : ℝ) ≤ ((p₁.1 + 1 : ℤ) : ℝ) := le_of_mul_le_mul_right (le_trans h3 h2) hh
        exact_mod_cast this
      have : mi = max p₁.1 p₂.1 := rfl
      omega
    have hmi2 : mi = p₂.1 ∨ mi = p₂.1 + 1 := by
      have h1 : (p₁.1 : ℝ) * h ≤ z.re := hz1.1
      have h2 : z.re ≤ ((p₁.1 + 1 : ℤ) : ℝ) * h := hz1.2.1
      have h3 : (p₂.1 : ℝ) * h ≤ z.re := hz2.1
      have h4 : z.re ≤ ((p₂.1 + 1 : ℤ) : ℝ) * h := hz2.2.1
      have hle : (p₁.1 : ℤ) ≤ p₂.1 + 1 := by
        have : (p₁.1 : ℝ) ≤ ((p₂.1 + 1 : ℤ) : ℝ) := le_of_mul_le_mul_right (le_trans h1 h4) hh
        exact_mod_cast this
      have : mi = max p₁.1 p₂.1 := rfl
      omega
    have hmj1 : mj = p₁.2 ∨ mj = p₁.2 + 1 := by
      have h1 : (p₁.2 : ℝ) * h ≤ z.im := hz1.2.2.1
      have h2 : z.im ≤ ((p₁.2 + 1 : ℤ) : ℝ) * h := hz1.2.2.2
      have h3 : (p₂.2 : ℝ) * h ≤ z.im := hz2.2.2.1
      have h4 : z.im ≤ ((p₂.2 + 1 : ℤ) : ℝ) * h := hz2.2.2.2
      have hle : (p₂.2 : ℤ) ≤ p₁.2 + 1 := by
        have : (p₂.2 : ℝ) ≤ ((p₁.2 + 1 : ℤ) : ℝ) := le_of_mul_le_mul_right (le_trans h3 h2) hh
        exact_mod_cast this
      have : mj = max p₁.2 p₂.2 := rfl
      omega
    have hmj2 : mj = p₂.2 ∨ mj = p₂.2 + 1 := by
      have h1 : (p₁.2 : ℝ) * h ≤ z.im := hz1.2.2.1
      have h2 : z.im ≤ ((p₁.2 + 1 : ℤ) : ℝ) * h := hz1.2.2.2
      have h3 : (p₂.2 : ℝ) * h ≤ z.im := hz2.2.2.1
      have h4 : z.im ≤ ((p₂.2 + 1 : ℤ) : ℝ) * h := hz2.2.2.2
      have hle : (p₁.2 : ℤ) ≤ p₂.2 + 1 := by
        have : (p₁.2 : ℝ) ≤ ((p₂.2 + 1 : ℤ) : ℝ) := le_of_mul_le_mul_right (le_trans h1 h4) hh
        exact_mod_cast this
      have : mj = max p₁.2 p₂.2 := rfl
      omega
    have hv_in1 : gridV h mi mj ∈ gridQ h p₁.1 p₁.2 := by
      simp only [gridQ, gridV, mem_ofPred_eq, Int.cast_add, Int.cast_one]
      rcases hmi1 with hmi | hmi <;> rcases hmj1 with hmj | hmj <;>
        simp [hmi, hmj] <;> exact ⟨by nlinarith, by nlinarith⟩
    have hv_in2 : gridV h mi mj ∈ gridQ h p₂.1 p₂.2 := by
      simp only [gridQ, gridV, mem_ofPred_eq, Int.cast_add, Int.cast_one]
      rcases hmi2 with hmi | hmi <;> rcases hmj2 with hmj | hmj <;>
        simp [hmi, hmj] <;> exact ⟨by nlinarith, by nlinarith⟩
    have hv_eq1 : uSq p₁ hp₁ (gridV h mi mj) = uVert mi mj := by
      rcases hmi1 with hmi | hmi <;> rcases hmj1 with hmj | hmj <;> rw [hmi, hmj]
      · exact hspec1.2.2.1
      · exact hspec1.2.2.2.2.1
      · exact hspec1.2.2.2.1
      · exact hspec1.2.2.2.2.2
    have hv_eq2 : uSq p₂ hp₂ (gridV h mi mj) = uVert mi mj := by
      rcases hmi2 with hmi | hmi <;> rcases hmj2 with hmj | hmj <;> rw [hmi, hmj]
      · exact hspec2.2.2.1
      · exact hspec2.2.2.2.2.1
      · exact hspec2.2.2.2.1
      · exact hspec2.2.2.2.2.2
    have hconst := lift_sub_eq_const_of_isPreconnected hconv.isPreconnected
      (hspec1.1.mono inter_subset_left) (hspec2.1.mono inter_subset_right)
      (fun w ⟨hw1, hw2⟩ => by rw [hspec1.2.1 w hw1, hspec2.2.1 w hw2])
      z ⟨hz1, hz2⟩ (gridV h mi mj) ⟨hv_in1, hv_in2⟩
    change uSq p₁ hp₁ z - uSq p₂ hp₂ z = uSq p₁ hp₁ (gridV h mi mj) - uSq p₂ hp₂ (gridV h mi mj) at hconst
    rw [hv_eq1, hv_eq2, sub_self] at hconst
    exact sub_eq_zero.mp hconst
  -- Glue uSq into a single function uGlobal on Nset
  let uGlobal : ℂ → ℂ := fun z =>
    if hz : ∃ p ∈ goodGrid, z ∈ gridQ h p.1 p.2 then uSq hz.choose hz.choose_spec.1 z else 0
  have huGlobal_eq : ∀ p (hp : p ∈ goodGrid), ∀ z ∈ gridQ h p.1 p.2, uGlobal z = uSq p hp z := by
    intro p hp z hz
    have hex : ∃ q ∈ goodGrid, z ∈ gridQ h q.1 q.2 := ⟨p, hp, hz⟩
    simp only [uGlobal, dif_pos hex]
    exact huSq_agree hex.choose hex.choose_spec.1 p hp z ⟨hex.choose_spec.2, hz⟩
  have huGlobal_cont : ContinuousOn uGlobal Nset := by
    refine continuousOn_finset_biUnion_of_isClosed goodGrid (fun p => gridQ h p.1 p.2)
      (fun p _ => isClosed_gridQ h p.1 p.2) (fun p hp => ?_)
    exact (hexists_usq p hp).choose_spec.1.congr (huGlobal_eq p hp)
  have huGlobal_exp : ∀ z (hz : z ∈ K), Complex.exp (uGlobal z) = f.1 ⟨z, hz⟩ / P z := by
    intro z hz
    obtain ⟨p, hp, hzQ⟩ := mem_iUnion₂.mp (hKsubN hz)
    rw [huGlobal_eq p hp z hzQ, (hexists_usq p hp).choose_spec.2.1 z hzQ, hF₀ ⟨z, hz⟩]
  -- Now finish! Collect the bad centers as a Finset ℂ
  have hbad_inj : Set.InjOn (fun q : ℤ × ℤ => gridC h q.1 q.2) (badGrid : Set (ℤ × ℤ)) := by
    intro q₁ _ q₂ _ heq
    have hre := congr_arg Complex.re heq
    have him := congr_arg Complex.im heq
    simp only [gridC] at hre him
    have h1 : (q₁.1 : ℝ) + 1 / 2 = (q₂.1 : ℝ) + 1 / 2 := mul_right_cancel₀ hh.ne' hre
    have h2 : (q₁.2 : ℝ) + 1 / 2 = (q₂.2 : ℝ) + 1 / 2 := mul_right_cancel₀ hh.ne' him
    have ha : q₁.1 = q₂.1 := by exact_mod_cast (by linarith : (q₁.1 : ℝ) = (q₂.1 : ℝ))
    have hb : q₁.2 = q₂.2 := by exact_mod_cast (by linarith : (q₁.2 : ℝ) = (q₂.2 : ℝ))
    exact Prod.ext ha hb
  let S : Finset ℂ := badGrid.image (fun q => gridC h q.1 q.2)
  have hS_notK : ∀ c ∈ S, c ∉ K := by
    intro c hc hcK
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hc
    have hcQ : gridC h q.1 q.2 ∈ gridQ h q.1 q.2 := by
      simp only [gridQ, gridC, mem_ofPred_eq, Int.cast_add, Int.cast_one]
      exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    exact (Finset.mem_filter.mp hq).2 ⟨gridC h q.1 q.2, hcQ, hcK⟩
  let dC : ℂ → ℤ := fun c =>
    if hc : ∃ q ∈ badGrid, gridC h q.1 q.2 = c then d hc.choose else 0
  have hdC_eq : ∀ q ∈ badGrid, dC (gridC h q.1 q.2) = d q := by
    intro q hq
    have hex : ∃ q' ∈ badGrid, gridC h q'.1 q'.2 = gridC h q.1 q.2 := ⟨q, hq, rfl⟩
    simp only [dC, dif_pos hex]
    congr 1
    exact hbad_inj hex.choose_spec.1 hq hex.choose_spec.2
  refine ⟨S, hS_notK, dC, ?_⟩
  have hprod_eq : ∏ p ∈ S.attach, (linClass K p.1 (hS_notK p.1 p.2)) ^ (dC p.1) =
      QuotientGroup.mk (∏ p ∈ S.attach, (linNZ K p.1 (hS_notK p.1 p.2)) ^ (dC p.1)) := by
    change ∏ p ∈ S.attach, (QuotientGroup.mk' (ExpSubgroup K) (linNZ K p.1 (hS_notK p.1 p.2))) ^ (dC p.1) =
      QuotientGroup.mk' (ExpSubgroup K) (∏ p ∈ S.attach, (linNZ K p.1 (hS_notK p.1 p.2)) ^ (dC p.1))
    rw [map_prod]
    exact Finset.prod_congr rfl fun p _ => (map_zpow _ _ _).symm
  rw [hprod_eq]
  change QuotientGroup.mk f = QuotientGroup.mk (∏ p ∈ S.attach, linNZ K p.1 (hS_notK p.1 p.2) ^ dC p.1)
  rw [eq_comm, QuotientGroup.eq]
  change ∃ u : C(K, ℂ), ∀ z : K,
    ((∏ p ∈ S.attach, linNZ K p.1 (hS_notK p.1 p.2) ^ dC p.1).1 z)⁻¹ * f.1 z = Complex.exp (u z)
  refine ⟨⟨fun z : K => uGlobal z.1, (huGlobal_cont.mono hKsubN).domRestrict⟩, fun z => ?_⟩
  change ((∏ p ∈ S.attach, linNZ K p.1 (hS_notK p.1 p.2) ^ dC p.1).1 z)⁻¹ * f.1 z = Complex.exp (uGlobal z.1)
  rw [huGlobal_exp z.1 z.2]
  have hP_eq : ((∏ p ∈ S.attach, linNZ K p.1 (hS_notK p.1 p.2) ^ dC p.1).1 z) = P z.1 := by
    rw [NZ.coe_prod]
    have h1 : ∏ p ∈ S.attach, (linNZ K p.1 (hS_notK p.1 p.2) ^ dC p.1).1 z =
        ∏ c ∈ S, (z.1 - c) ^ (dC c) := by
      rw [← Finset.prod_attach S]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [NZ.coe_zpow]; rfl
    rw [h1, Finset.prod_image (fun a ha b hb hab => hbad_inj ha hb hab)]
    refine Finset.prod_congr rfl fun q hq => by rw [hdC_eq q hq]
  rw [hP_eq, div_eq_inv_mul]

/-! ### Section 6: Connecting Nat.card (ConnectedComponents Kᶜ) = 2 with IsInfCyclic (CohomG K) -/

lemma zpow_finset_sum {A : Type*} [CommGroup A] {ι : Type*} (s : Finset ι) (g : A) (k : ι → ℤ) :
    g ^ (∑ i ∈ s, k i) = ∏ i ∈ s, g ^ (k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, ih]

lemma natCard_connectedComponents_eq_two_iff_isInfCyclic {K : Set ℂ} (hK : IsCompact K) :
    Nat.card (ConnectedComponents ↥(Kᶜ)) = 2 ↔ IsInfCyclic (CohomG K) := by
  classical
  obtain ⟨R, hR, uInf, hKsub, huInf_one, hother_bdd⟩ := exists_unbounded_component hK
  constructor
  · intro hcard
    have hfin : Finite (ConnectedComponents ↥(Kᶜ)) :=
      Nat.finite_of_card_ne_zero (by omega)
    let : Fintype (ConnectedComponents ↥(Kᶜ)) := Fintype.ofFinite _
    -- There is a unique component u₁ ≠ uInf
    have hex_other : ∃ u₁ : ConnectedComponents ↥(Kᶜ), u₁ ≠ uInf := by
      by_contra hall
      push Not at hall
      have hsub : Subsingleton (ConnectedComponents ↥(Kᶜ)) :=
        ⟨fun a b => (hall a).trans (hall b).symm⟩
      have hle : Fintype.card (ConnectedComponents ↥(Kᶜ)) ≤ 1 :=
        Fintype.card_le_one_iff_subsingleton.mpr hsub
      rw [Nat.card_eq_fintype_card] at hcard
      omega
    obtain ⟨u₁, hu₁_ne⟩ := hex_other
    have hall_two : ∀ u : ConnectedComponents ↥(Kᶜ), u = uInf ∨ u = u₁ := by
      intro u
      by_contra hneither
      push Not at hneither
      have hcard3 : 3 ≤ Nat.card (ConnectedComponents ↥(Kᶜ)) := by
        have hsub : ({uInf, u₁, u} : Finset (ConnectedComponents ↥(Kᶜ))).card ≤
            Fintype.card (ConnectedComponents ↥(Kᶜ)) :=
          Finset.card_le_univ _
        rw [Nat.card_eq_fintype_card]
        have h3 : ({uInf, u₁, u} : Finset (ConnectedComponents ↥(Kᶜ))).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hneither.2.symm]
          · simp [hu₁_ne.symm, hneither.1.symm]
        omega
      omega
    obtain ⟨p₁, hp₁_eq⟩ := ConnectedComponents.surjective_coe u₁
    refine ⟨linClass K p₁.1 p₁.2, ?_, ?_⟩
    · -- Linear independence for S = {p₁}
      intro n hn
      have hbdd : Bornology.IsBounded (connectedComponentIn Kᶜ p₁.1) := by
        rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
        refine ⟨R, fun z hz => ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hother_bdd p₁ (hp₁_eq.symm ▸ hu₁_ne) z hz
      have hprod1 : ∏ p ∈ ({p₁.1} : Finset ℂ).attach,
          (linClass K p.1 (by rw [Finset.mem_singleton.mp p.2]; exact p₁.2)) ^ n = 1 := by
        have h1 : ({p₁.1} : Finset ℂ).attach = {⟨p₁.1, Finset.mem_singleton_self _⟩} := by
          ext ⟨x, hx⟩
          simp [Finset.mem_singleton.mp hx]
        rw [h1, Finset.prod_singleton]
        exact hn
      have hres := linear_indep_bounded hK {p₁.1}
        (fun p hp => by rw [Finset.mem_singleton.mp hp]; exact p₁.2)
        (fun p hp => by rw [Finset.mem_singleton.mp hp]; exact hbdd)
        (fun p hp q hq hne => False.elim (hne ((Finset.mem_singleton.mp hp).trans (Finset.mem_singleton.mp hq).symm)))
        (fun _ => n)
        hprod1
        p₁.1 (Finset.mem_singleton_self p₁.1)
      exact hres
    · -- Generation
      intro x
      obtain ⟨S, hS, d, rfl⟩ := generation_by_linClass hK x
      have hfac : ∀ p : { c // c ∈ S }, ∃ k : ℤ,
          (linClass K p.1 (hS p.1 p.2)) ^ (d p.1) = (linClass K p₁.1 p₁.2) ^ k := by
        intro p
        rcases hall_two (ConnectedComponents.mk ⟨p.1, hS p.1 p.2⟩) with hinf | hu1
        · refine ⟨0, ?_⟩
          rw [huInf_one ⟨p.1, hS p.1 p.2⟩ hinf, one_zpow, zpow_zero]
        · refine ⟨d p.1, ?_⟩
          have hsame : p.1 ∈ connectedComponentIn Kᶜ p₁.1 := by
            have h1 : connectedComponent (⟨p.1, hS p.1 p.2⟩ : ↥(Kᶜ)) = connectedComponent p₁ :=
              ConnectedComponents.coe_eq_coe.mp (hu1.trans hp₁_eq.symm)
            have hmem : (⟨p.1, hS p.1 p.2⟩ : ↥(Kᶜ)) ∈ connectedComponent p₁ := h1 ▸ mem_connectedComponent
            rw [connectedComponentIn_eq_image p₁.2]
            exact ⟨⟨p.1, hS p.1 p.2⟩, hmem, rfl⟩
          rw [← linClass_eq_of_same_component hK p₁.2 (hS p.1 p.2) hsame]
      choose k hk using hfac
      refine ⟨∑ p ∈ S.attach, k p, ?_⟩
      rw [zpow_finset_sum]
      exact Finset.prod_congr rfl fun p _ => hk p
  · rintro ⟨g, hord, hgen⟩
    -- First show there exists u₁ ≠ uInf
    have hex_other : ∃ u₁ : ConnectedComponents ↥(Kᶜ), u₁ ≠ uInf := by
      by_contra hall
      push Not at hall
      obtain ⟨S, hS, d, hg_eq⟩ := generation_by_linClass hK g
      have hg1 : g = 1 := by
        rw [hg_eq]
        refine Finset.prod_eq_one fun p _ => ?_
        rw [huInf_one ⟨p.1, hS p.1 p.2⟩ (hall _), one_zpow]
      have : (1 : ℤ) = 0 := hord 1 (by simpa using hg1)
      omega
    obtain ⟨u₁, hu₁_ne⟩ := hex_other
    -- Next show every u is uInf or u₁
    have hall_two : ∀ u : ConnectedComponents ↥(Kᶜ), u = uInf ∨ u = u₁ := by
      intro u₂
      by_contra hneither
      push Not at hneither
      obtain ⟨p₁, hp₁_eq⟩ := ConnectedComponents.surjective_coe u₁
      obtain ⟨p₂, hp₂_eq⟩ := ConnectedComponents.surjective_coe u₂
      have hp_ne : p₁.1 ≠ p₂.1 := by
        intro heq
        have : p₁ = p₂ := Subtype.ext heq
        exact hneither.2 (hp₂_eq.symm.trans (this ▸ hp₁_eq))
      have hcomp_ne : connectedComponentIn Kᶜ p₁.1 ≠ connectedComponentIn Kᶜ p₂.1 := by
        intro heq
        have hmem : p₁.1 ∈ connectedComponentIn Kᶜ p₂.1 := heq ▸ mem_connectedComponentIn p₁.2
        rw [connectedComponentIn_eq_image p₂.2] at hmem
        rcases hmem with ⟨q, hq, hqp⟩
        have h1 : p₁ ∈ connectedComponent p₂ := (Subtype.ext hqp.symm : p₁ = q) ▸ hq
        have h2 : ConnectedComponents.mk p₁ = ConnectedComponents.mk p₂ :=
          ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq_iff_mem.mpr h1)
        exact hneither.2 (hp₂_eq.symm.trans (h2.symm.trans hp₁_eq))
      obtain ⟨a, ha⟩ := hgen (linClass K p₁.1 p₁.2)
      obtain ⟨b, hb⟩ := hgen (linClass K p₂.1 p₂.2)
      have hbdd1 : Bornology.IsBounded (connectedComponentIn Kᶜ p₁.1) := by
        rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
        exact ⟨R, fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hother_bdd p₁ (hp₁_eq.symm ▸ hu₁_ne) z hz⟩
      have hbdd2 : Bornology.IsBounded (connectedComponentIn Kᶜ p₂.1) := by
        rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
        exact ⟨R, fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hother_bdd p₂ (hp₂_eq.symm ▸ hneither.1) z hz⟩
      -- If a = 0, then linClass p₁ = 1, contradicting linear_indep_bounded on {p₁}
      have ha_ne : a ≠ 0 := by
        intro ha0
        subst ha0
        rw [zpow_zero] at ha
        have hprod0 : ∏ p ∈ ({p₁.1} : Finset ℂ).attach,
            (linClass K p.1 (by rw [Finset.mem_singleton.mp p.2]; exact p₁.2)) ^ (1 : ℤ) = 1 := by
          have h1 : ({p₁.1} : Finset ℂ).attach = {⟨p₁.1, Finset.mem_singleton_self _⟩} := by
            ext ⟨x, hx⟩
            simp [Finset.mem_singleton.mp hx]
          rw [h1, Finset.prod_singleton, zpow_one]
          exact ha
        have hres := linear_indep_bounded hK {p₁.1}
          (fun p hp => by rw [Finset.mem_singleton.mp hp]; exact p₁.2)
          (fun p hp => by rw [Finset.mem_singleton.mp hp]; exact hbdd1)
          (fun p hp q hq hne => False.elim (hne ((Finset.mem_singleton.mp hp).trans (Finset.mem_singleton.mp hq).symm)))
          (fun _ => 1)
          hprod0
          p₁.1 (Finset.mem_singleton_self p₁.1)
        omega
      -- Now linClass p₁ ^ b * linClass p₂ ^ (-a) = g^(a*b) * g^(-b*a) = 1
      let n : ℂ → ℤ := fun p => if p = p₁.1 then b else -a
      have hS2_notK : ∀ p ∈ ({p₁.1, p₂.1} : Finset ℂ), p ∉ K := fun p hp => by
        rcases Finset.mem_insert.mp hp with rfl | h2
        · exact p₁.2
        · rw [Finset.mem_singleton.mp h2]; exact p₂.2
      have hprod1 : ∏ p ∈ ({p₁.1, p₂.1} : Finset ℂ).attach,
          (linClass K p.1 (hS2_notK p.1 p.2)) ^ (n p.1) = 1 := by
        have hattach : ({p₁.1, p₂.1} : Finset ℂ).attach =
            {⟨p₁.1, Finset.mem_insert_self _ _⟩, ⟨p₂.1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩} := by
          ext ⟨x, hx⟩
          simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
          exact Finset.mem_insert.mp hx |>.imp id Finset.mem_singleton.mp
        rw [hattach, Finset.prod_insert (by simp [hp_ne]), Finset.prod_singleton]
        simp only [n, if_pos rfl, if_neg hp_ne.symm]
        rw [ha, hb, ← zpow_mul, ← zpow_mul, ← zpow_add]
        have : a * b + b * -a = 0 := by ring
        rw [this, zpow_zero]
      have hres := linear_indep_bounded hK {p₁.1, p₂.1}
        hS2_notK
        (fun p hp => by
          rcases Finset.mem_insert.mp hp with rfl | h2
          · exact hbdd1
          · rw [Finset.mem_singleton.mp h2]; exact hbdd2)
        (fun p hp q hq hne => by
          rcases Finset.mem_insert.mp hp with rfl | hp2 <;>
          rcases Finset.mem_insert.mp hq with rfl | hq2
          · exact False.elim (hne rfl)
          · rw [Finset.mem_singleton.mp hq2]; exact hcomp_ne
          · rw [Finset.mem_singleton.mp hp2]; exact hcomp_ne.symm
          · exact False.elim (hne ((Finset.mem_singleton.mp hp2).trans (Finset.mem_singleton.mp hq2).symm)))
        n hprod1 p₂.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂.1))
      simp only [n, if_neg hp_ne.symm] at hres
      omega
    -- Therefore ConnectedComponents ↥(Kᶜ) ≃ Bool, so Nat.card = 2
    let e : ConnectedComponents ↥(Kᶜ) ≃ Bool :=
      { toFun := fun u => if u = uInf then false else true
        invFun := fun b => if b then u₁ else uInf
        left_inv := fun u => by
          rcases hall_two u with rfl | rfl
          · simp
          · simp [hu₁_ne]
        right_inv := fun b => by
          cases b <;> simp [hu₁_ne] }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-! ### Section 7: Transfer between ℝ × ℝ and ℂ -/

noncomputable def planeEquiv : (ℝ × ℝ) ≃ₜ ℂ := Complex.equivRealProdCLM.toHomeomorph.symm

lemma connectedComponents_compl_equiv (α : Set (ℝ × ℝ)) :
    Nonempty (ConnectedComponents ↥(αᶜ) ≃
      ConnectedComponents ↥((planeEquiv '' α)ᶜ)) := by
  have himg : planeEquiv '' (αᶜ) = (planeEquiv '' α)ᶜ :=
    planeEquiv.image_compl α
  let e : ↥(αᶜ) ≃ₜ ↥((planeEquiv '' α)ᶜ) :=
    (planeEquiv.image (αᶜ)).trans (Homeomorph.setCongr himg)
  exact ⟨{
    toFun := (ConnectedComponents.continuous_coe.comp e.continuous).connectedComponentsLift
    invFun := (ConnectedComponents.continuous_coe.comp e.symm.continuous).connectedComponentsLift
    left_inv := fun c => by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      rw [Continuous.connectedComponentsLift_apply_coe]
      dsimp only [Function.comp_apply]
      rw [Continuous.connectedComponentsLift_apply_coe]
      simp
    right_inv := fun c => by
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
      rw [Continuous.connectedComponentsLift_apply_coe]
      dsimp only [Function.comp_apply]
      rw [Continuous.connectedComponentsLift_apply_coe]
      simp }⟩

end OMA.P_mo_188420

theorem OMA.solution : type_of% @OMA.S_mo_188420.main := by
  intro α β hαc _ hβc _ ⟨hαβ⟩
  open OMA.P_mo_188420 in
  have hαC : IsCompact (planeEquiv '' α) := hαc.image planeEquiv.continuous
  have hβC : IsCompact (planeEquiv '' β) := hβc.image planeEquiv.continuous
  have he : ↥(planeEquiv '' α) ≃ₜ ↥(planeEquiv '' β) :=
    (planeEquiv.image α).symm.trans (hαβ.trans (planeEquiv.image β))
  obtain ⟨eα⟩ := connectedComponents_compl_equiv α
  obtain ⟨eβ⟩ := connectedComponents_compl_equiv β
  rw [Nat.card_congr eα, Nat.card_congr eβ,
    natCard_connectedComponents_eq_two_iff_isInfCyclic hαC,
    natCard_connectedComponents_eq_two_iff_isInfCyclic hβC,
    isInfCyclic_of_homeomorph he]
