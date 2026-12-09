import OMAStatements.S_mo_273710

namespace OMA.P_mo_273710

open scoped ENNReal BigOperators

private def opFun (π : ℕ → Option ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  match π n with
  | none => 0
  | some m => f m

private lemma opFun_add (π : ℕ → Option ℕ) (f g : ℕ → ℂ) :
    opFun π (f + g) = opFun π f + opFun π g := by
  ext n
  cases h : π n <;> simp [opFun, h]

private lemma opFun_smul (π : ℕ → Option ℕ) (c : ℂ) (f : ℕ → ℂ) :
    opFun π (c • f) = c • opFun π f := by
  ext n
  cases h : π n <;> simp [opFun, h]

private lemma opFun_conj (π : ℕ → Option ℕ) (f : ℕ → ℂ) (n : ℕ) :
    opFun π (fun k => starRingEnd ℂ (f k)) n = starRingEnd ℂ (opFun π f n) := by
  cases h : π n <;> simp [opFun, h]

private lemma memℓp_opFun {π : ℕ → Option ℕ}
    (hπ : ∀ n₁ n₂ m, π n₁ = some m → π n₂ = some m → n₁ = n₂)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℕ → ℂ} (hf : Memℓp f p) :
    Memℓp (opFun π f) p := by
  by_cases hp_top : p = ∞
  · subst hp_top
    rw [memℓp_infty_iff] at hf ⊢
    rcases hf with ⟨C, hC⟩
    refine ⟨max C 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    cases h : π n with
    | none => simp [opFun, h]
    | some m =>
      simp only [opFun, h]
      exact (hC ⟨m, rfl⟩).trans (le_max_left C 0)
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (by positivity) hp_top
    rw [memℓp_gen_iff hp0] at hf ⊢
    have hsum_le : ∀ s : Finset ℕ,
        ∑ n ∈ s, ‖opFun π f n‖ ^ p.toReal ≤ ∑' m : ℕ, ‖f m‖ ^ p.toReal := by
      intro s
      let s' := s.filter (fun n => (π n).isSome)
      let idx : ℕ → ℕ := fun n => (π n).getD 0
      have hs_eq : ∑ n ∈ s, ‖opFun π f n‖ ^ p.toReal = ∑ n ∈ s', ‖f (idx n)‖ ^ p.toReal := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        cases h : π n with
        | none => simp [opFun, h, Real.zero_rpow hp0.ne']
        | some m => simp [opFun, idx, h]
      have hinj : ∀ a ∈ s', ∀ b ∈ s', idx a = idx b → a = b := by
        intro a ha b hb heq
        rw [Finset.mem_filter] at ha hb
        cases hpa : π a with
        | none => simp [hpa] at ha
        | some ma =>
          cases hpb : π b with
          | none => simp [hpb] at hb
          | some mb =>
            have hm : ma = mb := by simpa [idx, hpa, hpb] using heq
            exact hπ a b mb (hm ▸ hpa) hpb
      have himg : ∑ m ∈ s'.image idx, ‖f m‖ ^ p.toReal = ∑ n ∈ s', ‖f (idx n)‖ ^ p.toReal :=
        Finset.sum_image hinj
      rw [hs_eq, ← himg]
      exact hf.sum_le_tsum (s'.image idx) fun _ _ => by positivity
    exact summable_of_sum_le (fun _ => by positivity) hsum_le

private lemma norm_opFun_le {π : ℕ → Option ℕ}
    (hπ : ∀ n₁ n₂ m, π n₁ = some m → π n₂ = some m → n₁ = n₂)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : lp (fun _ : ℕ => ℂ) p) :
    ‖(⟨opFun π f, memℓp_opFun hπ Fact.out f.2⟩ : lp (fun _ : ℕ => ℂ) p)‖ ≤ ‖f‖ := by
  by_cases hp_top : p = ∞
  · subst hp_top
    rw [lp.norm_eq_ciSup, lp.norm_eq_ciSup]
    refine ciSup_le fun n => ?_
    cases h : π n with
    | none =>
      simp only [opFun, h, norm_zero]
      exact Real.iSup_nonneg fun m => norm_nonneg (f m)
    | some m =>
      simp only [opFun, h]
      exact le_ciSup (memℓp_infty_iff.mp f.2) m
  · have hp1 : 1 ≤ p := Fact.out
    have hp_ne0 : p ≠ 0 := by
      intro h0
      subst h0
      norm_num at hp1
    have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp_ne0 hp_top
    rw [lp.norm_eq_tsum_rpow hp0, lp.norm_eq_tsum_rpow hp0]
    refine Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity) ?_ (one_div_nonneg.mpr hp0.le)
    have hf_sum : Summable (fun m : ℕ => ‖(f : ℕ → ℂ) m‖ ^ p.toReal) := (memℓp_gen_iff hp0).mp f.2
    have hsum_le : ∀ s : Finset ℕ,
        ∑ n ∈ s, ‖opFun π f n‖ ^ p.toReal ≤ ∑' m : ℕ, ‖(f : ℕ → ℂ) m‖ ^ p.toReal := by
      intro s
      let s' := s.filter (fun n => (π n).isSome)
      let idx : ℕ → ℕ := fun n => (π n).getD 0
      have hs_eq : ∑ n ∈ s, ‖opFun π f n‖ ^ p.toReal =
          ∑ n ∈ s', ‖(f : ℕ → ℂ) (idx n)‖ ^ p.toReal := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        cases h : π n with
        | none => simp [opFun, h, Real.zero_rpow hp0.ne']
        | some m => simp [opFun, idx, h]
      have hinj : ∀ a ∈ s', ∀ b ∈ s', idx a = idx b → a = b := by
        intro a ha b hb heq
        rw [Finset.mem_filter] at ha hb
        cases hpa : π a with
        | none => simp [hpa] at ha
        | some ma =>
          cases hpb : π b with
          | none => simp [hpb] at hb
          | some mb =>
            have hm : ma = mb := by simpa [idx, hpa, hpb] using heq
            exact hπ a b mb (hm ▸ hpa) hpb
      have himg : ∑ m ∈ s'.image idx, ‖(f : ℕ → ℂ) m‖ ^ p.toReal =
          ∑ n ∈ s', ‖(f : ℕ → ℂ) (idx n)‖ ^ p.toReal :=
        Finset.sum_image hinj
      rw [hs_eq, ← himg]
      exact hf_sum.sum_le_tsum (s'.image idx) fun _ _ => by positivity
    exact Real.tsum_le_of_sum_le (fun _ => by positivity) hsum_le

private noncomputable def opCLM (π : ℕ → Option ℕ)
    (hπ : ∀ n₁ n₂ m, π n₁ = some m → π n₂ = some m → n₁ = n₂)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : lp (fun _ : ℕ => ℂ) p →L[ℂ] lp (fun _ : ℕ => ℂ) p :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨opFun π f, memℓp_opFun hπ Fact.out f.2⟩
      map_add' := fun f g => by
        ext n
        exact congrFun (opFun_add π f g) n
      map_smul' := fun c f => by
        ext n
        exact congrFun (opFun_smul π c f) n }
    1 fun f => by
      simpa using norm_opFun_le hπ f

private def πL₁ (n : ℕ) : Option ℕ := some (2 * n + 1)
private def πL₂ (n : ℕ) : Option ℕ := some (2 * n + 2)
private def πP₁ (n : ℕ) : Option ℕ := if n % 2 = 1 then some ((n - 1) / 2) else none
private def πP₂ (n : ℕ) : Option ℕ := if 0 < n ∧ n % 2 = 0 then some ((n - 1) / 2) else none

private lemma hπL₁ : ∀ n₁ n₂ m, πL₁ n₁ = some m → πL₁ n₂ = some m → n₁ = n₂ := by
  intro n₁ n₂ m h1 h2
  simp only [πL₁, Option.some.injEq] at h1 h2
  omega

private lemma hπL₂ : ∀ n₁ n₂ m, πL₂ n₁ = some m → πL₂ n₂ = some m → n₁ = n₂ := by
  intro n₁ n₂ m h1 h2
  simp only [πL₂, Option.some.injEq] at h1 h2
  omega

private lemma hπP₁ : ∀ n₁ n₂ m, πP₁ n₁ = some m → πP₁ n₂ = some m → n₁ = n₂ := by
  intro n₁ n₂ m h1 h2
  simp only [πP₁] at h1 h2
  split_ifs at h1 h2 with c1 c2
  · simp only [Option.some.injEq] at h1 h2
    omega

private lemma hπP₂ : ∀ n₁ n₂ m, πP₂ n₁ = some m → πP₂ n₂ = some m → n₁ = n₂ := by
  intro n₁ n₂ m h1 h2
  simp only [πP₂] at h1 h2
  split_ifs at h1 h2 with c1 c2
  · simp only [Option.some.injEq] at h1 h2
    omega

private def treeAdj (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  opFun πL₁ f n + opFun πL₂ f n + opFun πP₁ f n + opFun πP₂ f n

private noncomputable def treeCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lp (fun _ : ℕ => ℂ) p →L[ℂ] lp (fun _ : ℕ => ℂ) p :=
  opCLM πL₁ hπL₁ p + opCLM πL₂ hπL₂ p + opCLM πP₁ hπP₁ p + opCLM πP₂ hπP₂ p

private lemma treeCLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : lp (fun _ : ℕ => ℂ) p) (n : ℕ) :
    treeCLM p f n = treeAdj f n := by
  rfl

private lemma memℓp_treeAdj {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℕ → ℂ} (hf : Memℓp f p) :
    Memℓp (treeAdj f) p :=
  (((memℓp_opFun hπL₁ hp hf).add (memℓp_opFun hπL₂ hp hf)).add
    (memℓp_opFun hπP₁ hp hf)).add (memℓp_opFun hπP₂ hp hf)

private lemma summable_mul_of_memℓp {p q : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hpq : p⁻¹ + q⁻¹ = 1) {f g : ℕ → ℂ} (hf : Memℓp f p) (hg : Memℓp g q) :
    Summable (fun n => f n * g n) := by
  by_cases hp1 : p = 1
  · subst hp1
    have hq_top : q = ∞ := by
      by_contra hq_ne
      have hq_ne0 : q ≠ 0 := by
        intro h0
        subst h0
        simp at hpq
      have hq0 : 0 < q.toReal := ENNReal.toReal_pos hq_ne0 hq_ne
      have h1 : (1 : ℝ≥0∞) + q⁻¹ = 1 := by simpa using hpq
      have h1' := congrArg ENNReal.toReal h1
      rw [ENNReal.toReal_add (by norm_num) (ENNReal.inv_ne_top.mpr hq_ne0),
        ENNReal.toReal_one, ENNReal.toReal_inv] at h1'
      have hqinv : 0 < q.toReal⁻¹ := inv_pos.mpr hq0
      linarith
    subst hq_top
    have hf1 : Summable (fun n => ‖f n‖) := by
      simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).mp hf
    rw [memℓp_infty_iff] at hg
    rcases hg with ⟨C, hC⟩
    refine Summable.of_norm_bounded (hf1.mul_left (max C 0)) fun n => ?_
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC ⟨n, rfl⟩).trans (le_max_left C 0)) (norm_nonneg _)
  · have hq_top : q ≠ ∞ := by
      intro hq
      subst hq
      simp only [ENNReal.inv_top, add_zero] at hpq
      exact hp1 (ENNReal.inv_eq_one.mp hpq)
    have hq_ne0 : q ≠ 0 := by
      intro h0
      subst h0
      simp at hpq
    have hp_ne0 : p ≠ 0 := by
      intro h0
      subst h0
      norm_num at hp
    have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp_ne0 hp_top
    have hq0 : 0 < q.toReal := ENNReal.toReal_pos hq_ne0 hq_top
    have hf' : Summable (fun n => ‖f n‖ ^ p.toReal) := (memℓp_gen_iff hp0).mp hf
    have hg' : Summable (fun n => ‖g n‖ ^ q.toReal) := (memℓp_gen_iff hq0).mp hg
    have hpqR : p.toReal⁻¹ + q.toReal⁻¹ = 1 := by
      have h := congrArg ENNReal.toReal hpq
      rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp_ne0) (ENNReal.inv_ne_top.mpr hq_ne0),
        ENNReal.toReal_inv, ENNReal.toReal_inv] at h
      simpa using h
    refine Summable.of_norm_bounded (hf'.add hg') fun n => ?_
    rw [norm_mul]
    set a := ‖f n‖
    set b := ‖g n‖
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    by_cases hcmp : a ^ p.toReal ≤ b ^ q.toReal
    · have ha_le : a ≤ (b ^ q.toReal) ^ p.toReal⁻¹ := by
        have := Real.rpow_le_rpow (by positivity) hcmp (by positivity : 0 ≤ p.toReal⁻¹)
        rwa [← Real.rpow_mul ha, mul_inv_cancel₀ hp0.ne', Real.rpow_one] at this
      have hab : a * b ≤ b ^ q.toReal := by
        calc
          a * b ≤ (b ^ q.toReal) ^ p.toReal⁻¹ * b := mul_le_mul_of_nonneg_right ha_le hb
          _ = b ^ (q.toReal * p.toReal⁻¹) * b ^ (1 : ℝ) := by
              rw [← Real.rpow_mul hb, Real.rpow_one]
          _ = b ^ (q.toReal * p.toReal⁻¹ + 1) := (Real.rpow_add' hb (by positivity)).symm
          _ = b ^ q.toReal := by
              congr 1
              have hq_eq : q.toReal * (p.toReal⁻¹ + q.toReal⁻¹) = q.toReal := by rw [hpqR, mul_one]
              have hqq : q.toReal * q.toReal⁻¹ = 1 := mul_inv_cancel₀ hq0.ne'
              linarith
      exact hab.trans (le_add_of_nonneg_left (by positivity))
    · have hcmp' : b ^ q.toReal ≤ a ^ p.toReal := le_of_not_ge hcmp
      have hb_le : b ≤ (a ^ p.toReal) ^ q.toReal⁻¹ := by
        have := Real.rpow_le_rpow (by positivity) hcmp' (by positivity : 0 ≤ q.toReal⁻¹)
        rwa [← Real.rpow_mul hb, mul_inv_cancel₀ hq0.ne', Real.rpow_one] at this
      have hab : a * b ≤ a ^ p.toReal := by
        calc
          a * b ≤ a * (a ^ p.toReal) ^ q.toReal⁻¹ := mul_le_mul_of_nonneg_left hb_le ha
          _ = a ^ (1 : ℝ) * a ^ (p.toReal * q.toReal⁻¹) := by
              rw [← Real.rpow_mul ha, Real.rpow_one]
          _ = a ^ (1 + p.toReal * q.toReal⁻¹) := (Real.rpow_add' ha (by positivity)).symm
          _ = a ^ p.toReal := by
              congr 1
              have hp_eq : p.toReal * (p.toReal⁻¹ + q.toReal⁻¹) = p.toReal := by rw [hpqR, mul_one]
              have hpp : p.toReal * p.toReal⁻¹ = 1 := mul_inv_cancel₀ hp0.ne'
              linarith
      exact hab.trans (le_add_of_nonneg_right (by positivity))

private lemma tsum_L1_eq_P1 (f g : ℕ → ℂ) :
    ∑' n, opFun πL₁ f n * g n = ∑' m, f m * opFun πP₁ g m := by
  refine tsum_eq_tsum_of_ne_zero_bij (fun x => (x.1 - 1) / 2) ?_ ?_ ?_
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    change (a - 1) / 2 = (b - 1) / 2 at hab
    simp only [Function.mem_support, ne_eq] at ha hb
    have ha1 : a % 2 = 1 := by
      by_contra hne
      apply ha
      simp [opFun, πP₁, if_neg hne]
    have hb1 : b % 2 = 1 := by
      by_contra hne
      apply hb
      simp [opFun, πP₁, if_neg hne]
    exact Subtype.ext (show a = b by omega)
  · intro n hn
    simp only [Function.mem_support, ne_eq] at hn
    have hodd : (2 * n + 1) % 2 = 1 := by omega
    have hdiv : ((2 * n + 1) - 1) / 2 = n := by omega
    have hmem : 2 * n + 1 ∈ Function.support (fun m => f m * opFun πP₁ g m) := by
      simp only [Function.mem_support, ne_eq, opFun, πP₁, if_pos hodd, hdiv]
      simpa [opFun, πL₁] using hn
    refine ⟨⟨2 * n + 1, hmem⟩, by dsimp only; omega⟩
  · rintro ⟨m, hm⟩
    simp only [Function.mem_support, ne_eq] at hm
    have hm1 : m % 2 = 1 := by
      by_contra hne
      apply hm
      simp [opFun, πP₁, if_neg hne]
    have hmeq : 2 * ((m - 1) / 2) + 1 = m := by omega
    simp only [opFun, πL₁, πP₁, if_pos hm1, hmeq]

private lemma tsum_L2_eq_P2 (f g : ℕ → ℂ) :
    ∑' n, opFun πL₂ f n * g n = ∑' m, f m * opFun πP₂ g m := by
  refine tsum_eq_tsum_of_ne_zero_bij (fun x => (x.1 - 2) / 2) ?_ ?_ ?_
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    change (a - 2) / 2 = (b - 2) / 2 at hab
    simp only [Function.mem_support, ne_eq] at ha hb
    have ha2 : 0 < a ∧ a % 2 = 0 := by
      by_contra hne
      apply ha
      simp [opFun, πP₂, if_neg hne]
    have hb2 : 0 < b ∧ b % 2 = 0 := by
      by_contra hne
      apply hb
      simp [opFun, πP₂, if_neg hne]
    exact Subtype.ext (show a = b by omega)
  · intro n hn
    simp only [Function.mem_support, ne_eq] at hn
    have hev : 0 < 2 * n + 2 ∧ (2 * n + 2) % 2 = 0 := by omega
    have hdiv : ((2 * n + 2) - 1) / 2 = n := by omega
    have hmem : 2 * n + 2 ∈ Function.support (fun m => f m * opFun πP₂ g m) := by
      simp only [Function.mem_support, ne_eq, opFun, πP₂, if_pos hev, hdiv]
      simpa [opFun, πL₂] using hn
    refine ⟨⟨2 * n + 2, hmem⟩, by dsimp only; omega⟩
  · rintro ⟨m, hm⟩
    simp only [Function.mem_support, ne_eq] at hm
    have hm2 : 0 < m ∧ m % 2 = 0 := by
      by_contra hne
      apply hm
      simp [opFun, πP₂, if_neg hne]
    have hmeq : 2 * ((m - 2) / 2) + 2 = m := by omega
    have hdiv : (m - 1) / 2 = (m - 2) / 2 := by omega
    simp only [opFun, πL₂, πP₂, if_pos hm2, hmeq, hdiv]

private lemma treeAdj_sym {p q : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hpq : p⁻¹ + q⁻¹ = 1)
    {f g : ℕ → ℂ} (hf : Memℓp f p) (hg : Memℓp g q) :
    ∑' n, treeAdj f n * g n = ∑' n, f n * treeAdj g n := by
  have sL1f := summable_mul_of_memℓp hp hp_top hpq (memℓp_opFun hπL₁ hp hf) hg
  have sL2f := summable_mul_of_memℓp hp hp_top hpq (memℓp_opFun hπL₂ hp hf) hg
  have sP1f := summable_mul_of_memℓp hp hp_top hpq (memℓp_opFun hπP₁ hp hf) hg
  have sP2f := summable_mul_of_memℓp hp hp_top hpq (memℓp_opFun hπP₂ hp hf) hg
  have sL1g := summable_mul_of_memℓp hp hp_top hpq hf (memℓp_opFun hπP₁ (by
    have : (1 : ℝ≥0∞) ≤ q := by
      by_contra hlt
      have hqt : q < 1 := lt_of_not_ge hlt
      have : 1 < q⁻¹ := ENNReal.one_lt_inv.mpr hqt
      have : 1 < p⁻¹ + q⁻¹ := lt_of_lt_of_le this (le_add_self)
      rw [hpq] at this
      exact lt_irrefl 1 this
    exact this) hg)
  have sL2g := summable_mul_of_memℓp hp hp_top hpq hf (memℓp_opFun hπP₂ (by
    by_contra hlt
    have hqt : q < 1 := lt_of_not_ge hlt
    have : 1 < q⁻¹ := ENNReal.one_lt_inv.mpr hqt
    have : 1 < p⁻¹ + q⁻¹ := lt_of_lt_of_le this (le_add_self)
    rw [hpq] at this
    exact lt_irrefl 1 this) hg)
  have sP1g := summable_mul_of_memℓp hp hp_top hpq hf (memℓp_opFun hπL₁ (by
    by_contra hlt
    have hqt : q < 1 := lt_of_not_ge hlt
    have : 1 < q⁻¹ := ENNReal.one_lt_inv.mpr hqt
    have : 1 < p⁻¹ + q⁻¹ := lt_of_lt_of_le this (le_add_self)
    rw [hpq] at this
    exact lt_irrefl 1 this) hg)
  have sP2g := summable_mul_of_memℓp hp hp_top hpq hf (memℓp_opFun hπL₂ (by
    by_contra hlt
    have hqt : q < 1 := lt_of_not_ge hlt
    have : 1 < q⁻¹ := ENNReal.one_lt_inv.mpr hqt
    have : 1 < p⁻¹ + q⁻¹ := lt_of_lt_of_le this (le_add_self)
    rw [hpq] at this
    exact lt_irrefl 1 this) hg)
  have hL : (∑' n, treeAdj f n * g n) =
      (∑' n, opFun πL₁ f n * g n) + (∑' n, opFun πL₂ f n * g n) +
      (∑' n, opFun πP₁ f n * g n) + (∑' n, opFun πP₂ f n * g n) := by
    simp only [treeAdj, add_mul]
    rw [Summable.tsum_add ((sL1f.add sL2f).add sP1f) sP2f,
      Summable.tsum_add (sL1f.add sL2f) sP1f, Summable.tsum_add sL1f sL2f]
  have hR : (∑' n, f n * treeAdj g n) =
      (∑' n, f n * opFun πL₁ g n) + (∑' n, f n * opFun πL₂ g n) +
      (∑' n, f n * opFun πP₁ g n) + (∑' n, f n * opFun πP₂ g n) := by
    simp only [treeAdj, mul_add]
    rw [Summable.tsum_add ((sP1g.add sP2g).add sL1g) sL2g,
      Summable.tsum_add (sP1g.add sP2g) sL1g, Summable.tsum_add sP1g sP2g]
  have h3 : (∑' n, opFun πP₁ f n * g n) = ∑' n, f n * opFun πL₁ g n := by
    have h := tsum_L1_eq_P1 g f
    simp_rw [mul_comm (opFun πL₁ g _), mul_comm (g _)] at h
    exact h.symm
  have h4 : (∑' n, opFun πP₂ f n * g n) = ∑' n, f n * opFun πL₂ g n := by
    have h := tsum_L2_eq_P2 g f
    simp_rw [mul_comm (opFun πL₂ g _), mul_comm (g _)] at h
    exact h.symm
  rw [hL, hR, tsum_L1_eq_P1 f g, tsum_L2_eq_P2 f g, h3, h4]
  ring

private def depth : ℕ → ℕ
  | 0 => 0
  | n + 1 => depth (n / 2) + 1

private lemma depth_L1 (n : ℕ) : depth (2 * n + 1) = depth n + 1 := by
  have h1 : 2 * n + 1 = (2 * n) + 1 := rfl
  have hdiv : (2 * n) / 2 = n := by omega
  rw [h1, depth, hdiv]

private lemma depth_L2 (n : ℕ) : depth (2 * n + 2) = depth n + 1 := by
  have h1 : 2 * n + 2 = (2 * n + 1) + 1 := rfl
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [h1, depth, hdiv]

private lemma depth_P (n : ℕ) (hn : 0 < n) : depth n = depth ((n - 1) / 2) + 1 := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ k => simp [depth]

private noncomputable def eigCoeff (d : ℕ) : ℂ :=
  9 * ((3 / 4 : ℂ) * Complex.I) ^ d + 8 * (-(2 / 3 : ℂ) * Complex.I) ^ d

private lemma eigCoeff_zero : eigCoeff 0 = 17 := by
  norm_num [eigCoeff]

private lemma eigCoeff_one_mul_two : 2 * eigCoeff 1 = (Complex.I / 6) * eigCoeff 0 := by
  norm_num [eigCoeff]
  ring

private lemma eigCoeff_step (d : ℕ) :
    eigCoeff d + 2 * eigCoeff (d + 2) = (Complex.I / 6) * eigCoeff (d + 1) := by
  simp only [eigCoeff, pow_succ]
  have hI : Complex.I * Complex.I = -1 := by simp
  calc
    9 * ((3 / 4 : ℂ) * Complex.I) ^ d + 8 * (-(2 / 3 : ℂ) * Complex.I) ^ d +
        2 * (9 * (((3 / 4 : ℂ) * Complex.I) ^ d * ((3 / 4 : ℂ) * Complex.I) *
          ((3 / 4 : ℂ) * Complex.I)) +
          8 * ((-(2 / 3 : ℂ) * Complex.I) ^ d * (-(2 / 3 : ℂ) * Complex.I) *
          (-(2 / 3 : ℂ) * Complex.I)))
      = 9 * ((3 / 4 : ℂ) * Complex.I) ^ d * (1 + 2 * ((3 / 4 : ℂ) ^ 2 * (Complex.I * Complex.I))) +
        8 * (-(2 / 3 : ℂ) * Complex.I) ^ d * (1 + 2 * ((-(2 / 3 : ℂ)) ^ 2 * (Complex.I * Complex.I))) := by
          ring
    _ = 9 * ((3 / 4 : ℂ) * Complex.I) ^ d * ((3 / 4 : ℂ) / 6 * (Complex.I * Complex.I)) +
        8 * (-(2 / 3 : ℂ) * Complex.I) ^ d * ((-(2 / 3 : ℂ)) / 6 * (Complex.I * Complex.I)) := by
          rw [hI]
          norm_num
    _ = (Complex.I / 6) * (9 * (((3 / 4 : ℂ) * Complex.I) ^ d * ((3 / 4 : ℂ) * Complex.I)) +
          8 * ((-(2 / 3 : ℂ) * Complex.I) ^ d * (-(2 / 3 : ℂ) * Complex.I))) := by
          ring

private noncomputable def eigSeq (n : ℕ) : ℂ := eigCoeff (depth n)

private lemma treeAdj_eigSeq (n : ℕ) : treeAdj eigSeq n = (Complex.I / 6) * eigSeq n := by
  cases n with
  | zero =>
    simp only [treeAdj, opFun, πL₁, πL₂, πP₁, πP₂, eigSeq, depth, depth_L1, depth_L2]
    norm_num
    simpa [two_mul] using eigCoeff_one_mul_two
  | succ k =>
    have hdk : depth (k + 1) = depth (k / 2) + 1 := by rw [depth]
    have hL1 : opFun πL₁ eigSeq (k + 1) = eigCoeff (depth (k / 2) + 2) := by
      simp [opFun, πL₁, eigSeq, depth_L1, hdk]
    have hL2 : opFun πL₂ eigSeq (k + 1) = eigCoeff (depth (k / 2) + 2) := by
      simp [opFun, πL₂, eigSeq, depth_L2, hdk]
    have hP : opFun πP₁ eigSeq (k + 1) + opFun πP₂ eigSeq (k + 1) = eigCoeff (depth (k / 2)) := by
      by_cases hodd : (k + 1) % 2 = 1
      · have hmod : (k + 1) % 2 ≠ 0 := by omega
        simp [opFun, πP₁, πP₂, if_pos hodd, if_neg hmod, eigSeq]
      · have hmod : (k + 1) % 2 = 0 := by omega
        simp [opFun, πP₁, πP₂, if_neg hodd, if_pos hmod, eigSeq]
    simp only [treeAdj, hL1, hL2]
    calc
      eigCoeff (depth (k / 2) + 2) + eigCoeff (depth (k / 2) + 2) +
          opFun πP₁ eigSeq (k + 1) + opFun πP₂ eigSeq (k + 1)
        = (opFun πP₁ eigSeq (k + 1) + opFun πP₂ eigSeq (k + 1)) +
            2 * eigCoeff (depth (k / 2) + 2) := by ring
      _ = eigCoeff (depth (k / 2)) + 2 * eigCoeff (depth (k / 2) + 2) := by rw [hP]
      _ = (Complex.I / 6) * eigCoeff (depth (k / 2) + 1) := eigCoeff_step (depth (k / 2))
      _ = (Complex.I / 6) * eigSeq (k + 1) := by rw [← hdk]; rfl

private lemma summable_r_pow_depth (r : ℝ) (hr0 : 0 ≤ r) (hr1 : 2 * r < 1) :
    Summable (fun n : ℕ => r ^ depth n) := by
  have hden : 0 < 1 - 2 * r := sub_pos.mpr hr1
  have hsum_pow : ∀ D : ℕ, ∑ n ∈ Finset.range (2 ^ D - 1), r ^ depth n ≤ (1 - 2 * r)⁻¹ := by
    intro D
    induction D with
    | zero =>
      simp only [pow_zero, Nat.sub_self, Finset.range_zero, Finset.sum_empty]
      exact inv_nonneg.mpr hden.le
    | succ D ih =>
      have h2D : 1 ≤ 2 ^ D := Nat.one_le_two_pow
      have hlen : 2 ^ (D + 1) - 1 = 2 * (2 ^ D - 1) + 1 := by
        rw [pow_succ']
        omega
      have hsplit : ∑ n ∈ Finset.range (2 * (2 ^ D - 1) + 1), r ^ depth n =
          r ^ depth 0 + ∑ m ∈ Finset.range (2 * (2 ^ D - 1)), r ^ depth (m + 1) := by
        rw [Finset.sum_range_succ']
        ring
      have hpair : ∑ m ∈ Finset.range (2 * (2 ^ D - 1)), r ^ depth (m + 1) =
          ∑ k ∈ Finset.range (2 ^ D - 1), (r ^ depth (2 * k + 1) + r ^ depth (2 * k + 2)) := by
        clear ih hlen hsplit
        set M := 2 ^ D - 1
        induction M with
        | zero => simp
        | succ M ihM =>
          have h2M : 2 * (M + 1) = (2 * M + 1) + 1 := by omega
          rw [h2M, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ihM]
          ring
      have hstep : ∑ n ∈ Finset.range (2 ^ (D + 1) - 1), r ^ depth n =
          1 + 2 * r * ∑ k ∈ Finset.range (2 ^ D - 1), r ^ depth k := by
        have hdepth0 : depth 0 = 0 := by simp [depth]
        have hsum_k : ∑ k ∈ Finset.range (2 ^ D - 1),
            (r ^ depth (2 * k + 1) + r ^ depth (2 * k + 2)) =
            2 * r * ∑ k ∈ Finset.range (2 ^ D - 1), r ^ depth k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [depth_L1, depth_L2, pow_succ']
          ring
        rw [hlen, hsplit, hpair, hsum_k, hdepth0, pow_zero]
      rw [hstep]
      have hmul := mul_le_mul_of_nonneg_left ih (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr0)
      have hid : 1 + 2 * r * (1 - 2 * r)⁻¹ = (1 - 2 * r)⁻¹ := by
        field_simp [hden.ne']
        ring
      linarith
  refine summable_of_sum_le (c := (1 - 2 * r)⁻¹) (fun _ => pow_nonneg hr0 _) fun s => ?_
  let D := s.sup id + 1
  have hsub : s ⊆ Finset.range (2 ^ D - 1) := by
    intro n hn
    rw [Finset.mem_range]
    have hn_le : n ≤ s.sup id := Finset.le_sup (f := id) hn
    have hpow_ge : ∀ m : ℕ, m + 1 ≤ 2 ^ m := fun m => by
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ']
        omega
    have h1 := hpow_ge D
    omega
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hr0 _).trans (hsum_pow D)

private lemma memℓp_eigSeq : Memℓp eigSeq 8 := by
  have hp0 : (0 : ℝ) < (8 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp0]
  have hto : (8 : ℝ≥0∞).toReal = (8 : ℕ) := by norm_num
  simp_rw [hto, Real.rpow_natCast]
  have hnorm_le : ∀ n : ℕ, ‖eigSeq n‖ ^ (8 : ℕ) ≤ 17 ^ 8 * ((3 / 4 : ℝ) ^ 8) ^ depth n := by
    intro n
    have h1 : ‖eigSeq n‖ ≤ 17 * (3 / 4 : ℝ) ^ depth n := by
      calc
        ‖eigSeq n‖
          = ‖9 * ((3 / 4 : ℂ) * Complex.I) ^ depth n +
              8 * (-(2 / 3 : ℂ) * Complex.I) ^ depth n‖ := rfl
        _ ≤ ‖9 * ((3 / 4 : ℂ) * Complex.I) ^ depth n‖ +
              ‖8 * (-(2 / 3 : ℂ) * Complex.I) ^ depth n‖ := norm_add_le _ _
        _ = 9 * (3 / 4 : ℝ) ^ depth n + 8 * (2 / 3 : ℝ) ^ depth n := by
              simp [norm_pow, Complex.norm_I]
        _ ≤ 9 * (3 / 4 : ℝ) ^ depth n + 8 * (3 / 4 : ℝ) ^ depth n := by
              linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2 / 3)
                (by norm_num : (2 / 3 : ℝ) ≤ 3 / 4) (depth n)]
        _ = 17 * (3 / 4 : ℝ) ^ depth n := by ring
    calc
      ‖eigSeq n‖ ^ (8 : ℕ) ≤ (17 * (3 / 4 : ℝ) ^ depth n) ^ (8 : ℕ) := by
        gcongr
      _ = 17 ^ 8 * ((3 / 4 : ℝ) ^ 8) ^ depth n := by
        rw [mul_pow, ← pow_mul, mul_comm (depth n) 8, pow_mul]
  have hr_sum : Summable (fun n : ℕ => ((3 / 4 : ℝ) ^ 8) ^ depth n) :=
    summable_r_pow_depth ((3 / 4 : ℝ) ^ 8) (by positivity) (by norm_num)
  exact Summable.of_nonneg_of_le (fun _ => by positivity) hnorm_le (hr_sum.mul_left _)

end OMA.P_mo_273710

open scoped ENNReal

/-- Disproof of MathOverflow 273710 at `p = 8`: the adjacency operator of the infinite
rooted binary tree is real, symmetric, and bounded on every `ℓ^p` (`1 ≤ p ≤ ∞`), yet
`I / 6` is an eigenvalue of its restriction to `ℓ^8`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273710.main) := by
  intro hmain
  have htop_fact : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
  have h8_fact : Fact ((1 : ℝ≥0∞) ≤ 8) := ⟨by norm_num⟩
  let S : lp (fun _ : ℕ => ℂ) ∞ →L[ℂ] lp (fun _ : ℕ => ℂ) ∞ := OMA.P_mo_273710.treeCLM ∞
  have hmem : ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : lp (fun _ : ℕ => ℂ) ∞,
      Memℓp (f : ℕ → ℂ) p → Memℓp (S f : ℕ → ℂ) p := by
    intro p hp f hf
    have hfun : (S f : ℕ → ℂ) = OMA.P_mo_273710.treeAdj f := by
      ext n
      exact OMA.P_mo_273710.treeCLM_apply ∞ f n
    rw [hfun]
    exact OMA.P_mo_273710.memℓp_treeAdj hp hf
  have hbound : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
      ∃ T : lp (fun _ : ℕ => ℂ) p →L[ℂ] lp (fun _ : ℕ => ℂ) p,
        ∀ (f : lp (fun _ : ℕ => ℂ) p) (g : lp (fun _ : ℕ => ℂ) ∞),
          (∀ n, g n = f n) → ∀ n, T f n = S g n := by
    intro p _
    refine ⟨OMA.P_mo_273710.treeCLM p, fun f g hfg n => ?_⟩
    rw [OMA.P_mo_273710.treeCLM_apply p, OMA.P_mo_273710.treeCLM_apply ∞]
    have hfg' : (g : ℕ → ℂ) = (f : ℕ → ℂ) := funext hfg
    rw [hfg']
  have hsym : ∀ p q : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → p⁻¹ + q⁻¹ = 1 →
      ∀ f g : lp (fun _ : ℕ => ℂ) ∞, Memℓp (f : ℕ → ℂ) p → Memℓp (g : ℕ → ℂ) q →
        ∑' n, S f n * g n = ∑' n, f n * S g n := by
    intro p q hp hp_top hpq f g hf hg
    have hS : ∀ x : lp (fun _ : ℕ => ℂ) ∞, ∀ n, S x n = OMA.P_mo_273710.treeAdj x n :=
      fun x n => OMA.P_mo_273710.treeCLM_apply ∞ x n
    simp_rw [hS]
    exact OMA.P_mo_273710.treeAdj_sym hp hp_top hpq hf hg
  have hconj : ∀ f g : lp (fun _ : ℕ => ℂ) ∞, (∀ n, g n = starRingEnd ℂ (f n)) →
      ∀ n, S g n = starRingEnd ℂ (S f n) := by
    intro f g hfg n
    simp only [S, OMA.P_mo_273710.treeCLM_apply ∞, OMA.P_mo_273710.treeAdj]
    have hfg' : (g : ℕ → ℂ) = fun k => starRingEnd ℂ (f k) := funext hfg
    rw [hfg']
    simp only [OMA.P_mo_273710.opFun_conj, map_add]
  let T : lp (fun _ : ℕ => ℂ) 8 →L[ℂ] lp (fun _ : ℕ => ℂ) 8 := OMA.P_mo_273710.treeCLM 8
  have hT_spec : ∀ (f : lp (fun _ : ℕ => ℂ) 8) (g : lp (fun _ : ℕ => ℂ) ∞),
      (∀ n, g n = f n) → ∀ n, T f n = S g n := by
    intro f g hfg n
    rw [OMA.P_mo_273710.treeCLM_apply 8, OMA.P_mo_273710.treeCLM_apply ∞]
    have hfg' : (g : ℕ → ℂ) = (f : ℕ → ℂ) := funext hfg
    rw [hfg']
  let f₀ : lp (fun _ : ℕ => ℂ) 8 := ⟨OMA.P_mo_273710.eigSeq, OMA.P_mo_273710.memℓp_eigSeq⟩
  have hf₀_eig : T f₀ = (Complex.I / 6) • f₀ := by
    ext n
    rw [OMA.P_mo_273710.treeCLM_apply 8]
    exact OMA.P_mo_273710.treeAdj_eigSeq n
  have hmem_spec : Complex.I / 6 ∈ spectrum ℂ T := by
    rw [spectrum.mem_iff]
    intro hunit
    rcases hunit with ⟨u, hu⟩
    have hzero : u.val f₀ = 0 := by
      have hu' : (u.val : lp (fun _ : ℕ => ℂ) 8 →L[ℂ] lp (fun _ : ℕ => ℂ) 8) =
          (Complex.I / 6) • 1 - T := by
        simpa [Algebra.algebraMap_eq_smul_one] using hu
      rw [hu']
      simp [hf₀_eig]
    have hf0 : f₀ = 0 := by
      calc
        f₀ = (u.inv * u.val) f₀ := by simp
        _ = u.inv (u.val f₀) := rfl
        _ = u.inv 0 := by rw [hzero]
        _ = 0 := map_zero _
    have h0 := congrArg (fun x : lp (fun _ : ℕ => ℂ) 8 => x 0) hf0
    change OMA.P_mo_273710.eigSeq 0 = 0 at h0
    have h17 : OMA.P_mo_273710.eigSeq 0 = 17 := by
      have hdepth0 : OMA.P_mo_273710.depth 0 = 0 := by simp [OMA.P_mo_273710.depth]
      simpa [OMA.P_mo_273710.eigSeq, hdepth0] using OMA.P_mo_273710.eigCoeff_zero
    rw [h17] at h0
    norm_num at h0
  have him := hmain S hmem hbound hsym hconj 8 (by norm_num) T hT_spec (Complex.I / 6) hmem_spec
  norm_num at him
