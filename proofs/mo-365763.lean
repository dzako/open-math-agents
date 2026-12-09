import OMAStatements.S_mo_365763
namespace OMA.ODE365763


open MeasureTheory Set
open scoped NNReal

/-- `ℝ^d` with the Euclidean norm. -/
abbrev V (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The `L^∞(S)` norm of `f` (essential supremum for Lebesgue measure on `S`). -/
noncomputable def supNorm {F : Type} [NormedAddCommGroup F] (f : ℝ → F) (S : Set ℝ) : ℝ :=
  (eLpNorm f ⊤ (volume.restrict S)).toReal

/-- The setting of the post: `σ` is Lipschitz with constant `L`, `K` and `b` are in
`L^∞([0,1])`, and `Ẋ(t) = σ (K(t) X(t) + b(t))` for every `t ∈ [0,1]`. -/
def Hyp (d : ℕ) (L : ℝ≥0) (σ : V d → V d) (K : ℝ → V d →L[ℝ] V d) (b X : ℝ → V d) : Prop :=
  LipschitzWith L σ ∧
  MemLp K ⊤ (volume.restrict (Icc 0 1)) ∧ MemLp b ⊤ (volume.restrict (Icc 0 1)) ∧
  ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt X (σ (K t (X t) + b t)) (Icc 0 1) t

/-- The left side: `sup_{s ∈ [0,t]} ‖∫_0^s Ẋ(r) dr + x‖`. -/
noncomputable def lhs {d : ℕ} (X : ℝ → V d) (x : V d) (t : ℝ) : ℝ :=
  sSup ((fun s : ℝ => ‖(∫ r in (0 : ℝ)..s, derivWithin X (Icc 0 1) r) + x‖) '' Icc 0 t)

/-- The right side in the paper:
`sup_{s ∈ [0,t]} L s ‖X‖_{L^∞([0,s])} ‖K‖_{L^∞} + L ‖b‖_{L^∞} + ‖x‖`. -/
noncomputable def rhsPaper {d : ℕ} (L : ℝ≥0) (K : ℝ → V d →L[ℝ] V d) (b X : ℝ → V d)
    (x : V d) (t : ℝ) : ℝ :=
  sSup ((fun s : ℝ => L * s * supNorm X (Icc 0 s) * supNorm K (Icc 0 1)) '' Icc 0 t)
    + L * supNorm b (Icc 0 1) + ‖x‖

/-- The right side the asker expected, with `‖b‖_{L^∞}` also multiplied by `s`:
`sup_{s ∈ [0,t]} (L s ‖X‖_{L^∞([0,s])} ‖K‖_{L^∞} + L s ‖b‖_{L^∞}) + ‖x‖`. -/
noncomputable def rhsSharp {d : ℕ} (L : ℝ≥0) (K : ℝ → V d →L[ℝ] V d) (b X : ℝ → V d)
    (x : V d) (t : ℝ) : ℝ :=
  sSup ((fun s : ℝ => L * s * supNorm X (Icc 0 s) * supNorm K (Icc 0 1)
    + L * s * supNorm b (Icc 0 1)) '' Icc 0 t) + ‖x‖

lemma sn_nonneg {F : Type} [NormedAddCommGroup F] (f : ℝ → F) (S : Set ℝ) :
    0 ≤ supNorm f S := ENNReal.toReal_nonneg
lemma ae_sn {F : Type} [NormedAddCommGroup F] (f : ℝ → F) (S : Set ℝ)
    (hf : MemLp f ⊤ (volume.restrict S)) :
    ∀ᵐ x ∂(volume.restrict S), ‖f x‖ ≤ supNorm f S := by
  simpa only [supNorm, toReal_eLpNorm hf.aestronglyMeasurable] using ae_le_lpNorm_exponent_top hf
lemma sn_mono {F : Type} [NormedAddCommGroup F] (f : ℝ → F) {S T : Set ℝ}
    (hST : S ⊆ T) (hf : MemLp f ⊤ (volume.restrict T)) : supNorm f S ≤ supNorm f T := by
  apply ENNReal.toReal_mono hf.eLpNorm_ne_top
  exact eLpNorm_mono_measure f (Measure.restrict_mono hST le_rfl)
lemma continuous_mem {F : Type} [NormedAddCommGroup F] (f : ℝ → F) (a b : ℝ)
    (hf : ContinuousOn f (Icc a b)) : MemLp f ⊤ (volume.restrict (Icc a b)) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.image_of_continuousOn hf.norm).bddAbove
  apply memLp_top_of_bound (hf.aestronglyMeasurable measurableSet_Icc) C
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hC ⟨x,hx,rfl⟩
lemma X_continuous {d : ℕ} {L : ℝ≥0} {σ : V d → V d} {K : ℝ → V d →L[ℝ] V d}
    {b X : ℝ → V d} (h : Hyp d L σ K b X) : ContinuousOn X (Icc 0 1) := by
  intro t ht
  exact (h.2.2.2 t ht).continuousWithinAt
lemma op_norm {d : ℕ} (T : V d →L[ℝ] V d) (x : V d) : ‖T x‖ ≤ ‖T‖*‖x‖ :=
  ContinuousLinearMap.le_opNorm T x
set_option maxHeartbeats 800000 in
lemma integral_bound {d : ℕ} {L : ℝ≥0} {σ : V d → V d}
    {K : ℝ → V d →L[ℝ] V d} {b X : ℝ → V d} (h : Hyp d L σ K b X)
    (hσ : σ 0 = 0) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ‖∫ r in (0:ℝ)..s, derivWithin X (Icc 0 1) r‖ ≤
      L*s*supNorm X (Icc 0 s)*supNorm K (Icc 0 1) + L*s*supNorm b (Icc 0 1) := by
  have hsub : Icc (0:ℝ) s ⊆ Icc (0:ℝ) 1 := fun _ hr => ⟨hr.1, hr.2.trans hs.2⟩
  have hXmem := continuous_mem X 0 s ((X_continuous h).mono hsub)
  have hKa := (ae_sn K (Icc 0 1) h.2.1).filter_mono
    (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hba := (ae_sn b (Icc 0 1) h.2.2.1).filter_mono
    (ae_mono (Measure.restrict_mono hsub le_rfl))
  let C : ℝ := L*(supNorm K (Icc 0 1)*supNorm X (Icc 0 s)+supNorm b (Icc 0 1))
  have hAE : ∀ᵐ r ∂(volume.restrict (Icc (0:ℝ) s)),
      ‖derivWithin X (Icc 0 1) r‖ ≤ C := by
    filter_upwards [hKa,hba,ae_sn X (Icc 0 s) hXmem,ae_restrict_mem measurableSet_Icc]
      with r hk hb hx hr
    have hrg : r ∈ Icc (0:ℝ) 1 := hsub hr
    have hd : derivWithin X (Icc 0 1) r = σ (K r (X r)+b r) :=
      (h.2.2.2 r hrg).derivWithin (uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1) r hrg)
    have hSig : ‖σ (K r (X r)+b r)‖ ≤ L*‖K r (X r)+b r‖ := by
      simpa only [hσ, dist_zero_right] using h.1.dist_le_mul (K r (X r)+b r) 0
    have hin : ‖K r (X r)+b r‖ ≤
        supNorm K (Icc 0 1)*supNorm X (Icc 0 s)+supNorm b (Icc 0 1) := by
      calc
        _ ≤ ‖K r (X r)‖+‖b r‖ := norm_add_le _ _
        _ ≤ ‖K r‖*‖X r‖+‖b r‖ := add_le_add (op_norm (K r) (X r)) le_rfl
        _ ≤ _ := add_le_add
          (mul_le_mul hk hx (norm_nonneg _) (sn_nonneg K (Icc 0 1))) hb
    rw [hd]
    exact hSig.trans (mul_le_mul_of_nonneg_left hin L.coe_nonneg)
  have hi := norm_setIntegral_le_of_norm_le_const_ae
    (isCompact_Icc.measure_lt_top : volume (Icc (0:ℝ) s) < ⊤) hAE
  calc
    _ = ‖∫ r in Icc (0:ℝ) s, derivWithin X (Icc 0 1) r‖ := by
      rw [intervalIntegral.integral_of_le hs.1, integral_Icc_eq_integral_Ioc]
    _ ≤ C*s := by simpa only [Real.volume_real_Icc_of_le hs.1, sub_zero] using hi
    _ = _ := by dsimp [C]; ring
noncomputable def e : V 1 := EuclideanSpace.single 0 (1:ℝ)
noncomputable def X0 (t : ℝ) : V 1 := t • e
lemma e_norm : ‖e‖ = 1 := by simp [e]
lemma X0_deriv (t : ℝ) : HasDerivAt X0 e t := by
  change HasFDerivAt (ContinuousLinearMap.toSpanSingleton ℝ e)
    (ContinuousLinearMap.toSpanSingleton ℝ e) t
  exact (ContinuousLinearMap.toSpanSingleton ℝ e).hasFDerivAt
lemma derivWithin_X0 (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    derivWithin X0 (Icc 0 1) t = e :=
  (X0_deriv t).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1) t ht)
lemma norm_integral_X0 (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖∫ r in (0:ℝ)..s, derivWithin X0 (Icc 0 1) r‖ = s := by
  have he : EqOn (derivWithin X0 (Icc 0 1)) (fun _ => e) (Set.uIcc (0:ℝ) s) := by
    intro r hr
    rw [uIcc_of_le hs.1] at hr
    exact derivWithin_X0 r ⟨hr.1,hr.2.trans hs.2⟩
  rw [intervalIntegral.integral_congr he]
  simp only [intervalIntegral.integral_const,sub_zero,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg hs.1,e_norm,mul_one]
lemma paper_zero (L : ℝ≥0) : rhsPaper L (fun _ => (0 : V 1 →L[ℝ] V 1))
    (fun _ => (0 : V 1)) X0 0 1 = 0 := by
  have hk : supNorm (fun _ : ℝ => (0 : V 1 →L[ℝ] V 1)) (Icc 0 1) = 0 := by
    unfold supNorm
    have hz := eLpNorm_zero' (α := ℝ) (ε := V 1 →L[ℝ] V 1)
      (p := ⊤) (μ := volume.restrict (Icc (0:ℝ) 1))
    rw [hz]
    rfl
  have hb : supNorm (fun _ : ℝ => (0 : V 1)) (Icc 0 1) = 0 := by
    unfold supNorm
    have hz := eLpNorm_zero' (α := ℝ) (ε := V 1)
      (p := ⊤) (μ := volume.restrict (Icc (0:ℝ) 1))
    rw [hz]
    rfl
  unfold rhsPaper
  erw [hk,hb]
  norm_num
lemma lhs_one : 1 ≤ lhs X0 (0 : V 1) 1 := by
  have hb : BddAbove ((fun s : ℝ => ‖(∫ r in (0:ℝ)..s,
      derivWithin X0 (Icc 0 1) r)+(0 : V 1)‖) '' Icc 0 1) := by
    refine ⟨1, ?_⟩
    rintro y ⟨s,hs,rfl⟩
    simpa only [add_zero,norm_integral_X0 s hs] using hs.2
  unfold lhs
  have ht := le_csSup hb (show ‖(∫ r in (0:ℝ)..1,
    derivWithin X0 (Icc 0 1) r)+(0 : V 1)‖ ∈
      ((fun s : ℝ => ‖(∫ r in (0:ℝ)..s, derivWithin X0 (Icc 0 1) r)+(0 : V 1)‖) '' Icc 0 1)
      from ⟨1,by norm_num,rfl⟩)
  simpa only [add_zero,norm_integral_X0 1 (by norm_num)] using ht
lemma counter (L : ℝ≥0) : ∃ (σ : V 1 → V 1) (K : ℝ → V 1 →L[ℝ] V 1) (b X : ℝ → V 1),
    Hyp 1 L σ K b X ∧ rhsPaper L K b X 0 1 < lhs X 0 1 := by
  refine ⟨fun _ => e,fun _ => 0,fun _ => 0,X0,?_,?_⟩
  · constructor
    · intro u v
      simp
    · refine ⟨?_,?_,?_⟩
      · exact MemLp.zero' (α := ℝ) (ε := V 1 →L[ℝ] V 1) (p := ⊤)
          (μ := volume.restrict (Icc (0:ℝ) 1))
      · exact MemLp.zero' (α := ℝ) (ε := V 1) (p := ⊤)
          (μ := volume.restrict (Icc (0:ℝ) 1))
      · intro t ht
        exact (X0_deriv t).hasDerivWithinAt
  · rw [paper_zero L]
    exact lt_of_lt_of_le (by norm_num : (0:ℝ)<1) lhs_one
lemma first {d : ℕ} {L : ℝ≥0} {σ : V d → V d}
    {K : ℝ → V d →L[ℝ] V d} {b X : ℝ → V d} (h : Hyp d L σ K b X)
    (hσ : σ 0 = 0) (x : V d) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    lhs X x t ≤ rhsSharp L K b X x t ∧ rhsSharp L K b X x t ≤ rhsPaper L K b X x t := by
  let S : Set ℝ := Icc 0 t
  let f : ℝ → ℝ := fun s => L*s*supNorm X (Icc 0 s)*supNorm K (Icc 0 1)
  let g : ℝ → ℝ := fun s => f s+L*s*supNorm b (Icc 0 1)
  let A : ℝ := L*supNorm X (Icc 0 1)*supNorm K (Icc 0 1)
  have hS : S.Nonempty := ⟨0,le_rfl,ht.1⟩
  have hXm : MemLp X ⊤ (volume.restrict (Icc (0:ℝ) 1)) :=
    continuous_mem X 0 1 (X_continuous h)
  have hcoef : ∀ s ∈ S, (L:ℝ)*s ≤ L := by
    intro s hs
    have hs1 : s ≤ 1 := hs.2.trans ht.2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hs1 L.coe_nonneg
  have hF : ∀ s ∈ S, f s ≤ A := by
    intro s hs
    have hsub : Icc (0:ℝ) s ⊆ Icc (0:ℝ) 1 :=
      fun _ hr => ⟨hr.1,hr.2.trans (hs.2.trans ht.2)⟩
    have hXm' := sn_mono X hsub hXm
    have hmul : (L:ℝ)*s*supNorm X (Icc 0 s) ≤ L*supNorm X (Icc 0 1) :=
      mul_le_mul (hcoef s hs) hXm' (sn_nonneg X (Icc 0 s)) L.coe_nonneg
    exact mul_le_mul_of_nonneg_right hmul (sn_nonneg K (Icc 0 1))
  have hB : ∀ s ∈ S, (L:ℝ)*s*supNorm b (Icc 0 1) ≤ L*supNorm b (Icc 0 1) := by
    intro s hs
    exact mul_le_mul_of_nonneg_right (hcoef s hs) (sn_nonneg b (Icc 0 1))
  have hfB : BddAbove (f '' S) := by
    refine ⟨A, ?_⟩
    rintro z ⟨s,hs,rfl⟩
    exact hF s hs
  have hgB : BddAbove (g '' S) := by
    refine ⟨A+L*supNorm b (Icc 0 1), ?_⟩
    rintro z ⟨s,hs,rfl⟩
    exact add_le_add (hF s hs) (hB s hs)
  constructor
  · change sSup ((fun s : ℝ => ‖(∫ r in (0:ℝ)..s,
      derivWithin X (Icc 0 1) r)+x‖) '' S) ≤ sSup (g '' S)+‖x‖
    apply csSup_le (hS.image _)
    rintro z ⟨s,hs,rfl⟩
    have hi := integral_bound h hσ (show s ∈ Icc (0:ℝ) 1 from ⟨hs.1,hs.2.trans ht.2⟩)
    have ha : ‖(∫ r in (0:ℝ)..s, derivWithin X (Icc 0 1) r)+x‖ ≤ g s+‖x‖ :=
      (norm_add_le _ _).trans (add_le_add hi le_rfl)
    exact ha.trans (add_le_add (le_csSup hgB ⟨s,hs,rfl⟩) le_rfl)
  · change sSup (g '' S)+‖x‖ ≤ sSup (f '' S)+L*supNorm b (Icc 0 1)+‖x‖
    have hh : sSup (g '' S) ≤ sSup (f '' S)+L*supNorm b (Icc 0 1) := by
      apply csSup_le (hS.image _)
      rintro z ⟨s,hs,rfl⟩
      exact add_le_add (le_csSup hfB ⟨s,hs,rfl⟩) (hB s hs)
    exact add_le_add hh le_rfl
lemma whole : (∀ (d : ℕ) (L : ℝ≥0) (σ : V d → V d) (K : ℝ → V d →L[ℝ] V d) (b X : ℝ → V d),
      Hyp d L σ K b X → σ 0 = 0 → ∀ (x : V d) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
        lhs X x t ≤ rhsSharp L K b X x t ∧ rhsSharp L K b X x t ≤ rhsPaper L K b X x t) ∧
    (∀ L : ℝ≥0, ∃ (σ : V 1 → V 1) (K : ℝ → V 1 →L[ℝ] V 1) (b X : ℝ → V 1),
      Hyp 1 L σ K b X ∧ rhsPaper L K b X 0 1 < lhs X 0 1) := by
  exact ⟨fun d L σ K b X h hσ x t ht => first h hσ x t ht, counter⟩
end OMA.ODE365763

theorem OMA.solution : type_of% @OMA.S_mo_365763.main := by
  exact OMA.ODE365763.whole
