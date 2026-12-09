import OMAStatements.S_mo_98887
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Kernel.CondDistrib

namespace MO98887

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private theorem comap_comp_measure {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (κ : Kernel B C) (μ : Measure A) (f : A → B) (hf : Measurable f) :
    κ.comap f hf ∘ₘ μ = κ ∘ₘ μ.map f := by
  rw [← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
    Measure.deterministic_comp_eq_map]

theorem liftCoupling {A B I J : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace I] [MeasurableSpace J]
    [StandardBorelSpace A] [StandardBorelSpace B] [StandardBorelSpace I] [StandardBorelSpace J]
    [Nonempty A] [Nonempty B] [Nonempty I] [Nonempty J]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : A → I) (g : B → J) (hf : Measurable f) (hg : Measurable g)
    (ρ : Measure (I × J)) [IsProbabilityMeasure ρ]
    (hfst : ρ.map Prod.fst = μ.map f) (hsnd : ρ.map Prod.snd = ν.map g) :
    ∃ γ : Measure (A × B), IsProbabilityMeasure γ ∧
      γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧ γ.map (Prod.map f g) = ρ := by
  let κ := condDistrib id f μ
  let η := condDistrib id g ν
  let K := (κ.comap Prod.fst measurable_fst) ×ₖ (η.comap Prod.snd measurable_snd)
  let γ := K ∘ₘ ρ
  have hκ : κ.map f =ᵐ[μ.map f] Kernel.id :=
    (condDistrib_comp f (Y := id) (μ := μ) measurable_id.aemeasurable hf).symm.trans
      (condDistrib_self f)
  have hη : η.map g =ᵐ[ν.map g] Kernel.id :=
    (condDistrib_comp g (Y := id) (μ := ν) measurable_id.aemeasurable hg).symm.trans
      (condDistrib_self g)
  refine ⟨γ, inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_comp _ _ measurable_fst, ← Kernel.fst_eq]
    rw [show K.fst = κ.comap Prod.fst measurable_fst from Kernel.fst_prod _ _,
      comap_comp_measure, hfst, condDistrib_comp_map hf.aemeasurable measurable_id.aemeasurable,
      Measure.map_id]
  · rw [Measure.map_comp _ _ measurable_snd, ← Kernel.snd_eq]
    rw [show K.snd = η.comap Prod.snd measurable_snd from Kernel.snd_prod _ _,
      comap_comp_measure, hsnd, condDistrib_comp_map hg.aemeasurable measurable_id.aemeasurable,
      Measure.map_id]
  · have hl := (MeasurePreserving.mk measurable_fst hfst).quasiMeasurePreserving.ae hκ
    have hr := (MeasurePreserving.mk measurable_snd hsnd).quasiMeasurePreserving.ae hη
    rw [Measure.map_comp _ _ (hf.prodMap hg)]
    calc
      (K.map (Prod.map f g)) ∘ₘ ρ = Kernel.id ∘ₘ ρ := by
        apply Measure.comp_congr
        filter_upwards [hl, hr] with z hz hw
        unfold K
        rw [← Kernel.map_prod_map _ _ hf hg, Kernel.prod_apply,
          ← Kernel.comap_map_comm κ measurable_fst hf,
          ← Kernel.comap_map_comm η measurable_snd hg,
          Kernel.comap_apply, Kernel.comap_apply, hz, hw]
        simp [Kernel.id_apply, Measure.dirac_prod_dirac]
      _ = ρ := Measure.id_comp

end MO98887

namespace MO98887

open MeasureTheory OMA.S_mo_98887

noncomputable local instance : MeasurableSpace Path := borel Path

local instance : BorelSpace Path := ⟨rfl⟩

theorem standardBorel_path : StandardBorelSpace Path := by
  let : PolishSpace Path := inferInstance
  infer_instance

noncomputable def samplePath (T : ℝ) (n : ℕ) (f : Path) : Fin n → ℝ :=
  fun i => f ((i.val : ℝ) * T / n)

theorem measurable_samplePath (T : ℝ) (n : ℕ) : Measurable (samplePath T n) := by
  have h : Continuous (samplePath T n) := by
    apply continuous_pi
    intro i
    exact continuous_eval_const ((i.val : ℝ) * T / n)
  exact h.measurable

theorem gridLaw_eq_map (T : ℝ) (n : ℕ) (μ : Measure Path) :
    gridLaw T n μ = μ.map (samplePath T n) := rfl

theorem measurable_pathCost {T : ℝ} (hT : 0 ≤ T) : Measurable (pathCost T) := by
  have hc : Continuous (fun z : (Path × Path) × ℝ => (z.1.1 z.2 - z.1.2 z.2)^2) := by
    fun_prop
  have hm := hc.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Set.Ioc 0 T))
  have he : pathCost T = fun z : Path × Path =>
      ∫ t in Set.Ioc 0 T, (z.1 t - z.2 t)^2 := by
    funext z
    exact intervalIntegral.integral_of_le hT
  rw [he]
  exact hm.measurable

theorem pathCost_nonneg {T : ℝ} (hT : 0 ≤ T) (z : Path × Path) :
    0 ≤ pathCost T z :=
  intervalIntegral.integral_nonneg hT fun _ _ => sq_nonneg _

theorem measurable_constantPath (x b σ : ℝ) :
    Measurable (fun f : Path => (⟨fun t => x + b * t + σ * f t, by fun_prop⟩ : Path)) := by
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Path × ℝ => x + b * p.2 + σ * p.1 p.2)
  fun_prop

theorem liftGridCoupling (T : ℝ) (n : ℕ) (μ ν : Measure Path)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ : Measure ((Fin n → ℝ) × (Fin n → ℝ))) [IsProbabilityMeasure ρ]
    (hfst : ρ.map Prod.fst = gridLaw T n μ) (hsnd : ρ.map Prod.snd = gridLaw T n ν) :
    ∃ γ : Measure (Path × Path), IsProbabilityMeasure γ ∧
      γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
      γ.map (Prod.map (samplePath T n) (samplePath T n)) = ρ := by
  let : StandardBorelSpace Path := standardBorel_path
  exact liftCoupling μ ν _ _ (measurable_samplePath T n) (measurable_samplePath T n)
    ρ hfst hsnd

end MO98887

namespace MO98887

open MeasureTheory OMA.S_mo_98887

noncomputable local instance : MeasurableSpace Path := borel Path

local instance : BorelSpace Path := ⟨rfl⟩

private theorem product_integrable_of_bound {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [SFinite μ] (a b : ℝ)
    (F : A × ℝ → ℝ) (M : ℝ → ℝ) (hF : Measurable F) (hn : ∀ z, 0 ≤ F z)
    (hM : IntegrableOn M (Set.Ioc a b))
    (hf : ∀ t ∈ Set.Ioc a b, Integrable (fun x => F (x,t)) μ)
    (hb : ∀ t ∈ Set.Ioc a b, (∫ x, F (x,t) ∂μ) ≤ M t) :
    Integrable F (μ.prod (volume.restrict (Set.Ioc a b))) := by
  refine (integrable_prod_iff' hF.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact hf t ht
  · have hm := hF.stronglyMeasurable.norm.integral_prod_left' (μ := μ)
    apply Integrable.mono' hM hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    have hpos : 0 ≤ ∫ x, F (x,t) ∂μ := integral_nonneg (fun x => hn (x,t))
    change ‖∫ x, ‖F (x,t)‖ ∂μ‖ ≤ M t
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hn (_,t))]
    rw [abs_of_nonneg hpos]
    exact hb t ht

theorem path_eval_sq_integrable {T C : ℝ} {μ : Measure Path}
    (h : IncrementBound T C μ) (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Integrable (fun f : Path => (f t)^2) μ := by
  have hinc := (h.2 t ht 0 ⟨le_rfl, hT⟩).1
  have hd := (hinc.add h.1).const_mul 2
  apply Integrable.mono' hd
  · exact ((continuous_eval_const t).pow 2).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun f => by
      change ‖(f t)^2‖ ≤ 2 * ((f t - f 0)^2 + (f 0)^2)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f t))]
      nlinarith [sq_nonneg (f t - 2 * f 0)]

theorem path_eval_sq_bound {T C : ℝ} {μ : Measure Path}
    (h : IncrementBound T C μ) (hT : 0 ≤ T) (hC : 0 ≤ C) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    (∫ f : Path, (f t)^2 ∂μ) ≤ 2 * (C*T + ∫ f : Path, (f 0)^2 ∂μ) := by
  obtain ⟨hi, hbound⟩ := h.2 t ht 0 ⟨le_rfl, hT⟩
  have hd := (hi.add h.1).const_mul 2
  calc
    (∫ f : Path, (f t)^2 ∂μ) ≤ ∫ f : Path, 2 * ((f t - f 0)^2 + (f 0)^2) ∂μ := by
      apply integral_mono (path_eval_sq_integrable h hT ht) hd
      intro f
      change (f t)^2 ≤ 2 * ((f t - f 0)^2 + (f 0)^2)
      nlinarith [sq_nonneg (f t - 2 * f 0)]
    _ = 2 * ((∫ f : Path, (f t - f 0)^2 ∂μ) + ∫ f : Path, (f 0)^2 ∂μ) := by
      rw [integral_const_mul, integral_add hi h.1]
    _ ≤ _ := by
      rw [sub_zero, abs_of_nonneg ht.1] at hbound
      gcongr
      exact hbound.trans (mul_le_mul_of_nonneg_left ht.2 hC)

theorem path_eval_time_integrable {T C : ℝ} {μ : Measure Path} [IsProbabilityMeasure μ]
    (h : IncrementBound T C μ) (hT : 0 ≤ T) (hC : 0 ≤ C) :
    Integrable (fun z : Path × ℝ => (z.1 z.2)^2)
      (μ.prod (volume.restrict (Set.Ioc 0 T))) := by
  let M := fun _ : ℝ => 2 * (C*T + ∫ f : Path, (f 0)^2 ∂μ)
  have hc : Continuous (fun z : Path × ℝ => (z.1 z.2)^2) := by fun_prop
  refine product_integrable_of_bound μ 0 T _ M hc.measurable (fun _ => sq_nonneg _)
    continuous_const.integrableOn_Ioc (fun t ht => ?_) (fun t ht => ?_)
  · exact path_eval_sq_integrable h hT ⟨ht.1.le, ht.2⟩
  · exact path_eval_sq_bound h hT hC ⟨ht.1.le, ht.2⟩

theorem path_cost_integral_prod {T C D : ℝ} {μ ν : Measure Path}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IncrementBound T C μ) (hν : IncrementBound T D ν)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (γ : Measure (Path × Path))
    (hfst : γ.map Prod.fst = μ) (hsnd : γ.map Prod.snd = ν) :
    let ω := volume.restrict (Set.Ioc 0 T)
    let F (z : (Path × Path) × ℝ) := (z.1.1 z.2 - z.1.2 z.2)^2
    Integrable F (γ.prod ω) ∧ Integrable (pathCost T) γ ∧
      (∫ z, pathCost T z ∂γ) = ∫ z, F z ∂γ.prod ω := by
  intro ω F
  have : IsProbabilityMeasure γ := by
    constructor
    have hg := congrArg (fun m : Measure Path => m Set.univ) hfst
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
      measure_univ] using hg
  have hleft : Integrable (fun z : (Path × Path) × ℝ => (z.1.1 z.2)^2) (γ.prod ω) := by
    let map := Prod.map (Prod.fst : Path × Path → Path) (id : ℝ → ℝ)
    have hm : Measurable map := measurable_fst.prodMap measurable_id
    have he : (γ.prod ω).map map = μ.prod ω := by
      rw [← Measure.map_prod_map γ ω measurable_fst measurable_id, hfst, Measure.map_id]
    have hi : Integrable (fun z : Path × ℝ => (z.1 z.2)^2) ((γ.prod ω).map map) := by
      rw [he]
      exact path_eval_time_integrable hμ hT hC
    exact hi.comp_measurable hm
  have hright : Integrable (fun z : (Path × Path) × ℝ => (z.1.2 z.2)^2) (γ.prod ω) := by
    let map := Prod.map (Prod.snd : Path × Path → Path) (id : ℝ → ℝ)
    have hm : Measurable map := measurable_snd.prodMap measurable_id
    have he : (γ.prod ω).map map = ν.prod ω := by
      rw [← Measure.map_prod_map γ ω measurable_snd measurable_id, hsnd, Measure.map_id]
    have hi : Integrable (fun z : Path × ℝ => (z.1 z.2)^2) ((γ.prod ω).map map) := by
      rw [he]
      exact path_eval_time_integrable hν hT hD
    exact hi.comp_measurable hm
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hI : Integrable F (γ.prod ω) := by
    apply Integrable.mono' ((hleft.add hright).const_mul 2) hF.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by
      change ‖(z.1.1 z.2 - z.1.2 z.2)^2‖ ≤ 2 * ((z.1.1 z.2)^2 + (z.1.2 z.2)^2)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (z.1.1 z.2 + z.1.2 z.2)]
  have he : (pathCost T) = fun z => ∫ t, F (z,t) ∂ω := by
    funext z
    exact intervalIntegral.integral_of_le hT
  rw [he]
  exact ⟨hI, hI.integral_prod_left, (integral_prod F hI).symm⟩

theorem cell_error {T C a b : ℝ} {μ : Measure Path} [IsProbabilityMeasure μ]
    (h : IncrementBound T C μ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    let F := fun z : Path × ℝ => (z.1 z.2 - z.1 a)^2
    let ω := volume.restrict (Set.Ioc a b)
    Integrable F (μ.prod ω) ∧ (∫ z, F z ∂μ.prod ω) ≤ C * (b-a)^2 / 2 := by
  intro F ω
  let M := fun t => C * (t-a)
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hm : Continuous M := by dsimp [M]; fun_prop
  have hM : Integrable M ω := hm.integrableOn_Ioc
  have hi (t : ℝ) (ht : t ∈ Set.Ioc a b) :
      Integrable (fun f => F (f,t)) μ ∧ (∫ f, F (f,t) ∂μ) ≤ M t := by
    have hh := h.2 t ⟨ha.trans ht.1.le, ht.2.trans hb⟩ a ⟨ha, hab.trans hb⟩
    simpa only [F, M, abs_of_nonneg (sub_nonneg.mpr ht.1.le)] using hh
  have hI : Integrable F (μ.prod ω) :=
    product_integrable_of_bound μ a b F M hc.measurable (fun _ => sq_nonneg _) hM
      (fun t ht => (hi t ht).1) (fun t ht => (hi t ht).2)
  refine ⟨hI, ?_⟩
  rw [integral_prod_symm F hI]
  calc
    (∫ t, ∫ f, F (f,t) ∂μ ∂ω) ≤ ∫ t, M t ∂ω := by
      apply integral_mono_ae (hI.integral_prod_right) hM
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      exact (hi t ht).2
    _ = _ := by
      change (∫ t in Set.Ioc a b, C * (t-a)) = _
      rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (f := fun t : ℝ => t) (g := fun _ => a)
          (continuous_id.intervalIntegrable a b) (continuous_const.intervalIntegrable a b),
        integral_id, intervalIntegral.integral_const]
      ring

noncomputable def gridTime (T : ℝ) (n i : ℕ) : ℝ := (i : ℝ) * T / n

theorem grid_error {T C : ℝ} {μ : Measure Path} [IsProbabilityMeasure μ]
    (h : IncrementBound T C μ) (hT : 0 ≤ T) {n : ℕ} (hn : 0 < n) :
    let a := gridTime T n
    let F (i : Fin n) (z : Path × ℝ) := (z.1 z.2 - z.1 (a i))^2
    let ω (i : Fin n) := volume.restrict (Set.Ioc (a i) (a (i.val+1)))
    (∀ i, Integrable (F i) (μ.prod (ω i))) ∧
      (∑ i, ∫ z, F i z ∂μ.prod (ω i)) ≤ C*T^2/(2*(n : ℝ)) := by
  intro a F ω
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha (i : Fin n) : 0 ≤ a i := by
    change 0 ≤ (i.val : ℝ) * T / n
    positivity
  have hstep (i : Fin n) : a (i.val+1) - a i = T/n := by
    simp only [a, gridTime, Nat.cast_add, Nat.cast_one, add_mul, add_div]
    ring
  have hab (i : Fin n) : a i ≤ a (i.val+1) := by
    apply sub_nonneg.mp
    rw [hstep]
    positivity
  have hb (i : Fin n) : a (i.val+1) ≤ T := by
    change ((i.val+1 : ℕ) : ℝ) * T / n ≤ T
    rw [div_le_iff₀ hn']
    have hi : ((i.val+1 : ℕ) : ℝ) ≤ n := by exact_mod_cast i.isLt
    simpa only [mul_comm T (n : ℝ)] using mul_le_mul_of_nonneg_right hi hT
  have hh (i : Fin n) : Integrable (F i) (μ.prod (ω i)) ∧
      (∫ z, F i z ∂μ.prod (ω i)) ≤ C * (T/n)^2 / 2 := by
    simpa only [hstep i] using cell_error h (ha i) (hab i) (hb i)
  refine ⟨fun i => (hh i).1, ?_⟩
  calc
    (∑ i, ∫ z, F i z ∂μ.prod (ω i)) ≤ ∑ _ : Fin n, C * (T/n)^2 / 2 :=
      Finset.sum_le_sum fun i _ => (hh i).2
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

end MO98887

namespace MO98887

open MeasureTheory
open scoped ENNReal InnerProductSpace

private theorem norm_toLp_two {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {f : A → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ = Real.sqrt (∫ x, (f x)^2 ∂μ) := by
  have he : ‖hf.toLp f‖^2 = ∫ x, (f x)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [← he, Real.sqrt_sq (norm_nonneg _)]

/-- The norm on finitely many time cells, each with its own restricted measure. -/
noncomputable def cellNorm {I A : Type*} [Fintype I] [MeasurableSpace A]
    (μ : I → Measure A) (f : I → A → ℝ) : ℝ :=
  Real.sqrt (∑ i, ∫ x, (f i x)^2 ∂μ i)

theorem cellNorm_compare {I A : Type*} [Fintype I] [MeasurableSpace A]
    (μ : I → Measure A) (f g u v : I → A → ℝ)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hu : ∀ i, Measurable (u i)) (hv : ∀ i, Measurable (v i))
    (hf₂ : ∀ i, Integrable (fun x => (f i x)^2) (μ i))
    (hg₂ : ∀ i, Integrable (fun x => (g i x)^2) (μ i))
    (hu₂ : ∀ i, Integrable (fun x => (u i x)^2) (μ i))
    (hv₂ : ∀ i, Integrable (fun x => (v i x)^2) (μ i))
    (he : ∀ i x, f i x - g i x = u i x - v i x) :
    |cellNorm μ f - cellNorm μ g| ≤ cellNorm μ u + cellNorm μ v := by
  let : MeasurableSpace I := ⊤
  have : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  let tag (i : I) (x : A) := (i,x)
  let ω : Measure (I × A) := ∑ i, (μ i).map (tag i)
  let F (a : I → A → ℝ) (z : I × A) := a z.1 z.2
  have htag (i : I) : Measurable (tag i) := measurable_const.prodMk measurable_id
  have hF (a : I → A → ℝ) (ha : ∀ i, Measurable (a i)) : Measurable (F a) :=
    measurable_from_prod_countable_right ha
  have hsq (a : I → A → ℝ) (ha : ∀ i, Measurable (a i))
      (ha₂ : ∀ i, Integrable (fun x => (a i x)^2) (μ i)) (i : I) :
      Integrable (fun z => (F a z)^2) ((μ i).map (tag i)) :=
    (integrable_map_measure ((hF a ha).pow_const 2).aestronglyMeasurable
      (htag i).aemeasurable).mpr (ha₂ i)
  have hmem (a : I → A → ℝ) (ha : ∀ i, Measurable (a i))
      (ha₂ : ∀ i, Integrable (fun x => (a i x)^2) (μ i)) : MemLp (F a) 2 ω :=
    (memLp_two_iff_integrable_sq (hF a ha).aestronglyMeasurable).mpr
      (integrable_finsetSum_measure.mpr fun i _ => hsq a ha ha₂ i)
  have hnorm (a : I → A → ℝ) (ha : ∀ i, Measurable (a i))
      (ha₂ : ∀ i, Integrable (fun x => (a i x)^2) (μ i)) :
      ‖(hmem a ha ha₂).toLp (F a)‖ = cellNorm μ a := by
    rw [norm_toLp_two, cellNorm, integral_finsetSum_measure (fun i _ => hsq a ha ha₂ i)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_map (htag i).aemeasurable ((hF a ha).pow_const 2).aestronglyMeasurable]
  let a := (hmem f hf hf₂).toLp (F f)
  let b := (hmem g hg hg₂).toLp (F g)
  let c := (hmem u hu hu₂).toLp (F u)
  let d := (hmem v hv hv₂).toLp (F v)
  have hab : a - b = c - d := by
    unfold a b c d
    rw [← MemLp.toLp_sub, ← MemLp.toLp_sub]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall fun z => he z.1 z.2
  rw [← hnorm f hf hf₂, ← hnorm g hg hg₂, ← hnorm u hu hu₂, ← hnorm v hv hv₂]
  change |‖a‖ - ‖b‖| ≤ ‖c‖ + ‖d‖
  exact (abs_norm_sub_norm_le a b).trans (hab ▸ norm_sub_le c d)

end MO98887

namespace MO98887

open MeasureTheory OMA.S_mo_98887
open scoped ENNReal

noncomputable local instance : MeasurableSpace Path := borel Path

local instance : BorelSpace Path := ⟨rfl⟩

private noncomputable def gridCell (T : ℝ) (n i : ℕ) : Measure ℝ :=
  volume.restrict (Set.Ioc (gridTime T n i) (gridTime T n (i+1)))

private theorem gridTime_mono {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    Monotone (gridTime T n) := by
  intro i j hij
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hT) (Nat.cast_nonneg n)

private theorem gridTime_mem {T : ℝ} (hT : 0 ≤ T) {n : ℕ} (hn : 0 < n)
    {i : ℕ} (hi : i ≤ n) : gridTime T n i ∈ Set.Icc 0 T := by
  have hz : gridTime T n 0 = 0 := by simp [gridTime]
  have he : gridTime T n n = T := by
    unfold gridTime
    field_simp
  exact ⟨by simpa only [hz] using gridTime_mono hT n (Nat.zero_le i),
    by simpa only [he] using gridTime_mono hT n hi⟩

private theorem gridCell_mass {T : ℝ} (hT : 0 ≤ T) {n : ℕ} (i : ℕ) :
    (gridCell T n i).real Set.univ = T/n := by
  have ht : gridTime T n (i+1) - gridTime T n i = T/n := by
    simp only [gridTime, Nat.cast_add, Nat.cast_one, add_mul, add_div]
    ring
  simp [gridCell, Measure.real, Real.volume_Ioc, ht, div_nonneg hT (Nat.cast_nonneg n)]

private theorem sum_gridCell_integral {T : ℝ} (hT : 0 ≤ T) {n : ℕ} (hn : 0 < n)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∑ i : Fin n, ∫ t, f t ∂gridCell T n i) = ∫ t in (0 : ℝ)..T, f t := by
  have hj (i : ℕ) : gridTime T n i ≤ gridTime T n (i+1) :=
    gridTime_mono hT n (Nat.le_succ i)
  have he : gridTime T n n = T := by
    unfold gridTime
    field_simp
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := gridTime T n) (n := n) (μ := volume)
    (fun k _ => hf.intervalIntegrable (gridTime T n k) (gridTime T n (k+1)))
  simp only [intervalIntegral.integral_of_le (hj _)] at hsum
  rw [← Fin.sum_univ_eq_sum_range] at hsum
  simpa only [gridCell, he, show gridTime T n 0 = 0 by simp [gridTime],
    ← intervalIntegral.integral_of_le hT] using hsum

private theorem marginal_time_map {a b : ℝ}
    (γ : Measure (Path × Path)) [SFinite γ] (μ : Measure Path) (p : Path × Path → Path)
    (hp : Measurable p) (hmap : γ.map p = μ) :
    (γ.prod (volume.restrict (Set.Ioc a b))).map (Prod.map p id) =
      μ.prod (volume.restrict (Set.Ioc a b)) := by
  rw [← Measure.map_prod_map _ _ hp measurable_id, hmap, Measure.map_id]

private theorem integrable_sq_sub {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {f g : A → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₂ : Integrable (fun x => (f x)^2) μ) (hg₂ : Integrable (fun x => (g x)^2) μ) :
    Integrable (fun x => (f x - g x)^2) μ :=
  ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hf₂).sub
    ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hg₂) |>.integrable_sq

theorem coupling_cost_comparison {T C D : ℝ} {μ ν : Measure Path}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IncrementBound T C μ) (hν : IncrementBound T D ν)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hD : 0 ≤ D) {n : ℕ} (hn : 0 < n)
    (γ : Measure (Path × Path)) [IsProbabilityMeasure γ]
    (hfst : γ.map Prod.fst = μ) (hsnd : γ.map Prod.snd = ν) :
    let G := fun z : Path × Path => gridCost T n (samplePath T n z.1, samplePath T n z.2)
    Integrable G γ ∧
      |Real.sqrt (∫ z, pathCost T z ∂γ) - Real.sqrt (∫ z, G z ∂γ)| ≤
        (Real.sqrt C + Real.sqrt D) * T / Real.sqrt (2*(n : ℝ)) := by
  intro G
  let a := gridTime T n
  let ω (i : Fin n) := gridCell T n i
  let F : Fin n → (Path × Path) × ℝ → ℝ := fun _ z => z.1.1 z.2 - z.1.2 z.2
  let H : Fin n → (Path × Path) × ℝ → ℝ := fun i z => z.1.1 (a i) - z.1.2 (a i)
  let U : Fin n → (Path × Path) × ℝ → ℝ := fun i z => z.1.1 z.2 - z.1.1 (a i)
  let V : Fin n → (Path × Path) × ℝ → ℝ := fun i z => z.1.2 z.2 - z.1.2 (a i)
  let W (i : Fin n) := γ.prod (ω i)
  have hcF (i : Fin n) : Continuous (F i) := by dsimp [F]; fun_prop
  have hcH (i : Fin n) : Continuous (H i) := by dsimp [H]; fun_prop
  have hcU (i : Fin n) : Continuous (U i) := by dsimp [U]; fun_prop
  have hcV (i : Fin n) : Continuous (V i) := by dsimp [V]; fun_prop
  have hF (i : Fin n) : Integrable (fun z => (F i z)^2) (W i) := by
    refine (path_cost_integral_prod hμ hν hT hC hD γ hfst hsnd).1.mono_measure ?_
    apply Measure.prod_mono le_rfl
    apply Measure.restrict_mono
    · exact Set.Ioc_subset_Ioc
        (gridTime_mem hT hn i.isLt.le).1
        (gridTime_mem hT hn (Nat.succ_le_of_lt i.isLt)).2
    · exact le_rfl
  have eval_map (η : Measure Path) (p : Path × Path → Path) (hp : Measurable p)
      (hm : γ.map p = η) {t : ℝ} (hi : Integrable (fun f : Path => (f t)^2) η) :
      Integrable (fun z => ((p z) t)^2) γ :=
    (hm.symm ▸ hi).comp_measurable hp
  have hsample (i : Fin n) : Integrable (fun z : Path × Path =>
      (z.1 (a i) - z.2 (a i))^2) γ := by
    have ht := gridTime_mem hT hn i.isLt.le
    apply integrable_sq_sub
    · exact (continuous_eval_const (a i)).measurable.comp measurable_fst
    · exact (continuous_eval_const (a i)).measurable.comp measurable_snd
    · exact eval_map μ Prod.fst measurable_fst hfst (path_eval_sq_integrable hμ hT ht)
    · exact eval_map ν Prod.snd measurable_snd hsnd (path_eval_sq_integrable hν hT ht)
  have hH (i : Fin n) : Integrable (fun z => (H i z)^2) (W i) := by
    have : IsFiniteMeasure (ω i) := by
      unfold ω gridCell
      infer_instance
    exact (hsample i).comp_fst (ω i)
  have hG : Integrable G γ := by
    exact (integrable_finsetSum _ (fun i _ => hsample i)).const_mul (T/n)
  refine ⟨hG, ?_⟩
  have hU (i : Fin n) : Integrable (fun z => (U i z)^2) (W i) := by
    let P := Prod.map (Prod.fst : Path × Path → Path) (id : ℝ → ℝ)
    have hmap : (W i).map P = μ.prod (ω i) := marginal_time_map γ μ _ measurable_fst hfst
    have hi : Integrable (fun z : Path × ℝ => (z.1 z.2 - z.1 (a i))^2) ((W i).map P) := by
      rw [hmap]
      exact (grid_error hμ hT hn).1 i
    exact hi.comp_measurable (measurable_fst.prodMap measurable_id)
  have hV (i : Fin n) : Integrable (fun z => (V i z)^2) (W i) := by
    let P := Prod.map (Prod.snd : Path × Path → Path) (id : ℝ → ℝ)
    have hmap : (W i).map P = ν.prod (ω i) := marginal_time_map γ ν _ measurable_snd hsnd
    have hi : Integrable (fun z : Path × ℝ => (z.1 z.2 - z.1 (a i))^2) ((W i).map P) := by
      rw [hmap]
      exact (grid_error hν hT hn).1 i
    exact hi.comp_measurable (measurable_snd.prodMap measurable_id)
  have hcmp := cellNorm_compare W F H U V (fun i => (hcF i).measurable)
    (fun i => (hcH i).measurable) (fun i => (hcU i).measurable) (fun i => (hcV i).measurable)
    hF hH hU hV (by intro i z; dsimp [F,H,U,V]; ring)
  have hfub (J : Fin n → (Path × Path) × ℝ → ℝ)
      (hJ : ∀ i, Integrable (fun z => (J i z)^2) (W i)) (i : Fin n) :
      (∫ z, (J i z)^2 ∂W i) = ∫ z, ∫ t, (J i (z,t))^2 ∂ω i ∂γ := by
    have : SFinite (ω i) := by unfold ω gridCell; infer_instance
    exact integral_prod _ (hJ i)
  have hFn : cellNorm W F = Real.sqrt (∫ z, pathCost T z ∂γ) := by
    unfold cellNorm
    congr 1
    simp_rw [hfub F hF]
    rw [← integral_finsetSum]
    · apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z =>
        sum_gridCell_integral hT hn
          (f := fun t => (z.1 t - z.2 t)^2) (by fun_prop)
    · intro i _
      have : SFinite (ω i) := by unfold ω gridCell; infer_instance
      exact (hF i).integral_prod_left
  have hHn : cellNorm W H = Real.sqrt (∫ z, G z ∂γ) := by
    unfold cellNorm
    congr 1
    simp_rw [hfub H hH]
    have hcell (i : Fin n) (z : Path × Path) :
        (∫ t, (H i (z,t))^2 ∂ω i) = (T/n) * (z.1 (a i) - z.2 (a i))^2 := by
      change (∫ _t, (z.1 (a i) - z.2 (a i))^2 ∂ω i) = _
      rw [integral_const, smul_eq_mul, gridCell_mass hT]
    simp_rw [hcell, integral_const_mul, ← Finset.mul_sum]
    rw [← integral_finsetSum _ (fun i _ => hsample i), ← integral_const_mul]
    rfl
  have hUn : cellNorm W U ≤ Real.sqrt (C*T^2/(2*(n : ℝ))) := by
    apply Real.sqrt_le_sqrt
    have hh := (grid_error hμ hT hn).2
    refine le_trans (le_of_eq ?_) hh
    apply Finset.sum_congr rfl
    intro i _
    rw [← marginal_time_map γ μ _ measurable_fst hfst, integral_map
      (measurable_fst.prodMap measurable_id).aemeasurable]
    · rfl
    · exact (by fun_prop : Continuous
        (fun z : Path × ℝ => (z.1 z.2 - z.1 (a i))^2)).aestronglyMeasurable
  have hVn : cellNorm W V ≤ Real.sqrt (D*T^2/(2*(n : ℝ))) := by
    apply Real.sqrt_le_sqrt
    have hh := (grid_error hν hT hn).2
    refine le_trans (le_of_eq ?_) hh
    apply Finset.sum_congr rfl
    intro i _
    rw [← marginal_time_map γ ν _ measurable_snd hsnd, integral_map
      (measurable_snd.prodMap measurable_id).aemeasurable]
    · rfl
    · exact (by fun_prop : Continuous
        (fun z : Path × ℝ => (z.1 z.2 - z.1 (a i))^2)).aestronglyMeasurable
  rw [hFn, hHn] at hcmp
  refine hcmp.trans ((add_le_add hUn hVn).trans_eq ?_)
  rw [Real.sqrt_div (by positivity : 0 ≤ C*T^2), Real.sqrt_div (by positivity : 0 ≤ D*T^2),
    Real.sqrt_mul hC, Real.sqrt_mul hD, Real.sqrt_sq hT, ← add_div, ← add_mul]

end MO98887

namespace MO98887

open MeasureTheory OMA.S_mo_98887

noncomputable local instance : MeasurableSpace Path := borel Path

local instance : BorelSpace Path := ⟨rfl⟩

def couplingCosts {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    (cost : X × X → ℝ) : Set ℝ :=
  {c | ∃ γ : Measure (X × X), IsProbabilityMeasure γ ∧
    γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
    Integrable cost γ ∧ c = ∫ z, cost z ∂γ}

theorem couplingCosts_nonneg {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {cost : X × X → ℝ} (h : ∀ z, 0 ≤ cost z) {c : ℝ} (hc : c ∈ couplingCosts μ ν cost) :
    0 ≤ c := by
  obtain ⟨γ, _, _, _, _, rfl⟩ := hc
  exact integral_nonneg h

private theorem le_sqrt_sInf_add {A : Set ℝ} (hne : A.Nonempty)
    (hn : ∀ r ∈ A, 0 ≤ r) {x δ : ℝ} (h : ∀ r ∈ A, x ≤ Real.sqrt r + δ) :
    x ≤ Real.sqrt (sInf A) + δ := by
  by_cases hx : x ≤ δ
  · linarith [Real.sqrt_nonneg (sInf A)]
  have hp : 0 ≤ x - δ := by linarith
  have hh : (x-δ)^2 ≤ sInf A := by
    apply le_csInf hne
    intro r hr
    calc
      (x-δ)^2 ≤ (Real.sqrt r)^2 := by
        have := h r hr
        exact pow_le_pow_left₀ hp (by linarith) 2
      _ = r := Real.sq_sqrt (hn r hr)
  have := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_sq hp] at this
  linarith

theorem grid_transport_error {T C D : ℝ} (μ ν : Measure Path)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hT : 0 < T) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hμ : IncrementBound T C μ) (hν : IncrementBound T D ν)
    (n : ℕ) (hn : 0 < n) :
    |transport μ ν (pathCost T) -
      transport (gridLaw T n μ) (gridLaw T n ν) (gridCost T n)| ≤
        (Real.sqrt C + Real.sqrt D) * T / Real.sqrt (2*(n : ℝ)) := by
  let A := couplingCosts μ ν (pathCost T)
  let B := couplingCosts (gridLaw T n μ) (gridLaw T n ν) (gridCost T n)
  let ε := (Real.sqrt C + Real.sqrt D) * T / Real.sqrt (2*(n : ℝ))
  let p := Prod.map (samplePath T n) (samplePath T n)
  have hp : Measurable p := (measurable_samplePath T n).prodMap (measurable_samplePath T n)
  have hc : Continuous (gridCost T n) := by unfold gridCost; fun_prop
  have hA (r : ℝ) (hr : r ∈ A) : 0 ≤ r := couplingCosts_nonneg (pathCost_nonneg hT.le) hr
  have hB (r : ℝ) (hr : r ∈ B) : 0 ≤ r := by
    apply couplingCosts_nonneg _ hr
    intro z
    unfold gridCost
    positivity
  have hnA : A.Nonempty := by
    have hl : (μ.prod ν).map Prod.fst = μ := by simp
    have hr : (μ.prod ν).map Prod.snd = ν := by simp
    exact ⟨_, μ.prod ν, inferInstance, hl, hr,
      (path_cost_integral_prod hμ hν hT.le hC hD _ hl hr).2.1, rfl⟩
  have transfer (γ : Measure (Path × Path)) [IsProbabilityMeasure γ]
      (hl : γ.map Prod.fst = μ) (hr : γ.map Prod.snd = ν) :
      (∫ z, gridCost T n z ∂γ.map p) ∈ B ∧
      |Real.sqrt (∫ z, pathCost T z ∂γ) -
        Real.sqrt (∫ z, gridCost T n z ∂γ.map p)| ≤ ε := by
    obtain ⟨hi, hcmp⟩ := coupling_cost_comparison hμ hν hT.le hC hD hn γ hl hr
    have : IsProbabilityMeasure (γ.map p) := Measure.isProbabilityMeasure_map hp.aemeasurable
    have hfst : (γ.map p).map Prod.fst = gridLaw T n μ := by
      rw [Measure.map_map measurable_fst hp, gridLaw_eq_map, ← hl,
        Measure.map_map (measurable_samplePath T n) measurable_fst]
      rfl
    have hsnd : (γ.map p).map Prod.snd = gridLaw T n ν := by
      rw [Measure.map_map measurable_snd hp, gridLaw_eq_map, ← hr,
        Measure.map_map (measurable_samplePath T n) measurable_snd]
      rfl
    refine ⟨⟨_, inferInstance, hfst, hsnd,
      (integrable_map_measure hc.aestronglyMeasurable hp.aemeasurable).mpr hi, rfl⟩, ?_⟩
    rw [integral_map hp.aemeasurable hc.aestronglyMeasurable]
    exact hcmp
  have hnB : B.Nonempty := by
    obtain ⟨_, γ, hγ, hl, hr, _, _⟩ := hnA
    exact ⟨_, (transfer γ hl hr).1⟩
  change |Real.sqrt (sInf A) - Real.sqrt (sInf B)| ≤ ε
  rw [abs_sub_le_iff]
  constructor
  · apply sub_le_iff_le_add.mpr
    rw [add_comm ε]
    apply le_sqrt_sInf_add hnB hB
    intro r hr
    obtain ⟨ρ, hρ, hl, hh, _, rfl⟩ := hr
    obtain ⟨γ, hγ, hleft, hright, hgrid⟩ := liftGridCoupling T n μ ν ρ hl hh
    have ha : (∫ z, pathCost T z ∂γ) ∈ A :=
      ⟨γ, hγ, hleft, hright, (path_cost_integral_prod hμ hν hT.le hC hD γ hleft hright).2.1, rfl⟩
    have hc' := (transfer γ hleft hright).2
    change γ.map p = ρ at hgrid
    rw [hgrid] at hc'
    exact (Real.sqrt_le_sqrt (csInf_le ⟨0, hA⟩ ha)).trans
      (by linarith [(abs_sub_le_iff.mp hc').1])
  · apply sub_le_iff_le_add.mpr
    rw [add_comm ε]
    apply le_sqrt_sInf_add hnA hA
    intro r hr
    obtain ⟨γ, hγ, hl, hh, _, rfl⟩ := hr
    obtain ⟨hb, hc'⟩ := transfer γ hl hh
    exact (Real.sqrt_le_sqrt (csInf_le ⟨0, hB⟩ hb)).trans
      (by linarith [(abs_sub_le_iff.mp hc').2])

end MO98887

namespace MO98887

open MeasureTheory OMA.S_mo_98887
open scoped ENNReal

noncomputable local instance : MeasurableSpace Path := borel Path

local instance : BorelSpace Path := ⟨rfl⟩

private theorem shifted_sq {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {f : A → ℝ} (hf : MemLp f 2 μ)
    (hz : ∫ a, f a ∂μ = 0) (m : ℝ) :
    Integrable (fun a => (m + f a)^2) μ ∧
      (∫ a, (m + f a)^2 ∂μ) = m^2 + ∫ a, (f a)^2 ∂μ := by
  have h₁ := hf.integrable (by norm_num)
  have h₂ := hf.integrable_sq
  have he : (fun a => (m + f a)^2) = fun a => m^2 + 2*m*f a + (f a)^2 := by
    funext a
    ring
  rw [he]
  have hl : Integrable (fun a => m^2 + 2*m*f a) μ :=
    (integrable_const _).add (h₁.const_mul _)
  have hc : Integrable (fun a => (2*m)*f a) μ := h₁.const_mul _
  refine ⟨hl.add h₂, ?_⟩
  rw [integral_add hl h₂, integral_add (f := fun _ => m^2) (integrable_const _) hc,
    integral_const_mul, hz]
  simp

private theorem centered_difference_bounds {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {u v : A → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (hu₀ : ∫ z, u z ∂μ = 0) (hv₀ : ∫ z, v z ∂μ = 0)
    {t σ τ : ℝ} (ht : 0 ≤ t) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (hu₂ : (∫ z, (u z)^2 ∂μ) = σ^2*t) (hv₂ : (∫ z, (v z)^2 ∂μ) = τ^2*t)
    (m : ℝ) :
    Integrable (fun z => (m + (u z - v z))^2) μ ∧
      m^2+(σ-τ)^2*t ≤ (∫ z, (m + (u z - v z))^2 ∂μ) ∧
      (∫ z, (m + (u z - v z))^2 ∂μ) ≤ m^2+(σ+τ)^2*t := by
  have hz : (∫ z, (u-v) z ∂μ) = 0 := by
    change (∫ z, u z - v z ∂μ) = 0
    rw [integral_sub (hu.integrable (by norm_num)) (hv.integrable (by norm_num)), hu₀,hv₀, sub_zero]
  let U := hu.toLp u
  let V := hv.toLp v
  have hU : ‖U‖ = σ * Real.sqrt t := by
    rw [norm_toLp_two hu, hu₂, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hσ]
  have hV : ‖V‖ = τ * Real.sqrt t := by
    rw [norm_toLp_two hv, hv₂, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hτ]
  have hdiff : ‖U-V‖^2 = ∫ z, (u z - v z)^2 ∂μ := by
    rw [← MemLp.toLp_sub, norm_toLp_two, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
    rfl
  have hlo : |σ-τ| * Real.sqrt t ≤ ‖U-V‖ := by
    have hh := abs_norm_sub_norm_le U V
    rw [hU, hV, ← sub_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hh
    exact hh
  have hhi : ‖U-V‖ ≤ (σ+τ) * Real.sqrt t := by
    have hh := norm_sub_le U V
    rw [hU,hV, ← add_mul] at hh
    exact hh
  obtain ⟨hi, he⟩ := shifted_sq (hu.sub hv) hz m
  simp only [Pi.sub_apply] at he
  refine ⟨hi, ?_, ?_⟩
  · rw [he, ← hdiff]
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ |σ-τ| * Real.sqrt t) hlo 2
    rw [mul_pow, sq_abs, Real.sq_sqrt ht] at hh
    linarith
  · rw [he, ← hdiff]
    have hh := pow_le_pow_left₀ (norm_nonneg _) hhi 2
    rw [mul_pow, Real.sq_sqrt ht] at hh
    linarith

private noncomputable def affinePath (x b σ : ℝ) (f : Path) : Path :=
  ⟨fun t => x + b*t + σ*f t, by fun_prop⟩

private theorem centered_eval_moments {A : Type*} [MeasurableSpace A]
    (γ : Measure A) (W : Measure Path) (p : A → Path) (hp : Measurable p)
    (x b σ t : ℝ) (hmap : γ.map p = constantLaw W x b σ)
    (hi : Integrable (fun f : Path => (f t)^2) W)
    (hmean : (∫ f : Path, f t ∂W) = 0)
    (hsq : (∫ f : Path, (f t)^2 ∂W) = t) :
    let u := fun z => p z t - (x+b*t)
    MemLp u 2 γ ∧ (∫ z, u z ∂γ) = 0 ∧ (∫ z, (u z)^2 ∂γ) = σ^2*t := by
  intro u
  let e (f : Path) := f t - (x+b*t)
  have he : Measurable e := (continuous_eval_const t).measurable.sub_const _
  have hu : Measurable u := he.comp hp
  have ha : Measurable (affinePath x b σ) := measurable_constantPath _ _ _
  have heq : e ∘ affinePath x b σ = fun f : Path => σ * f t := by
    funext f
    dsimp [e, affinePath]
    ring
  have hpush : γ.map u = W.map (fun f : Path => σ*f t) := by
    change γ.map (e ∘ p) = _
    rw [← Measure.map_map he hp, hmap]
    change (W.map (affinePath x b σ)).map e = _
    rw [Measure.map_map he ha, heq]
  have hscale : Measurable (fun f : Path => σ*f t) :=
    measurable_const.mul (continuous_eval_const t).measurable
  have hsq' : Integrable (fun f : Path => (σ*f t)^2) W := by
    simpa only [mul_pow] using hi.const_mul (σ^2)
  have hid : MemLp (id : ℝ → ℝ) 2 (γ.map u) := by
    rw [hpush]
    apply (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    exact (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable
      hscale.aemeasurable).mpr hsq'
  refine ⟨hid.comp_of_map hu.aemeasurable, ?_, ?_⟩
  · change (∫ z, id (u z) ∂γ) = 0
    rw [← integral_map hu.aemeasurable measurable_id.aestronglyMeasurable, hpush,
      integral_map hscale.aemeasurable measurable_id.aestronglyMeasurable]
    change (∫ f : Path, σ*f t ∂W) = 0
    rw [integral_const_mul, hmean, mul_zero]
  · have hm : Measurable (fun r : ℝ => r^2) := measurable_id.pow_const 2
    rw [← integral_map hu.aemeasurable hm.aestronglyMeasurable, hpush,
      integral_map hscale.aemeasurable hm.aestronglyMeasurable]
    simp only [mul_pow, integral_const_mul, hsq]

theorem constant_transport_formula (T : ℝ) (W : Measure Path) [IsProbabilityMeasure W]
    (hT : 0 < T)
    (hW : ∀ t ∈ Set.Icc 0 T, Integrable (fun f : Path => (f t)^2) W ∧
      (∫ f : Path, f t ∂W) = 0 ∧ (∫ f : Path, (f t)^2 ∂W) = t)
    (x y b c σ τ : ℝ) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) :
    transport (constantLaw W x b σ) (constantLaw W y c τ) (pathCost T) =
      Real.sqrt (∫ t in (0 : ℝ)..T, ((x-y)+(b-c)*t)^2 + (σ-τ)^2*t) := by
  let μ := constantLaw W x b σ
  let ν := constantLaw W y c τ
  let m := fun t => (x-y)+(b-c)*t
  let L := fun t => (m t)^2 + (σ-τ)^2*t
  let M := fun t => (m t)^2 + (σ+τ)^2*t
  let ω := volume.restrict (Set.Ioc 0 T)
  let F : (Path × Path) × ℝ → ℝ := fun z => (z.1.1 z.2 - z.1.2 z.2)^2
  have hcF : Continuous F := by dsimp [F]; fun_prop
  have hcL : Continuous L := by dsimp [L,m]; fun_prop
  have hcM : Continuous M := by dsimp [M,m]; fun_prop
  have hγcost (γ : Measure (Path × Path)) [IsProbabilityMeasure γ]
      (hl : γ.map Prod.fst = μ) (hr : γ.map Prod.snd = ν) :
      Integrable (pathCost T) γ ∧
        (∫ z, pathCost T z ∂γ) = ∫ t, ∫ z, F (z,t) ∂γ ∂ω ∧
        (∫ t, L t ∂ω) ≤ ∫ z, pathCost T z ∂γ := by
    have hpoint (t : ℝ) (ht : t ∈ Set.Ioc 0 T) :
        Integrable (fun z => F (z,t)) γ ∧ L t ≤ (∫ z, F (z,t) ∂γ) ∧
          (∫ z, F (z,t) ∂γ) ≤ M t := by
      obtain ⟨hi, hm, hs⟩ := hW t ⟨ht.1.le, ht.2⟩
      obtain ⟨hu, hu₀, hu₂⟩ := centered_eval_moments γ W Prod.fst measurable_fst
        x b σ t hl hi hm hs
      obtain ⟨hv, hv₀, hv₂⟩ := centered_eval_moments γ W Prod.snd measurable_snd
        y c τ t hr hi hm hs
      let u := fun z : Path × Path => z.1 t - (x+b*t)
      let v := fun z : Path × Path => z.2 t - (y+c*t)
      have hh := centered_difference_bounds (u := u) (v := v) hu hv hu₀ hv₀
        ht.1.le hσ hτ hu₂ hv₂ (m t)
      have he : (fun z => (m t + (u z - v z))^2) = fun z => F (z,t) := by
        funext z
        dsimp [m,u,v,F]
        ring
      rw [he] at hh
      exact hh
    have hI : Integrable F (γ.prod ω) :=
      product_integrable_of_bound γ 0 T F M hcF.measurable (fun _ => sq_nonneg _)
        hcM.integrableOn_Ioc (fun t ht => (hpoint t ht).1) (fun t ht => (hpoint t ht).2.2)
    have hcost : pathCost T = fun z => ∫ t, F (z,t) ∂ω := by
      funext z
      exact intervalIntegral.integral_of_le hT.le
    have hformula : (∫ z, pathCost T z ∂γ) = ∫ t, ∫ z, F (z,t) ∂γ ∂ω := by
      rw [hcost, ← integral_prod F hI, integral_prod_symm F hI]
    refine ⟨hcost.symm ▸ hI.integral_prod_left, hformula, ?_⟩
    rw [hformula]
    apply integral_mono_ae hcL.integrableOn_Ioc hI.integral_prod_right
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact (hpoint t ht).2.1
  let P := fun f : Path => (affinePath x b σ f, affinePath y c τ f)
  have hP : Measurable P := (measurable_constantPath x b σ).prodMk (measurable_constantPath y c τ)
  let γ := W.map P
  have : IsProbabilityMeasure γ := Measure.isProbabilityMeasure_map hP.aemeasurable
  have hl : γ.map Prod.fst = μ := by
    rw [Measure.map_map measurable_fst hP]
    rfl
  have hr : γ.map Prod.snd = ν := by
    rw [Measure.map_map measurable_snd hP]
    rfl
  have hsync : (∫ z, pathCost T z ∂γ) = ∫ t, L t ∂ω := by
    rw [(hγcost γ hl hr).2.1]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    obtain ⟨hi, hmean, hsq⟩ := hW t ⟨ht.1.le, ht.2⟩
    have hft : Continuous (fun z : Path × Path => F (z,t)) := hcF.comp (continuous_id.prodMk continuous_const)
    rw [integral_map hP.aemeasurable hft.aestronglyMeasurable]
    let q := fun f : Path => (σ-τ)*f t
    have hq : Measurable q := measurable_const.mul (continuous_eval_const t).measurable
    have hq₂ : Integrable (fun f => (q f)^2) W := by
      simpa only [q, mul_pow] using hi.const_mul ((σ-τ)^2)
    have hq₀ : (∫ f, q f ∂W) = 0 := by
      change (∫ f : Path, (σ-τ)*f t ∂W) = 0
      rw [integral_const_mul, hmean, mul_zero]
    have he : (fun f => F (P f,t)) = fun f => (m t + q f)^2 := by
      funext f
      dsimp [P, F, affinePath, m, q]
      ring
    rw [he, (shifted_sq ((memLp_two_iff_integrable_sq hq.aestronglyMeasurable).mpr hq₂)
      hq₀ (m t)).2]
    simp only [q, mul_pow, integral_const_mul, hsq, L]
  let S := couplingCosts μ ν (pathCost T)
  have hS : (∫ t, L t ∂ω) ∈ S :=
    ⟨γ, inferInstance, hl, hr, (hγcost γ hl hr).1, hsync.symm⟩
  have hlow : ∀ r ∈ S, (∫ t, L t ∂ω) ≤ r := by
    intro r hr
    obtain ⟨η, hη, hleft, hright, _, rfl⟩ := hr
    exact (hγcost η hleft hright).2.2
  have he : sInf S = ∫ t, L t ∂ω :=
    le_antisymm (csInf_le ⟨_, hlow⟩ hS) (le_csInf ⟨_, hS⟩ hlow)
  change Real.sqrt (sInf S) = Real.sqrt (∫ t in (0 : ℝ)..T, L t)
  rw [he, intervalIntegral.integral_of_le hT.le]

end MO98887

theorem OMA.solution : type_of% @OMA.S_mo_98887.main :=
  ⟨fun _ _ _ μ ν _ _ hT hC hD hμ hν n hn =>
      MO98887.grid_transport_error μ ν hT hC hD hμ hν n hn,
    fun T W _ hT hW => MO98887.constant_transport_formula T W hT hW⟩
