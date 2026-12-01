import OMAStatements.S_mo_413940

namespace OMA.SquareFolds
open OMA.S_mo_413940 Set MeasureTheory MeasureTheory.Measure Filter Function
open scoped ENNReal Topology

private def A : Set Plane := Ico 0 (1/2) ×ˢ Icc 0 1
private def half (e : ℝ) : Set Plane := Icc (e/2) ((1+e)/2) ×ˢ Icc 0 1
private noncomputable def fold (e : ℝ) (z : Plane) : Plane := ((z.2+e)/2,z.1)

private theorem closed_half (e : ℝ) : IsClosed (half e) := isClosed_Icc.prod isClosed_Icc
private theorem closure_A : closure A = half 0 := by
  unfold A half
  rw [closure_prod_eq,closure_Ico (by norm_num : (0:ℝ) ≠ 1/2),isClosed_Icc.closure_eq]
  norm_num
private theorem complement_A : S \ A = half 1 := by
  ext ⟨x,y⟩
  simp only [S,A,half,Set.mem_sdiff,Set.mem_prod,Set.mem_Icc,Set.mem_Ico]
  constructor
  · rintro ⟨⟨⟨h₁,h₂⟩,hy⟩,h⟩
    refine ⟨⟨?_,by linarith⟩,hy⟩
    by_contra! hneg
    exact h ⟨⟨h₁,hneg⟩,hy⟩
  · rintro ⟨⟨h₁,h₂⟩,hy⟩
    refine ⟨⟨⟨by linarith, by linarith⟩,hy⟩,?_⟩
    rintro ⟨⟨_,hk⟩,_⟩
    linarith

private theorem cont_fold (e : ℝ) : Continuous (fold e) := by unfold fold; fun_prop
private theorem inj_fold (e : ℝ) : Injective (fold e) := by
  rintro ⟨x,y⟩ ⟨t,s⟩ he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  change (y+e)/2 = (s+e)/2 at h₁
  exact Prod.ext h₂ (by linarith)

private theorem pre_half (e : ℝ) : fold e ⁻¹' half e = S := by
  ext ⟨x,y⟩
  change (((e/2≤(y+e)/2 ∧ (y+e)/2≤(1+e)/2) ∧ (0≤x ∧ x≤1)) ↔
    ((0≤x ∧ x≤1) ∧ (0≤y ∧ y≤1)))
  constructor
  · rintro ⟨⟨h,k⟩,j⟩; exact ⟨j,by constructor <;> linarith⟩
  · rintro ⟨j,⟨h,k⟩⟩; exact ⟨by constructor <;> linarith,j⟩
private theorem image_fold (e : ℝ) : fold e '' S = half e := by
  have hs : Surjective (fold e) := by
    rintro ⟨x,y⟩
    exact ⟨(y,2*x-e),Prod.ext (by dsimp [fold];ring) rfl⟩
  rw [← pre_half e,hs.image_preimage]

private theorem vol_half (e : ℝ) : volume (half e) = 1/2 := by
  rw [half,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc]
  rw [show (1+e)/2-e/2=(1/2:ℝ) by ring]
  norm_num [ENNReal.ofReal_div_of_pos]
private theorem vol_S : volume S = 1 := by
  rw [S,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc]
  norm_num

private theorem vol_fold (e : ℝ) : (volume : Measure Plane).map (fold e) = (2:ℝ≥0∞) • volume := by
  let g := fun y : ℝ => (y+e)/2
  have hg : Measurable g := by dsimp [g];fun_prop
  have equiv : fold e = (Prod.map g id) ∘ Prod.swap := rfl
  have hbase : volume.map g = (2:ℝ≥0∞) • (volume : Measure ℝ) := by
    have heq : g = (fun x : ℝ => x*(1/2:ℝ)) ∘ (fun x : ℝ => x+e) := by
      funext x; dsimp [g]; ring
    rw [heq,← Measure.map_map (by fun_prop) (by fun_prop), map_add_right_eq_self,
      Real.map_volume_mul_right (by norm_num : (1/2:ℝ)≠0)]
    norm_num
  rw [equiv,← Measure.map_map (hg.prodMap measurable_id) measurable_swap,Measure.volume_eq_prod,
    measurePreserving_swap.map_eq,← Measure.map_prod_map _ _ hg measurable_id,Measure.map_id,hbase,
    Measure.prod_smul_left]

private theorem scale_half (e : ℝ) :
    (volume.restrict S).map (fold e) = (2:ℝ≥0∞) • volume.restrict (half e) := by
  rw [← pre_half e,← Measure.restrict_map (cont_fold e).measurable (closed_half e).measurableSet,
    vol_fold,Measure.restrict_smul]

private theorem geometry : Split A (fold 0) (fold 1) := by
  refine ⟨Set.prod_mono (fun x hx => ⟨hx.1,by linarith [hx.2]⟩) Subset.rfl, measurableSet_Ico.prod measurableSet_Icc,
    (cont_fold 0).continuousOn,(cont_fold 1).continuousOn,(inj_fold 0).injOn,(inj_fold 1).injOn,
    ?_,?_,?_,?_,?_,?_⟩
  · rw [closure_A,image_fold]
  · rw [complement_A,image_fold]
  · rw [closure_A,vol_half]
  · rw [complement_A,(closed_half 1).closure_eq,vol_half]
  · rw [closure_A,scale_half]
  · rw [complement_A,scale_half]

private theorem halves_cover : half 0 ∪ half 1 = S := by
  ext ⟨x,y⟩
  change (((0/2≤x ∧ x≤(1+0)/2) ∧ (0≤y ∧ y≤1)) ∨
    (((1:ℝ)/2≤x ∧ x≤(1+1)/2) ∧ (0≤y ∧ y≤1)) ↔ (0≤x ∧ x≤1) ∧ (0≤y ∧ y≤1))
  constructor
  · rintro (⟨⟨hl,hr⟩,h⟩|⟨⟨hl,hr⟩,h⟩) <;> exact ⟨⟨by linarith, by linarith⟩,h⟩
  · rintro ⟨⟨hl,hr⟩,h⟩
    rcases le_total x (1/2) with hh|hh
    · exact Or.inl ⟨⟨by linarith,by linarith⟩,h⟩
    · exact Or.inr ⟨⟨hh,by linarith⟩,h⟩

private theorem bisect : volume.restrict (half 0) + volume.restrict (half 1) =
    volume.restrict S := by
  rw [← halves_cover]
  symm
  apply Measure.restrict_union₀ _ (closed_half 1).measurableSet.nullMeasurableSet
  change volume (half 0 ∩ half 1) = 0
  apply measure_mono_null (t := ({1/2} : Set ℝ) ×ˢ (Icc 0 1 : Set ℝ)) _ (by
    rw [Measure.volume_eq_prod,Measure.prod_prod]; simp)
  rintro ⟨x,y⟩ ⟨h,k⟩
  exact ⟨by change x=1/2; linarith [h.1.2,k.1.1],h.2⟩

private theorem maps0 : MapsTo (fold 0) S S := by
  intro z hz
  rw [← halves_cover]
  exact Or.inl (image_fold 0 ▸ mem_image_of_mem _ hz)
private theorem maps1 : MapsTo (fold 1) S S := by
  intro z hz
  rw [← halves_cover]
  exact Or.inr (image_fold 1 ▸ mem_image_of_mem _ hz)

private theorem half_compact (e : ℝ) : IsCompact (half e) := isCompact_Icc.prod isCompact_Icc
private theorem square_compact : IsCompact S := isCompact_Icc.prod isCompact_Icc

private theorem half_integral {f : Plane → ℝ} (hf : ContinuousOn f S) (i : ℝ) (hi : half i ⊆ S) :
    (∫ z in S, f (fold i z)) = 2*(∫ z in half i, f z) := by
  have hint := (hf.mono hi).integrableOn_compact (μ := volume) (half_compact i)
  have hmeas : AEStronglyMeasurable f ((volume.restrict S).map (fold i)) := by
    rw [scale_half]
    exact hint.aestronglyMeasurable.smul_measure (2:ℝ≥0∞)
  rw [← integral_map (cont_fold i).measurable.aemeasurable hmeas,scale_half,integral_smul_measure]
  norm_num

private theorem continuous_step {f : Plane → ℝ} (hf : ContinuousOn f S) :
    ContinuousOn (step (fold 0) (fold 1) f) S :=
  ((hf.comp (cont_fold 0).continuousOn maps0).add (hf.comp (cont_fold 1).continuousOn maps1)).div_const 2

private theorem invariant {f : Plane → ℝ} (hf : ContinuousOn f S) :
    (∫ z in S, step (fold 0) (fold 1) f z) = ∫ z in S, f z := by
  have h₀ : half 0 ⊆ S := halves_cover ▸ subset_union_left
  have h₁ : half 1 ⊆ S := halves_cover ▸ subset_union_right
  have hz (i : ℝ) (hh : MapsTo (fold i) S S) :=
    (hf.comp (cont_fold i).continuousOn hh).integrableOn_compact (μ := volume) square_compact
  have hi := integral_add_measure (hf.mono h₀ |>.integrableOn_compact (μ := volume) (half_compact 0))
    (hf.mono h₁ |>.integrableOn_compact (μ := volume) (half_compact 1))
  rw [bisect] at hi
  simp only [step, integral_div]
  have hadd := integral_add (hz 0 maps0) (hz 1 maps1)
  simp only [comp_apply] at hadd
  rw [hadd, half_integral hf 0 h₀, half_integral hf 1 h₁]
  linarith


private def Osc (f : Plane → ℝ) (r ε : ℝ) := ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ r → |f x-f y| ≤ ε

private theorem dist_twice (i j : ℝ) (x y : Plane) :
    dist (fold i (fold j x)) (fold i (fold j y)) = dist x y / 2 := by
  simp only [fold,Prod.dist_eq,Real.dist_eq]
  rw [show (x.1+i)/2-(y.1+i)/2=(x.1-y.1)/2 by ring,
    show (x.2+j)/2-(y.2+j)/2=(x.2-y.2)/2 by ring,abs_div,abs_div]
  rcases le_total |x.1-y.1| |x.2-y.2| with h|h
  · rw [max_eq_right h,max_eq_right (by simp only [abs_of_pos (by norm_num : (0:ℝ)<2)];linarith)]
    norm_num
  · rw [max_eq_left h,max_eq_left (by simp only [abs_of_pos (by norm_num : (0:ℝ)<2)];linarith)]
    norm_num

private theorem osc_two {f : Plane → ℝ} {r ε : ℝ} (hf : Osc f (r/2) ε) :
    Osc (step (fold 0) (fold 1) (step (fold 0) (fold 1) f)) r ε := by
  intro x hx y hy hxy
  have hb (i j : ℝ) (hi : MapsTo (fold i) S S) (hj : MapsTo (fold j) S S) :=
    abs_le.mp (hf _ (hi (hj hx)) _ (hi (hj hy)) (by rw [dist_twice];linarith))
  rcases hb 0 0 maps0 maps0 with ⟨h00,k00⟩
  rcases hb 0 1 maps0 maps1 with ⟨h01,k01⟩
  rcases hb 1 0 maps1 maps0 with ⟨h10,k10⟩
  rcases hb 1 1 maps1 maps1 with ⟨h11,k11⟩
  unfold step
  apply abs_le.mpr
  constructor <;> linarith

private noncomputable abbrev run (f : Plane → ℝ) := iter (fun _ => fold 0) (fun _ => fold 1) f

private theorem osc_even (f : Plane → ℝ) (k : ℕ) (r ε : ℝ)
    (hf : Osc f (r*(1/2)^k) ε) : Osc (run f (2*k)) r ε := by
  induction k generalizing r with
  | zero => simpa [run,iter] using hf
  | succ k ih =>
    change Osc (step (fold 0) (fold 1) (step (fold 0) (fold 1) (run f (2*k)))) r ε
    apply osc_two
    apply ih
    convert hf using 1 <;> ring_nf

private theorem dist_square {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) : dist x y ≤ 1 := by
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq,abs_le,abs_le]
  exact ⟨⟨by linarith [hx.1.1,hy.1.2],by linarith [hx.1.2,hy.1.1]⟩,
    ⟨by linarith [hx.2.1,hy.2.2],by linarith [hx.2.2,hy.2.1]⟩⟩

private theorem run_int {f : Plane → ℝ} (hf : ContinuousOn f S) (n : ℕ) :
    ContinuousOn (run f n) S ∧ (∫ x in S, run f n x) = ∫ x in S, f x := by
  induction n with
  | zero => exact ⟨hf,rfl⟩
  | succ n ih => exact ⟨continuous_step ih.1,(invariant ih.1).trans ih.2⟩

private theorem uniform {f : Plane → ℝ} (hf : ContinuousOn f S) {ε : ℝ} (he : 0<ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ S, |run f n x - ∫ z in S, f z| < ε := by
  have he' : 0 < ε/2 := by linarith
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff_le.mp
    (square_compact.uniformContinuousOn_of_continuous hf) (ε/2) he'
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num)).eventually_lt_const hδ).exists
  have hos : Osc (run f (2*k)) 1 (ε/2) := osc_even f k 1 (ε/2) (by
    intro x hx y hy hd
    exact hmod x hx y hy (by linarith))
  have start (x : Plane) (hx : x ∈ S) : |run f (2*k) x - ∫ z in S, f z| ≤ ε/2 := by
    let g := run f (2*k)
    have hi := (run_int hf (2*k)).1.integrableOn_compact (μ := volume) square_compact
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun z => g x-g z)
      (s := S) (by rw [vol_S]; norm_num) (fun y hy => hos x hx y hy (dist_square hx hy))
    have hconst : Integrable (fun _ : Plane => g x) (volume.restrict S) :=
      integrableOn_const (s := S) (μ := volume) (by rw [vol_S];norm_num) (by finiteness)
    rw [integral_sub hconst hi,setIntegral_const,
      Measure.real,vol_S] at h
    simpa [g,(run_int hf (2*k)).2,Real.norm_eq_abs,Measure.real,vol_S] using h
  refine ⟨2*k,fun n hn x hx => lt_of_le_of_lt ?_ (by linarith : ε/2 < ε)⟩
  induction n, hn using Nat.le_induction generalizing x with
  | base => exact start x hx
  | succ n _ ih =>
    obtain ⟨h₀,k₀⟩ := abs_le.mp (ih _ (maps0 hx))
    obtain ⟨h₁,k₁⟩ := abs_le.mp (ih _ (maps1 hx))
    change |(run f n (fold 0 x)+run f n (fold 1 x))/2-(∫ z in S, f z)| ≤ ε/2
    apply abs_le.mpr
    constructor <;> linarith


end OMA.SquareFolds

open OMA.S_mo_413940 OMA.SquareFolds in
theorem OMA.solution : type_of% @OMA.S_mo_413940.main := by
  exact ⟨fun _ => A, fun _ => fold 0, fun _ => fold 1, fun _ => geometry, fun _ hf _ h => uniform hf h⟩
