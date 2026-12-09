import OMAStatements.S_mo_478953

/-!
A field embedding of the reals into the complex numbers can be chosen to meet
every closed set with continuum-sized vertical fibers over a specified real
interval. A separation of the graph supplies such fibers by parallel
segments. This gives connected graphs on the whole line and on the positive
half-line.

Apply the embedding to the coefficients of real affine transformations. Its
graph lies in a six-dimensional affine Lie group. Conjugating a translation
and a dilation detects the scale and displacement of a normalizer element.
-/

namespace AffineCounterexample

open Set Cardinal

structure Barrier where
  carrier : Set (ℝ × ℂ)
  lower : ℝ
  upper : ℝ
  isClosed : IsClosed carrier
  ordered : lower < upper
  large : ∀ x ∈ Ioo lower upper, 𝔠 ≤ # {z : ℂ // (x, z) ∈ carrier}

end AffineCounterexample

namespace AffineCounterexample

open Set Cardinal Function
open TopologicalSpace

lemma barrier_cardinal : #Barrier ≤ 𝔠 := by
  let B := countableBasis (ℝ × ℂ)
  let record (C : Barrier) : Set B × ℝ × ℝ :=
    ({ b | (b : Set (ℝ × ℂ)) ⊆ C.carrierᶜ }, C.lower, C.upper)
  have rec_inj : Injective record := by
    intro C D he
    have he₁ := congrArg Prod.fst he
    have he₂ := congrArg (fun z ↦ z.2.1) he
    have he₃ := congrArg (fun z ↦ z.2.2) he
    have carrier_eq : C.carrierᶜ = D.carrierᶜ := by
      apply Subset.antisymm
      · intro x hx
        obtain ⟨S, hS, hxS, hSC⟩ :=
          (isBasis_countableBasis _).exists_subset_of_mem_open hx C.isClosed.isOpen_compl
        have hmem : (⟨S, hS⟩ : B) ∈ (record C).1 := hSC
        rw [he₁] at hmem
        exact hmem hxS
      · intro x hx
        obtain ⟨S, hS, hxS, hSD⟩ :=
          (isBasis_countableBasis _).exists_subset_of_mem_open hx D.isClosed.isOpen_compl
        have hmem : (⟨S, hS⟩ : B) ∈ (record D).1 := hSD
        rw [← he₁] at hmem
        exact hmem hxS
    have he₀ : C.carrier = D.carrier := compl_injective carrier_eq
    change C.lower = D.lower at he₂
    change C.upper = D.upper at he₃
    cases C
    cases D
    simp_all
  have hB : #B ≤ ℵ₀ := le_aleph0_iff_set_countable.mpr (countable_countableBasis _)
  have hcode : #(Set B) ≤ 𝔠 := by
    rw [mk_set, continuum]
    exact power_le_power_left (by norm_num : (2 : Cardinal) ≠ 0) hB
  refine (mk_le_of_injective rec_inj).trans ?_
  simp only [mk_prod, lift_id, mk_real, continuum_mul_self]
  calc
    #(Set B) * 𝔠 ≤ 𝔠 * 𝔠 := by gcongr
    _ = 𝔠 := continuum_mul_self

abbrev Stage : Type := (Cardinal.ord 𝔠).ToType

noncomputable def tasks : Stage ≃ Barrier ⊕ ℝ := by
  apply Classical.choice
  apply Cardinal.eq.mp
  rw [mk_ord_toType]
  apply le_antisymm
  · rw [← mk_real]
    exact mk_le_of_injective (f := Sum.inr) Sum.inr_injective
  · simp only [mk_sum, lift_id, mk_real]
    exact (add_le_add_left barrier_cardinal _).trans_eq continuum_add_self

lemma fresh_point {E : Type} [Field E] [Algebra ℚ E] {s t : Set E}
    (hs : #s < 𝔠) (ht : 𝔠 ≤ #t) :
    ∃ z ∈ t, Transcendental (Algebra.adjoin ℚ s) z := by
  let K := Algebra.adjoin ℚ s
  let A := Subalgebra.algebraicClosure K E
  have hQ : #ℚ ≤ ℵ₀ := mk_le_aleph0_iff.mpr inferInstance
  have hc : #K < 𝔠 := (Algebra.cardinalMk_adjoin_le ℚ s).trans_lt
    (sup_lt_iff.mpr ⟨sup_lt_iff.mpr ⟨hQ.trans_lt aleph0_lt_continuum, hs⟩,
      aleph0_lt_continuum⟩)
  have ha : #A < 𝔠 := (Algebra.IsAlgebraic.cardinalMk_le_max K A).trans_lt
    (sup_lt_iff.mpr ⟨hc, aleph0_lt_continuum⟩)
  by_contra! he
  have hsub : t ⊆ A := by
    intro z hz
    exact not_not.mp (he z hz)
  exact (not_lt_of_ge (ht.trans (mk_le_mk_of_subset hsub))) ha

def MeetsTask (task : Barrier ⊕ ℝ) (left : Set ℝ) (right : Set ℂ) (p : ℝ × ℂ) : Prop :=
  Transcendental (Algebra.adjoin ℚ left) p.1 ∧
  Transcendental (Algebra.adjoin ℚ right) p.2 ∧
  match task with
  | .inl C => p ∈ C.carrier ∧ p.1 ∈ Ioo C.lower C.upper
  | .inr r => r = p.1 ∨ IsAlgebraic (Algebra.adjoin ℚ left) r

lemma step_exists (task : Barrier ⊕ ℝ) {left : Set ℝ} {right : Set ℂ}
    (hl : #left < 𝔠) (hr : #right < 𝔠) :
    ∃ p, MeetsTask task left right p := by
  cases task with
  | inl C =>
    obtain ⟨x, hx, hx'⟩ := fresh_point hl (le_of_eq (mk_Ioo_real C.ordered).symm)
    obtain ⟨y, hy, hy'⟩ := fresh_point hr (C.large x hx)
    exact ⟨(x,y), hx', hy', hy, hx⟩
  | inr r =>
    obtain ⟨y, _, hy⟩ := fresh_point hr (t := univ) (le_of_eq mk_univ_complex.symm)
    by_cases ht : Transcendental (Algebra.adjoin ℚ left) r
    · exact ⟨(r,y), ht, hy, Or.inl rfl⟩
    · obtain ⟨x, _, hx⟩ := fresh_point hl (t := univ) (le_of_eq mk_univ_real.symm)
      exact ⟨(x,y), hx, hy, Or.inr (not_not.mp ht)⟩

lemma past_small (i : Stage) : #(Iio i) < 𝔠 := by
  simpa using mk_Iio_lt i (by simp)

lemma step_with_history (i : Stage) (prev : ∀ j < i, ℝ × ℂ) :
    ∃ p, MeetsTask (tasks i)
      (range fun j : Iio i ↦ (prev j j.2).1)
      (range fun j : Iio i ↦ (prev j j.2).2) p :=
  step_exists (tasks i) (mk_range_le.trans_lt (past_small i))
    (mk_range_le.trans_lt (past_small i))

noncomputable def chosen : Stage → ℝ × ℂ :=
  wellFounded_lt.fix fun i prev ↦ (step_with_history i prev).choose

lemma chosen_spec (i : Stage) :
    MeetsTask (tasks i) ((Prod.fst ∘ chosen) '' Iio i) ((Prod.snd ∘ chosen) '' Iio i) (chosen i) := by
  have hi := (step_with_history i (fun j _ ↦ chosen j)).choose_spec
  have he : chosen i = (step_with_history i (fun j _ ↦ chosen j)).choose := by
    exact WellFounded.fix_eq ..
  rw [he]
  simpa only [image_eq_range, Function.comp_apply] using hi

lemma transcendental_sequence {E : Type} [Field E] [Algebra ℚ E] {x : Stage → E}
    (h : ∀ i, Transcendental (Algebra.adjoin ℚ (x '' Iio i)) (x i)) :
    AlgebraicIndependent ℚ x := by
  classical
  apply algebraicIndependent_of_finite_type
  intro S hS
  change AlgebraicIndepOn ℚ x S
  rw [← hS.coe_toFinset]
  induction hS.toFinset using Finset.induction_on_max with
  | empty =>
    simpa using (algebraicIndependent_empty_iff ℚ E).mpr (algebraMap ℚ E).injective
  | insert i s his hInd =>
    rw [Finset.coe_insert]
    apply AlgebraicIndepOn.insert hInd
    intro ha
    exact h i (ha.tower_top_of_subalgebra_le (Algebra.adjoin_mono
      (image_mono (fun j hj ↦ his j hj))))

lemma chosen_base_algebraic :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ (range (Prod.fst ∘ chosen))) ℝ := by
  constructor
  intro r
  obtain ⟨i, hi⟩ := tasks.surjective (Sum.inr r)
  have h := (chosen_spec i).2.2
  rw [hi] at h
  change r = (chosen i).1 ∨ IsAlgebraic (Algebra.adjoin ℚ ((Prod.fst ∘ chosen) '' Iio i)) r at h
  rcases h with hr | hr
  · rw [hr]
    let a : Algebra.adjoin ℚ (range (Prod.fst ∘ chosen)) :=
      ⟨(chosen i).1, Algebra.subset_adjoin (mem_range_self (f := Prod.fst ∘ chosen) i)⟩
    exact isAlgebraic_algebraMap a
  · exact hr.tower_top_of_subalgebra_le (Algebra.adjoin_mono (image_subset_range _ _))

lemma fieldEmbeddingMeetingBarriers :
    ∃ σ : ℝ →+* ℂ, ∀ C : Barrier, ∃ x ∈ Ioo C.lower C.upper, (x, σ x) ∈ C.carrier := by
  let x := Prod.fst ∘ chosen
  let y := Prod.snd ∘ chosen
  have hx : AlgebraicIndependent ℚ x :=
    transcendental_sequence (fun i ↦ (chosen_spec i).1)
  have hy : AlgebraicIndependent ℚ y :=
    transcendental_sequence (fun i ↦ (chosen_spec i).2.1)
  let B := MvPolynomial Stage ℚ
  let K := Algebra.adjoin ℚ (range x)
  let evR : B →ₐ[ℚ] ℝ := MvPolynomial.aeval x
  let evC : B →ₐ[ℚ] ℂ := MvPolynomial.aeval y
  let evK : B ≃ₐ[ℚ] K := hx.aevalEquiv
  have evR_X (i : Stage) : evR (MvPolynomial.X i) = x i := MvPolynomial.aeval_X x i
  have evC_X (i : Stage) : evC (MvPolynomial.X i) = y i := MvPolynomial.aeval_X y i
  let : Algebra B ℝ := evR.toRingHom.toAlgebra
  let : Algebra B ℂ := evC.toRingHom.toAlgebra
  let : Algebra B K := evK.toAlgHom.toRingHom.toAlgebra
  let : IsScalarTower B K ℝ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra.IsAlgebraic B K := ⟨fun z ↦ by
    have hz := isAlgebraic_algebraMap (A := K) (evK.symm z)
    change IsAlgebraic B (evK (evK.symm z)) at hz
    rwa [AlgEquiv.apply_symm_apply] at hz⟩
  let : Algebra.IsAlgebraic K ℝ := chosen_base_algebraic
  let : Algebra.IsAlgebraic B ℝ := Algebra.IsAlgebraic.trans B K ℝ
  let : Module.IsTorsionFree B ℝ := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro r z hz
    change evR r * z = 0 at hz
    rcases mul_eq_zero.mp hz with hr | hz
    · exact Or.inl ((algebraicIndependent_iff_injective_aeval.mp hx) (hr.trans evR.map_zero.symm))
    · exact Or.inr hz
  let : Module.IsTorsionFree B ℂ := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro r z hz
    change evC r * z = 0 at hz
    rcases mul_eq_zero.mp hz with hr | hz
    · exact Or.inl ((algebraicIndependent_iff_injective_aeval.mp hy) (hr.trans evC.map_zero.symm))
    · exact Or.inr hz
  let σ : ℝ →ₐ[B] ℂ := IsAlgClosed.lift (R := B) (S := ℝ) (M := ℂ)
  have hσ (i : Stage) : σ (x i) = y i := by
    have he := σ.commutes (MvPolynomial.X (R := ℚ) i)
    change σ (evR (MvPolynomial.X i)) = evC (MvPolynomial.X i) at he
    rwa [evR_X, evC_X] at he
  refine ⟨σ.toRingHom, fun C ↦ ?_⟩
  obtain ⟨i, hi⟩ := tasks.surjective (Sum.inl C)
  have h := (chosen_spec i).2.2
  rw [hi] at h
  change (chosen i) ∈ C.carrier ∧ (chosen i).1 ∈ Ioo C.lower C.upper at h
  refine ⟨x i, h.2, ?_⟩
  change (x i, σ (x i)) ∈ C.carrier
  rw [hσ]
  exact h.1

end AffineCounterexample

namespace AffineCounterexample

open Set Cardinal Function Filter
open scoped Topology

/-- Disjoint parallel segments between two open sets give continuum many
points outside their union. -/
lemma open_cut_cardinal {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hd : Disjoint U V) (hu : U.Nonempty) (hv : V.Nonempty) :
    𝔠 ≤ #((U ∪ V)ᶜ : Set ℂ) := by
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hv⟩ := hv
  let k := v-u
  have hk : k ≠ 0 := sub_ne_zero.mpr (fun h ↦ disjoint_left.mp hd (h ▸ hu) hv)
  let p (t s : ℝ) := u + k * ((s : ℂ) + (t : ℂ) * Complex.I)
  have cont (s : ℝ) : Continuous (fun t ↦ p t s) := by
    unfold p
    fun_prop
  have h0 : p 0 0 = u := by simp [p]
  have h1 : p 0 1 = v := by simp [p, k]
  obtain ⟨ε, hε, hnear⟩ := Metric.mem_nhds_iff.mp
    (((hU.preimage (cont 0)).inter (hV.preimage (cont 1))).mem_nhds
      (show p 0 0 ∈ U ∧ p 0 1 ∈ V by rw [h0, h1]; exact ⟨hu,hv⟩))
  let T := Ioo (-ε) ε
  have crosses (t : T) : ∃ s ∈ Icc (0 : ℝ) 1, p t s ∈ (U ∪ V)ᶜ := by
    have ht : (t : ℝ) ∈ Metric.ball 0 ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact t.property
    have hends : p t 0 ∈ U ∧ p t 1 ∈ V := hnear ht
    by_contra! hn
    have hc : IsPreconnected (p t '' Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image _ (by dsimp [p]; fun_prop)
    have hab : p t '' Icc (0 : ℝ) 1 ⊆ U ∪ V := by
      rintro _ ⟨s, hs, rfl⟩
      exact (not_not.mp (hn s hs))
    have hleft : (p t '' Icc (0 : ℝ) 1 ∩ U).Nonempty :=
      ⟨p t 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, hends.1⟩
    have hright : p t 1 ∈ p t '' Icc (0 : ℝ) 1 :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    exact disjoint_left.mp hd (hc.subset_left_of_subset_union hU hV hd hab hleft hright) hends.2
  choose s hs hs' using crosses
  let q (t : T) : {z : ℂ // z ∈ (U ∪ V)ᶜ} := ⟨p t (s t), hs' t⟩
  have displacement (s t : ℝ) : ((p t s-u)/k).im = t := by
    dsimp [p]
    rw [add_sub_cancel_left, mul_comm k, mul_div_cancel_right₀ _ hk]
    simp [Complex.mul_im]
  have hq : Injective q := by
    intro t t' he
    have he' : p t (s t) = p t' (s t') := congrArg Subtype.val he
    apply Subtype.ext
    simpa only [displacement] using congrArg (fun z : ℂ ↦ ((z-u)/k).im) he'
  rw [← mk_Ioo_real (show -ε < ε by linarith)]
  exact mk_le_of_injective hq

lemma complex_ball_cardinal (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    𝔠 ≤ #(Metric.closedBall z ε) := by
  let h (t : Ioo (-ε) ε) : Metric.closedBall z ε :=
    ⟨z + (t : ℝ), by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real]
      exact abs_le.mpr ⟨t.2.1.le, t.2.2.le⟩⟩
  have hi : Injective h := by
    intro t t' he
    have hz : z+(t:ℝ) = z+(t':ℝ) := congrArg Subtype.val he
    have ht := congrArg Complex.re (add_left_cancel hz)
    apply Subtype.ext
    simpa only [Complex.ofReal_re] using ht
  rw [← mk_Ioo_real (show -ε < ε by linarith)]
  exact mk_le_of_injective hi

def coefficientGraph (σ : ℝ →+* ℂ) : Set (ℝ × ℂ) := {p | p.2 = σ p.1}

def HitsBarriers (σ : ℝ →+* ℂ) : Prop :=
  ∀ C : Barrier, ∃ x ∈ Ioo C.lower C.upper, (x, σ x) ∈ C.carrier

lemma graph_dense {σ : ℝ →+* ℂ} (hσ : HitsBarriers σ) : Dense (coefficientGraph σ) := by
  apply dense_iff_inter_open.mpr
  rintro W hW ⟨⟨x,z⟩, hp⟩
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hp)
  let δ := ε/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hlarge (a : ℝ) (ha : a ∈ Ioo (x-δ) (x+δ)) :
      𝔠 ≤ # {y : ℂ // (a,y) ∈ Icc (x-δ) (x+δ) ×ˢ Metric.closedBall z δ} := by
    let f (w : Metric.closedBall z δ) :
        {y : ℂ // (a,y) ∈ Icc (x-δ) (x+δ) ×ˢ Metric.closedBall z δ} :=
      ⟨w, ⟨⟨ha.1.le, ha.2.le⟩, w.2⟩⟩
    have hf : Injective f := by
      intro u v he
      apply Subtype.ext
      exact congrArg (fun y : {y : ℂ // (a,y) ∈ Icc (x-δ) (x+δ) ×ˢ Metric.closedBall z δ} ↦
        (y : ℂ)) he
    exact (complex_ball_cardinal z hδ).trans (mk_le_of_injective hf)
  let C : Barrier :=
    ⟨Icc (x-δ) (x+δ) ×ˢ Metric.closedBall z δ, x-δ, x+δ,
      isClosed_Icc.prod Metric.isClosed_closedBall, by linarith, hlarge⟩
  obtain ⟨a, _, ha⟩ := hσ C
  refine ⟨(a, σ a), hsub ?_, rfl⟩
  change a ∈ Icc (x-δ) (x+δ) ∧ σ a ∈ Metric.closedBall z δ at ha
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  refine ⟨?_, lt_of_le_of_lt ha.2 (by dsimp [δ]; linarith)⟩
  change dist a x < ε
  rw [Real.dist_eq, abs_lt]
  exact ⟨by dsimp [δ] at *; linarith [ha.1.1], by dsimp [δ] at *; linarith [ha.1.2]⟩

lemma connectedAffineGraph {σ : ℝ →+* ℂ} (hσ : HitsBarriers σ) {D : Set ℝ} {N : Set ℂ}
    (hD : IsOpen D) (hN : IsOpen N) (hconn : IsConnected D) (hmap : MapsTo σ D N) :
    IsConnected (coefficientGraph σ ∩ (D ×ˢ N)) := by
  let W := D ×ˢ N
  have hW : IsOpen W := hD.prod hN
  let S := coefficientGraph σ ∩ W
  have hpoint (x : ℝ) (hx : x ∈ D) : (x, σ x) ∈ S := ⟨rfl, hx, hmap hx⟩
  obtain ⟨a, ha⟩ := hconn.nonempty
  refine ⟨⟨(a,σ a), hpoint a ha⟩, ?_⟩
  intro U V hU hV hcover hleft hright
  by_contra hbad
  let A := U ∩ W
  let B := V ∩ W
  have hA : IsOpen A := hU.inter hW
  have hB : IsOpen B := hV.inter hW
  have hdisj : Disjoint A B := by
    by_contra hn
    obtain ⟨p, hg, hAB⟩ := (graph_dense hσ).exists_mem_open (hA.inter hB)
      (not_disjoint_iff_nonempty_inter.mp hn)
    exact hbad ⟨p, ⟨hg, hAB.1.2⟩, hAB.1.1, hAB.2.1⟩
  have hproj (Z : Set (ℝ × ℂ)) (hZ : Z ⊆ W) : Prod.fst '' Z ⊆ D := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hZ hp).1
  have hprojA : Prod.fst '' A ⊆ D := hproj A inter_subset_right
  have hprojB : Prod.fst '' B ⊆ D := hproj B inter_subset_right
  have covers : D ⊆ (Prod.fst '' A) ∪ (Prod.fst '' B) := by
    intro x hx
    have hs := hpoint x hx
    rcases hcover hs with h | h
    · exact Or.inl ⟨(x,σ x), ⟨h,hs.2⟩, rfl⟩
    · exact Or.inr ⟨(x,σ x), ⟨h,hs.2⟩, rfl⟩
  have hNA : (D ∩ (Prod.fst '' A)).Nonempty := by
    obtain ⟨p, hpS, hpU⟩ := hleft
    exact ⟨p.1, hpS.2.1, ⟨p,⟨hpU,hpS.2⟩,rfl⟩⟩
  have hNB : (D ∩ (Prod.fst '' B)).Nonempty := by
    obtain ⟨p, hpS, hpV⟩ := hright
    exact ⟨p.1, hpS.2.1, ⟨p,⟨hpV,hpS.2⟩,rfl⟩⟩
  have hOpen := (isOpenMap_fst A hA).inter (isOpenMap_fst B hB)
  have hMeet := hconn.2 _ _ (isOpenMap_fst A hA) (isOpenMap_fst B hB) covers hNA hNB
  obtain ⟨l,r,hlr,hsub⟩ := hOpen.exists_Ioo_subset (hMeet.mono inter_subset_right)
  have fiberLarge (x : ℝ) (hx : x ∈ Ioo l r) :
      𝔠 ≤ # {y : ℂ // (x,y) ∈ (A ∪ B)ᶜ} := by
    let f (y : ℂ) := (x,y)
    have hf : Continuous f := by unfold f; fun_prop
    have hU' : (f ⁻¹' A).Nonempty := by
      obtain ⟨p, hp, he⟩ := (hsub hx).1
      exact ⟨p.2, by simpa [f, ← he] using hp⟩
    have hV' : (f ⁻¹' B).Nonempty := by
      obtain ⟨p, hp, he⟩ := (hsub hx).2
      exact ⟨p.2, by simpa [f, ← he] using hp⟩
    exact open_cut_cardinal (hA.preimage hf) (hB.preimage hf) (hdisj.preimage f) hU' hV'
  let C : Barrier := ⟨(A ∪ B)ᶜ, l, r, (hA.union hB).isClosed_compl, hlr, fiberLarge⟩
  obtain ⟨x,hx,hnot⟩ := hσ C
  have hs := hpoint x (hprojA (hsub hx).1)
  have hterm : (x,σ x) ∈ A ∪ B := by
    rcases hcover hs with h | h
    · exact Or.inl ⟨h,hs.2⟩
    · exact Or.inr ⟨h,hs.2⟩
  exact hnot hterm

end AffineCounterexample

namespace AffineCounterexample

open Set Function
open Topology TopologicalSpace
open scoped Manifold ContDiff

abbrev Coefficients := (ℝ × ℂ) × (ℝ × ℂ)
abbrev ModelSpace := EuclideanSpace ℝ (Fin 6)

abbrev Admissible (p : Coefficients) : Prop := 0 < p.1.1 ∧ p.1.2 ≠ 0

lemma open_admissible : IsOpen {p : Coefficients | Admissible p} :=
  (isOpen_lt continuous_const (by fun_prop : Continuous fun p : Coefficients ↦ p.1.1)).inter
    (isOpen_ne_fun (by fun_prop : Continuous fun p : Coefficients ↦ p.1.2) continuous_const)

noncomputable def standardCoordinates : Coefficients ≃L[ℝ] ModelSpace :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp [Coefficients, ModelSpace, Module.finrank_prod, Complex.finrank_real_complex])

noncomputable def affineOpen : Opens ModelSpace :=
  ⟨standardCoordinates.symm ⁻¹' {p | Admissible p},
    open_admissible.preimage standardCoordinates.symm.continuous⟩

abbrev AffineGroup := ↥affineOpen

noncomputable def parameters (g : AffineGroup) : Coefficients :=
  standardCoordinates.symm g.val

lemma parameters_admissible (g : AffineGroup) : Admissible (parameters g) := g.property

noncomputable def affine (p : Coefficients) (hp : Admissible p) : AffineGroup :=
  ⟨standardCoordinates p, by
    change Admissible (standardCoordinates.symm (standardCoordinates p))
    simpa using hp⟩

@[simp] lemma parameters_affine (p : Coefficients) (hp : Admissible p) :
    parameters (affine p hp) = p := standardCoordinates.symm_apply_apply p

lemma parameters_injective : Injective parameters :=
  standardCoordinates.symm.injective.comp Subtype.val_injective

def composition (p q : Coefficients) : Coefficients :=
  (p.1*q.1, p.1*q.2 + p.2)

noncomputable def inversion (p : Coefficients) : Coefficients :=
  (p.1⁻¹, -(p.1⁻¹ * p.2))

lemma admissible_identity : Admissible ((1,0) : Coefficients) := by
  exact ⟨zero_lt_one, one_ne_zero⟩

lemma admissible_composition {p q : Coefficients} (hp : Admissible p) (hq : Admissible q) :
    Admissible (composition p q) :=
  ⟨mul_pos hp.1 hq.1, mul_ne_zero hp.2 hq.2⟩

lemma admissible_inversion {p : Coefficients} (hp : Admissible p) :
    Admissible (inversion p) :=
  ⟨inv_pos.mpr hp.1, inv_ne_zero hp.2⟩

noncomputable instance affineOne : One AffineGroup := ⟨affine (1,0) admissible_identity⟩

noncomputable instance affineMul : Mul AffineGroup :=
  ⟨fun p q ↦ affine (composition (parameters p) (parameters q))
    (admissible_composition (parameters_admissible p) (parameters_admissible q))⟩

noncomputable instance affineInv : Inv AffineGroup :=
  ⟨fun p ↦ affine (inversion (parameters p)) (admissible_inversion (parameters_admissible p))⟩

@[simp] lemma parameters_one : parameters (1 : AffineGroup) = (1,0) := parameters_affine ..

@[simp] lemma parameters_mul (p q : AffineGroup) :
    parameters (p*q) = composition (parameters p) (parameters q) := parameters_affine ..

@[simp] lemma parameters_inv (p : AffineGroup) :
    parameters p⁻¹ = inversion (parameters p) := parameters_affine ..

noncomputable instance affineGroup : Group AffineGroup where
  mul_assoc p q r := by
    apply parameters_injective
    simp only [parameters_mul, composition, mul_assoc, mul_add, add_assoc]
  one_mul p := by
    apply parameters_injective
    simp [composition]
  mul_one p := by
    apply parameters_injective
    simp [composition]
  inv_mul_cancel p := by
    apply parameters_injective
    have hp := parameters_admissible p
    have he : (parameters p).1⁻¹ * (parameters p).1 = 1 := by
      apply Prod.ext
      · exact inv_mul_cancel₀ (ne_of_gt hp.1)
      · exact inv_mul_cancel₀ hp.2
    simp [composition, inversion, he]

lemma parameters_openEmbedding : IsOpenEmbedding parameters :=
  standardCoordinates.symm.toHomeomorph.isOpenEmbedding.comp
    affineOpen.isOpen.isOpenEmbedding_subtypeVal

lemma parameters_smooth : ContMDiff (𝓡 6) 𝓘(ℝ,Coefficients) ∞ parameters :=
  standardCoordinates.symm.contDiff.contMDiff.comp contMDiff_subtype_val

lemma composition_smooth : ContDiff ℝ ∞ (fun p : Coefficients × Coefficients ↦ composition p.1 p.2) := by
  unfold composition
  fun_prop

lemma inversion_smooth {p : Coefficients} (hp : Admissible p) :
    ContDiffAt ℝ ∞ inversion p := by
  have hr : (p.1.1 : ℝ) ≠ 0 := ne_of_gt hp.1
  have hc : (p.1.2 : ℂ) ≠ 0 := hp.2
  change ContDiffAt ℝ ∞ (fun z : Coefficients ↦
    ((z.1.1⁻¹, z.1.2⁻¹), (-(z.1.1⁻¹*z.2.1), -(z.1.2⁻¹*z.2.2)))) p
  fun_prop (disch := assumption)

instance affineLieGroup : LieGroup (𝓡 6) ∞ AffineGroup where
  contMDiff_mul := by
    apply (ContMDiff.subtypeVal_comp_iff affineOpen _).mp
    have hm := composition_smooth.contMDiff.comp
      ((parameters_smooth.comp contMDiff_fst).prodMk_space
        (parameters_smooth.comp contMDiff_snd))
    exact standardCoordinates.contDiff.contMDiff.comp hm
  contMDiff_inv := by
    apply (ContMDiff.subtypeVal_comp_iff affineOpen _).mp
    intro p
    have hinv := (inversion_smooth (parameters_admissible p)).contMDiffAt
    exact standardCoordinates.contDiff.contMDiff.contMDiffAt.comp p
      (hinv.comp p parameters_smooth.contMDiffAt)

end AffineCounterexample

namespace AffineCounterexample

open Set Topology Subgroup
open scoped Manifold ContDiff

lemma graph_pair_mul {σ : ℝ →+* ℂ} {p q : ℝ × ℂ}
    (hp : p ∈ coefficientGraph σ) (hq : q ∈ coefficientGraph σ) :
    p*q ∈ coefficientGraph σ := by
  change p.2 = σ p.1 at hp
  change q.2 = σ q.1 at hq
  change p.2*q.2 = σ (p.1*q.1)
  rw [hp, hq, map_mul]

lemma graph_pair_add {σ : ℝ →+* ℂ} {p q : ℝ × ℂ}
    (hp : p ∈ coefficientGraph σ) (hq : q ∈ coefficientGraph σ) :
    p+q ∈ coefficientGraph σ := by
  change p.2 = σ p.1 at hp
  change q.2 = σ q.1 at hq
  change p.2+q.2 = σ (p.1+q.1)
  rw [hp, hq, map_add]

lemma graph_pair_inv {σ : ℝ →+* ℂ} {p : ℝ × ℂ} (hp : p ∈ coefficientGraph σ) :
    p⁻¹ ∈ coefficientGraph σ := by
  change p.2 = σ p.1 at hp
  change p.2⁻¹ = σ (p.1⁻¹)
  rw [hp, map_inv₀]

lemma graph_pair_neg {σ : ℝ →+* ℂ} {p : ℝ × ℂ} (hp : p ∈ coefficientGraph σ) :
    -p ∈ coefficientGraph σ := by
  change p.2 = σ p.1 at hp
  change -p.2 = σ (-p.1)
  rw [hp, map_neg]

noncomputable def H (σ : ℝ →+* ℂ) : Subgroup AffineGroup where
  carrier := parameters ⁻¹' (coefficientGraph σ ×ˢ coefficientGraph σ)
  one_mem' := by
    simp [coefficientGraph]
  mul_mem' {g h} hg hh := by
    change parameters (g*h) ∈ coefficientGraph σ ×ˢ coefficientGraph σ
    rw [parameters_mul]
    exact ⟨graph_pair_mul hg.1 hh.1, graph_pair_add (graph_pair_mul hg.1 hh.2) hg.2⟩
  inv_mem' {g} hg := by
    change parameters g⁻¹ ∈ coefficientGraph σ ×ˢ coefficientGraph σ
    rw [parameters_inv]
    have hi := graph_pair_inv hg.1
    exact ⟨hi, graph_pair_neg (graph_pair_mul hi hg.2)⟩

lemma subgroup_connected {σ : ℝ →+* ℂ} (hσ : HitsBarriers σ) :
    IsConnected (H σ : Set AffineGroup) := by
  let D := Ioi (0 : ℝ)
  let N := {z : ℂ | z ≠ 0}
  have hpos : IsConnected (coefficientGraph σ ∩ (D ×ˢ N)) :=
    connectedAffineGraph hσ isOpen_Ioi isOpen_ne (isConnected_Ioi (a := 0))
      (fun _ hx ↦ (map_ne_zero σ).mpr (ne_of_gt hx))
  have hfull : IsConnected (coefficientGraph σ) := by
    simpa using connectedAffineGraph hσ (D := univ) (N := univ)
      isOpen_univ isOpen_univ isConnected_univ (by simp [MapsTo])
  have himage : parameters '' (H σ : Set AffineGroup) =
      (coefficientGraph σ ∩ (D ×ˢ N)) ×ˢ coefficientGraph σ := by
    ext p
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨hg.1, parameters_admissible g⟩, hg.2⟩
    · rintro ⟨⟨hp,ha⟩,hq⟩
      have ha' : Admissible p := ⟨ha.1,ha.2⟩
      refine ⟨affine p ha', ?_, parameters_affine p ha'⟩
      change parameters (affine p ha') ∈ coefficientGraph σ ×ˢ coefficientGraph σ
      rw [parameters_affine]
      exact ⟨hp,hq⟩
  refine ⟨⟨1,(H σ).one_mem⟩, parameters_openEmbedding.isInducing.isPreconnected_image.mp ?_⟩
  rw [himage]
  exact (hpos.prod hfull).2

lemma subgroup_not_closed {σ : ℝ →+* ℂ} (hσ : HitsBarriers σ) :
    ¬ IsClosed (H σ : Set AffineGroup) := by
  have hd := graph_dense hσ
  have hHdense : Dense (H σ : Set AffineGroup) :=
    (hd.prod hd).preimage parameters_openEmbedding.isOpenMap
  let g := affine ((1,1),(0,1)) admissible_identity
  have hgparam : parameters g = ((1,1),(0,1)) := parameters_affine ..
  have hg : g ∉ H σ := by
    intro hg
    change parameters g ∈ coefficientGraph σ ×ˢ coefficientGraph σ at hg
    rw [hgparam] at hg
    have h : (1:ℂ) = σ 0 := hg.2
    simp at h
  intro hclosed
  apply hg
  have hc := hHdense g
  rwa [hclosed.closure_eq] at hc

noncomputable def translate : AffineGroup :=
  affine ((1,1),(1,1)) admissible_identity

noncomputable def dilate : AffineGroup :=
  affine ((2,2),(0,0)) (by exact ⟨by norm_num, by norm_num⟩)

@[simp] lemma parameters_translate : parameters translate = ((1,1),(1,1)) :=
  parameters_affine ..

@[simp] lemma parameters_dilate : parameters dilate = ((2,2),(0,0)) :=
  parameters_affine ..

lemma translate_mem (σ : ℝ →+* ℂ) : translate ∈ H σ := by
  change parameters translate ∈ coefficientGraph σ ×ˢ coefficientGraph σ
  simp [coefficientGraph]

lemma dilate_mem (σ : ℝ →+* ℂ) : dilate ∈ H σ := by
  change parameters dilate ∈ coefficientGraph σ ×ˢ coefficientGraph σ
  have htwo : σ (2 : ℝ) = 2 := by simpa only [Nat.cast_ofNat] using (map_natCast σ 2)
  simp [coefficientGraph, htwo]

lemma conjugate_translate (g : AffineGroup) :
    parameters (g * translate * g⁻¹) = (1, (parameters g).1) := by
  have hg := parameters_admissible g
  have hR : (parameters g).1.1 ≠ 0 := ne_of_gt hg.1
  have hC : (parameters g).1.2 ≠ 0 := hg.2
  apply Prod.ext <;> apply Prod.ext
  all_goals
    simp [composition, inversion]
  all_goals field_simp [hR, hC] <;> ring

lemma conjugate_dilate (g : AffineGroup) :
    parameters (g * dilate * g⁻¹) = ((2,2), -(parameters g).2) := by
  have hg := parameters_admissible g
  have hR : (parameters g).1.1 ≠ 0 := ne_of_gt hg.1
  have hC : (parameters g).1.2 ≠ 0 := hg.2
  apply Prod.ext <;> apply Prod.ext
  all_goals
    simp [composition, inversion]
  all_goals
    field_simp [hR, hC]
    <;> ring

lemma affineGraphNormalizer (σ : ℝ →+* ℂ) : normalizer (H σ : Set AffineGroup) = H σ := by
  apply le_antisymm _ le_normalizer
  intro g hg
  have ht := (mem_normalizer_iff.mp hg translate).mp (translate_mem σ)
  have hd := (mem_normalizer_iff.mp hg dilate).mp (dilate_mem σ)
  change parameters (g * translate * g⁻¹) ∈ coefficientGraph σ ×ˢ coefficientGraph σ at ht
  change parameters (g * dilate * g⁻¹) ∈ coefficientGraph σ ×ˢ coefficientGraph σ at hd
  rw [conjugate_translate] at ht
  rw [conjugate_dilate] at hd
  exact ⟨ht.2, by simpa using graph_pair_neg hd.2⟩

lemma quotient_finite (σ : ℝ →+* ℂ) : Finite (normalizer (H σ : Set AffineGroup) ⧸
    (H σ).subgroupOf (normalizer (H σ : Set AffineGroup))) := by
  rw [affineGraphNormalizer, subgroupOf_self]
  have := QuotientGroup.subsingleton_quotient_top (G := H σ)
  infer_instance

end AffineCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478953.main) := by
  intro h
  obtain ⟨σ,hσ⟩ := AffineCounterexample.fieldEmbeddingMeetingBarriers
  exact AffineCounterexample.subgroup_not_closed hσ
    (h 6 AffineCounterexample.AffineGroup (AffineCounterexample.H σ)
      (AffineCounterexample.subgroup_connected hσ) (AffineCounterexample.quotient_finite σ))
