import OMAStatements.S_mo_175754

namespace OMA.EntropySection
open OMA.S_mo_175754 MeasureTheory Set Polynomial Function Complex Filter
open scoped ENNReal Topology Polynomial

private theorem scalar_const {f : ℂ → ℝ} (hf : Continuous f) {bad : Set ℝ}
    (hbad : bad.Finite) (hfib : ∀ t ∉ bad, {z | f z = t}.Finite) (x y : ℂ) : f x = f y := by
  have no (u v : ℂ) : ¬ f u < f v := by
    intro huv
    obtain ⟨t, hgood, ht⟩ := (hbad.countable.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr huv)
    let K := {z | f z = t}
    have hp := (hfib t hgood).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)
    have hu : u ∈ Kᶜ := ne_of_lt ht.1
    have hv : v ∈ Kᶜ := ne_of_gt ht.2
    obtain ⟨w, hw, he⟩ := hp.isConnected.isPreconnected.intermediate_value hu hv hf.continuousOn
      (show t ∈ Icc (f u) (f v) from ⟨ht.1.le,ht.2.le⟩)
    exact hw he
  exact le_antisymm (le_of_not_gt (no y x)) (le_of_not_gt (no x y))

private theorem no_algebraic_embedding {p : Polynomial (Polynomial ℝ)} (hp : p ≠ 0)
    {g : ℂ → ℂ} (hg : Continuous g) (hi : Injective g) (hz : ∀ z, planeEval p (g z) = 0) : False := by
  obtain ⟨i, hi'⟩ : ∃ i, p.coeff i ≠ 0 := by
    by_contra! h
    apply hp
    apply Polynomial.ext
    intro j
    simpa using h j
  let bad := {r | (p.coeff i).IsRoot r}
  have hb : bad.Finite := finite_setOfPred_isRoot hi'
  have hlevels (r : ℝ) (hr : r ∉ bad) : {z | (g z).re = r}.Finite := by
    let q := p.map (Polynomial.evalRingHom r)
    have hq : q ≠ 0 := by
      intro h
      apply hr
      have he := congrArg (fun v : Polynomial ℝ => v.coeff i) h
      change (p.coeff i).eval r = 0
      simpa [q] using he
    let L := {z | (g z).re = r}
    have hinj : InjOn (fun z => (g z).im) L := by
      intro u hu v hv h
      exact hi (Complex.ext (hu.trans hv.symm) h)
    apply Finite.of_finite_image (s := L) (f := fun z => (g z).im) _ hinj
    apply (finite_setOfPred_isRoot hq).subset
    rintro t ⟨z,hz',rfl⟩
    change q.eval (g z).im = 0
    have he := hz z
    change (p.map (evalRingHom (g z).re)).eval (g z).im = 0 at he
    rw [show (g z).re=r from hz'] at he
    exact he
  have hre := scalar_const (Complex.continuous_re.comp hg) hb hlevels
  have himinj : Injective (fun z => (g z).im) := fun _ _ h => hi (Complex.ext (hre _ _) h)
  have him := scalar_const (Complex.continuous_im.comp hg) (finite_empty : (∅ : Set ℝ).Finite)
    (fun t _ => (finite_singleton t).preimage himinj.injOn)
  exact zero_ne_one (hi (Complex.ext (hre 0 1) (him 0 1)))

private theorem into_open {O : Set ℂ} (ho : IsOpen O) (hn : O.Nonempty) :
    ∃ e : ℂ → ℂ, Continuous e ∧ Injective e ∧ ∀ z, e z ∈ O := by
  obtain ⟨c,hc⟩ := hn
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp ho c hc
  let e := OpenPartialHomeomorph.univBall c r
  have hs : e.source = univ := OpenPartialHomeomorph.univBall_source _ _
  refine ⟨e, OpenPartialHomeomorph.continuous_univBall _ _, ?_, fun z => hball ?_⟩
  · intro x y h
    exact e.injOn (hs ▸ mem_univ x) (hs ▸ mem_univ y) h
  · rw [← OpenPartialHomeomorph.univBall_target c hr]
    exact e.map_source (hs ▸ mem_univ z)

private theorem section_inverse {S : Type} [TopologicalSpace S] {Φ : ℂ → S} {Ψ : S → ℂ}
    (hc : Continuous Φ) (hd : Continuous Ψ) (hsec : RightInverse Ψ Φ)
    {A : Set ℂ} {p : Polynomial (Polynomial ℝ)} (ha : IsClosed A) (hp : p ≠ 0)
    (hz : ∀ z ∈ A, planeEval p z = 0) (hinj : InjOn Φ Aᶜ) : LeftInverse Ψ Φ := by
  let r := Ψ ∘ Φ
  let W := {z | r z ≠ z}
  have hW : IsOpen W := isOpen_ne_fun (hd.comp hc) continuous_id
  intro z
  by_contra hn
  have hnon : W.Nonempty := ⟨z,hn⟩
  have hgood : (W ∩ Aᶜ).Nonempty := by
    by_contra! he
    obtain ⟨e,hec,hei,hem⟩ := into_open hW hnon
    apply no_algebraic_embedding hp hec hei
    intro x
    apply hz
    by_contra hx
    exact (Set.not_nonempty_iff_eq_empty.mpr he) ⟨e x,hem x,hx⟩
  obtain ⟨e,hec,hei,hem⟩ := into_open (hW.inter ha.isOpen_compl) hgood
  have hmaps (x : ℂ) : r (e x) ∈ A := by
    by_contra he
    apply (hem x).1
    exact hinj he (hem x).2 (hsec (Φ (e x)))
  apply no_algebraic_embedding hp ((hd.comp hc).comp hec) _ (fun x => hz _ (hmaps x))
  intro x y h
  apply hei
  apply hinj (hem x).2 (hem y).2
  have ht := congrArg Φ h
  exact (hsec (Φ (e x))).symm.trans (ht.trans (hsec (Φ (e y))))

private theorem block_factor {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} {T : X → X} {Q : Y → Y} (h : Semiconj f T Q) (hf : Measurable f)
    (hq : Measurable Q) (μ : Measure X) {m : ℕ} (L : Y → Fin m) (hL : Measurable L) (n : ℕ) :
    block Q (μ.map f) L n = block T μ (L ∘ f) n := by
  unfold block
  apply Finset.sum_congr rfl
  intro w _
  have hm : MeasurableSet {y | ∀ i : Fin (n+1), L (Q^[i.val] y) = w i} := by
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_eq_fun (hL.comp (hq.iterate _)) measurable_const
  have hs : f ⁻¹' {y | ∀ i : Fin (n+1), L (Q^[i.val] y) = w i} =
      {x | ∀ i : Fin (n+1), (L ∘ f) (T^[i.val] x) = w i} := by
    ext x
    change (∀ i : Fin (n+1), L (Q^[i.val] (f x)) = w i) ↔ ∀ i : Fin (n+1), L (f (T^[i.val] x)) = w i
    simp only [(h.iterate_right _).eq]
  simp only [Measure.real, Measure.map_apply hf hm, hs]

private theorem entropy_factor {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} {T : X → X} {Q : Y → Y} (h : Semiconj f T Q) (hf : Measurable f)
    (hq : Measurable Q) (μ : Measure X) : entropy Q (μ.map f) ≤ entropy T μ := by
  unfold entropy
  apply iSup_le
  intro m
  apply iSup_le
  intro L
  apply iSup_le
  intro hm
  apply le_iSup_of_le m
  apply le_iSup_of_le (L ∘ f)
  apply le_iSup_of_le (hm.comp hf)
  simp only [block_factor h hf hq μ L hm, le_refl]


end OMA.EntropySection

open OMA.S_mo_175754 OMA.EntropySection MeasureTheory Function Set in
theorem OMA.solution : type_of% @OMA.S_mo_175754.main := by
  intro P _ μ _ _ _ n S Φ Q Ψ hΦ hQ hΨ _ _ hex hsec hPQ hQP
  obtain ⟨A,p,ha,hp,hz,hi⟩ := hex
  have hinv := section_inverse hΦ hΨ hsec ha hp hz hi
  have hP := P.continuous.measurable
  have hm : (μ.map Φ).map Ψ = μ := by
    rw [Measure.map_map hΨ.measurable hΦ.measurable, show Ψ ∘ Φ = id from funext hinv, Measure.map_id]
  have h := entropy_factor hQP hΨ.measurable hP (μ.map Φ)
  rw [hm] at h
  exact le_antisymm h
    (entropy_factor hPQ hΦ.measurable hQ.measurable μ)
