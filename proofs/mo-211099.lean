import OMAStatements.S_mo_211099

/-!
# Proof of MathOverflow 211099: Any minimal WAP dynamical system is distal

Let `(X, G)` be a minimal WAP dynamical system, where `X` is a compact Hausdorff space,
`G` is a group acting continuously on `X`, every orbit is dense, and every element of the
enveloping semigroup `E(X, G) = closure {x ↦ g • x | g ∈ G} ⊆ X → X` is continuous.

The proof proceeds in five self-contained steps (zero Grothendieck, zero Krein-Smulian):
1. **Ellis-Numakura idempotent reduction**: `E(X, G)` is a compact Hausdorff semitopological
   semigroup containing `id`. Every nonempty closed subsemigroup contains an idempotent,
   so distality reduces to showing that `id` is the unique idempotent in `E(X, G)`.
2. **Countable Lowenheim-Skolem reduction to compact metrizable `(Y, H)`**: Given an
   idempotent `u ∈ E(X, G)` with `u ≠ id` and a Urysohn function `f₀ ∈ C(X, [0, 1])` with
   `f₀ x₀ = 1` and `f₀|_{range u} = 0`, `ℕ`-recursion constructs countable `(ℱ, H, D)` so that
   `Y := range (fun x f => f x) ⊆ (ℱ → ℝ)` is compact second-countable Hausdorff, `(Y, H)`
   is minimal and WAP, `ū ∈ E(Y, H)` is an idempotent with `f_Y|_{range ū} = 0` and
   `f_Y y₀ = 1`, and restriction to the countable dense set `π '' D` makes `E_Y := E(Y, H)`
   itself compact second-countable Hausdorff (hence metrizable).
3. **Weakly compact convex set `K = I '' P(E_Y) ⊆ C(E_Y, ℝ)`**: Via Jordan decomposition
   of `StrongDual ℝ C(E_Y, ℝ)` + `RealRMK.rieszMeasure` + Fubini + Dominated Convergence,
   `I : ProbabilityMeasure E_Y → C(E_Y, ℝ)` given by `(I μ) p = ∫ q, f_Y (p (q y₀)) ∂μ` is
   weakly continuous. By Prokhorov (`instCompactSpaceProbabilityMeasure`), `K = range I` is
   weakly compact, convex, nonempty, norm-bounded by `1`, invariant under the isometric right
   `H`-action `R_h Φ p = Φ (p ∘ h)`, and satisfies `Φ ū = 0` for all `Φ ∈ K`.
4. **Namioka-Asplund Ryll-Nardzewski fixed point theorem**: In the separable Banach space
   `C(E_Y, ℝ)`, Zorn's lemma gives a minimal nonempty weakly compact convex `R_H`-invariant
   subset `K₀ ⊆ K`. Krein-Milman (`closure_convexHull_extremePoints`), Milman's converse,
   and Baire category on `closure (extremePoints K₀)` produce an arbitrarily small-diameter
   weakly open slice, forcing `K₀` to be a singleton `{I μ*}` fixed by `R_H`.
5. **Kill shot**: Continuity and density of `H` in `E_Y` force `I μ*` to be identically
   `(I μ*) ū = 0`. Minimality of `(Y, H)` yields a finite set `a ⊆ H` with
   `1/2 ≤ ∑ h ∈ a, f_Y (h • y)` for all `y ∈ Y`; integrating over `μ*` gives `1/2 ≤ 0`,
   contradiction.
-/

open Set Filter Topology TopologicalSpace MeasureTheory
open scoped CompactlySupported NNReal ENNReal

namespace Mo211099

/-! ### Section 1: Enveloping semigroup and Ellis-Numakura idempotent lemma -/

section Semigroup

variable {G : Type*} {X : Type*} [TopologicalSpace X] [Group G] [MulAction G X]

private lemma id_mem_enveloping :
    (id : X → X) ∈ OMA.S_mo_211099.envelopingSemigroup G X := by
  refine subset_closure ⟨1, ?_⟩
  ext x
  exact one_smul G x

private lemma smul_mem_enveloping (g : G) :
    (fun x : X => g • x) ∈ OMA.S_mo_211099.envelopingSemigroup G X :=
  subset_closure ⟨g, rfl⟩

private lemma isClosed_enveloping :
    IsClosed (OMA.S_mo_211099.envelopingSemigroup G X) :=
  isClosed_closure

private lemma isCompact_enveloping [CompactSpace X] :
    IsCompact (OMA.S_mo_211099.envelopingSemigroup G X) :=
  isClosed_enveloping.isCompact

private lemma smul_comp_mem_enveloping [ContinuousConstSMul G X] (g : G) {q : X → X}
    (hq : q ∈ OMA.S_mo_211099.envelopingSemigroup G X) :
    (fun x => g • q x) ∈ OMA.S_mo_211099.envelopingSemigroup G X := by
  have hcont : Continuous (fun (r : X → X) (x : X) => g • r x) :=
    continuous_pi fun x => (continuous_const_smul g).comp (continuous_apply x)
  have hmaps : MapsTo (fun (r : X → X) (x : X) => g • r x)
      (range fun (h : G) (x : X) => h • x)
      (OMA.S_mo_211099.envelopingSemigroup G X) := by
    rintro _ ⟨h, rfl⟩
    refine subset_closure ⟨g * h, ?_⟩
    ext x
    exact mul_smul g h x
  exact hmaps.closure_left hcont isClosed_enveloping hq

private lemma comp_mem_enveloping [ContinuousConstSMul G X] {p q : X → X}
    (hp : p ∈ OMA.S_mo_211099.envelopingSemigroup G X)
    (hq : q ∈ OMA.S_mo_211099.envelopingSemigroup G X) :
    p ∘ q ∈ OMA.S_mo_211099.envelopingSemigroup G X := by
  have hcont : Continuous (fun (r : X → X) => r ∘ q) :=
    continuous_pi fun x => continuous_apply (q x)
  have hmaps : MapsTo (fun (r : X → X) => r ∘ q)
      (range fun (g : G) (x : X) => g • x)
      (OMA.S_mo_211099.envelopingSemigroup G X) := by
    rintro _ ⟨g, rfl⟩
    exact smul_comp_mem_enveloping g hq
  exact hmaps.closure_left hcont isClosed_enveloping hp

private lemma exists_idempotent_of_closed_subsemigroup [CompactSpace X] [T2Space X]
    {S : Set (X → X)} (hS_ne : S.Nonempty) (hS_cl : IsClosed S)
    (hS_mul : ∀ p ∈ S, ∀ q ∈ S, p ∘ q ∈ S) :
    ∃ u ∈ S, u ∘ u = u := by
  let C : Set (Set (X → X)) :=
    {K | K ⊆ S ∧ K.Nonempty ∧ IsClosed K ∧ ∀ p ∈ K, ∀ q ∈ K, p ∘ q ∈ K}
  have hZorn : ∃ K ∈ C, ∀ K' ∈ C, K' ⊆ K → K' = K := by
    obtain ⟨K, hKC, hmin⟩ := zorn_superset C fun c hc hchain => by
      rcases c.eq_empty_or_nonempty with rfl | hc_ne
      · exact ⟨S, ⟨Subset.rfl, hS_ne, hS_cl, hS_mul⟩, fun _ h => False.elim h⟩
      · refine ⟨⋂₀ c, ⟨?_, ?_, ?_, ?_⟩, fun K hK => sInter_subset_of_mem hK⟩
        · obtain ⟨K₀, hK₀⟩ := hc_ne
          exact (sInter_subset_of_mem hK₀).trans (hc hK₀).1
        · have : Nonempty c := hc_ne.to_subtype
          rw [sInter_eq_iInter]
          refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
            (fun K : c => K.1) ?_ (fun K => (hc K.2).2.1)
            (fun K => (hc K.2).2.2.1.isCompact) (fun K => (hc K.2).2.2.1)
          intro K₁ K₂
          rcases hchain.total K₁.2 K₂.2 with h12 | h21
          · exact ⟨K₁, Subset.rfl, h12⟩
          · exact ⟨K₂, h21, Subset.rfl⟩
        · exact isClosed_sInter fun K hK => (hc hK).2.2.1
        · intro p hp q hq K hK
          exact (hc hK).2.2.2 p (hp K hK) q (hq K hK)
    exact ⟨K, hKC, fun K' hK' hsub => Subset.antisymm hsub (hmin hK' hsub)⟩
  obtain ⟨K, ⟨hKS, hK_ne, hK_cl, hK_mul⟩, hK_min⟩ := hZorn
  obtain ⟨a, ha⟩ := hK_ne
  let K' : Set (X → X) := (fun p => p ∘ a) '' K
  have hcont_a : Continuous (fun (p : X → X) => p ∘ a) :=
    continuous_pi fun x => continuous_apply (a x)
  have hK'_sub : K' ⊆ K := by
    rintro _ ⟨p, hp, rfl⟩
    exact hK_mul p hp a ha
  have hK'_cl : IsClosed K' := (hK_cl.isCompact.image hcont_a).isClosed
  have hK'_C : K' ∈ C := by
    refine ⟨hK'_sub.trans hKS, ⟨a ∘ a, a, ha, rfl⟩, hK'_cl, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact ⟨(p ∘ a) ∘ q, hK_mul (p ∘ a) (hK_mul p hp a ha) q hq, rfl⟩
  have hK'_eq : K' = K := hK_min K' hK'_C hK'_sub
  let H : Set (X → X) := {p ∈ K | p ∘ a = a}
  have hH_ne : H.Nonempty := by
    have ha' : a ∈ K' := hK'_eq.symm ▸ ha
    obtain ⟨p, hp, hpa⟩ := ha'
    exact ⟨p, hp, hpa⟩
  have hH_cl : IsClosed H := hK_cl.inter (isClosed_eq hcont_a continuous_const)
  have hH_sub : H ⊆ K := fun _ hp => hp.1
  have hH_C : H ∈ C := by
    refine ⟨hH_sub.trans hKS, hH_ne, hH_cl, ?_⟩
    intro p hp q hq
    refine ⟨hK_mul p hp.1 q hq.1, ?_⟩
    calc (p ∘ q) ∘ a = p ∘ (q ∘ a) := rfl
      _ = p ∘ a := by rw [hq.2]
      _ = a := hp.2
  have hH_eq : H = K := hK_min H hH_C hH_sub
  have haH : a ∈ H := hH_eq.symm ▸ ha
  exact ⟨a, hKS ha, haH.2⟩

private lemma distal_of_unique_idempotent [CompactSpace X] [T2Space X] [ContinuousConstSMul G X]
    (huniq : ∀ u ∈ OMA.S_mo_211099.envelopingSemigroup G X, u ∘ u = u → u = id) :
    ∀ x y : X, x ≠ y → ∀ p ∈ OMA.S_mo_211099.envelopingSemigroup G X, p x ≠ p y := by
  intro x y hxy p hp hpxy
  let E := OMA.S_mo_211099.envelopingSemigroup G X
  let S : Set (X → X) := (fun q => q ∘ p) '' E
  have hcont_p : Continuous (fun (q : X → X) => q ∘ p) :=
    continuous_pi fun z => continuous_apply (p z)
  have hS_sub : S ⊆ E := by
    rintro _ ⟨q, hq, rfl⟩
    exact comp_mem_enveloping hq hp
  have hS_ne : S.Nonempty := ⟨id ∘ p, id, id_mem_enveloping, rfl⟩
  have hS_cl : IsClosed S := (isCompact_enveloping.image hcont_p).isClosed
  have hS_mul : ∀ a ∈ S, ∀ b ∈ S, a ∘ b ∈ S := by
    rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩
    exact ⟨(q₁ ∘ p) ∘ q₂, comp_mem_enveloping (comp_mem_enveloping hq₁ hp) hq₂, rfl⟩
  obtain ⟨u, huS, huu⟩ := exists_idempotent_of_closed_subsemigroup hS_ne hS_cl hS_mul
  have huid : u = id := huniq u (hS_sub huS) huu
  obtain ⟨q, -, hqp⟩ := huS
  have hqp_id : q ∘ p = id := hqp.trans huid
  have : x = y := by
    calc x = (q ∘ p) x := by rw [hqp_id]; rfl
      _ = q (p x) := rfl
      _ = q (p y) := by rw [hpxy]
      _ = (q ∘ p) y := rfl
      _ = y := by rw [hqp_id]; rfl
  exact hxy this

end Semigroup

/-! ### Section 2: Jordan decomposition and Riesz representation on compact Hausdorff spaces -/

section JordanRiesz

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

private def toCc (g : C(K, ℝ)) : C_c(K, ℝ) :=
  ⟨g, HasCompactSupport.of_compactSpace g⟩

private noncomputable def posPartVal (Λ : StrongDual ℝ C(K, ℝ)) (g : C(K, ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ h : C(K, ℝ), (∀ x, 0 ≤ h x ∧ h x ≤ g x) ∧ r = Λ h}

omit [CompactSpace K] in
private lemma posPartSet_nonempty (Λ : StrongDual ℝ C(K, ℝ)) {g : C(K, ℝ)}
    (hg : ∀ x, 0 ≤ g x) :
    {r : ℝ | ∃ h : C(K, ℝ), (∀ x, 0 ≤ h x ∧ h x ≤ g x) ∧ r = Λ h}.Nonempty :=
  ⟨0, 0, fun x => ⟨le_rfl, hg x⟩, by simp⟩

private lemma posPartSet_bddAbove (Λ : StrongDual ℝ C(K, ℝ)) {g : C(K, ℝ)} :
    BddAbove {r : ℝ | ∃ h : C(K, ℝ), (∀ x, 0 ≤ h x ∧ h x ≤ g x) ∧ r = Λ h} := by
  refine ⟨‖Λ‖ * ‖g‖, ?_⟩
  rintro r ⟨h, hh, rfl⟩
  have hnorm : ‖h‖ ≤ ‖g‖ := by
    rw [ContinuousMap.norm_le _ (norm_nonneg g)]
    intro x
    have h1 := (hh x).1
    have h2 := (hh x).2
    rw [Real.norm_eq_abs, abs_of_nonneg h1]
    exact h2.trans (le_trans (le_abs_self _) (ContinuousMap.norm_coe_le_norm g x))
  calc Λ h ≤ |Λ h| := le_abs_self _
    _ = ‖Λ h‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖Λ‖ * ‖h‖ := Λ.le_opNorm h
    _ ≤ ‖Λ‖ * ‖g‖ := mul_le_mul_of_nonneg_left hnorm (norm_nonneg Λ)

private lemma posPartVal_nonneg (Λ : StrongDual ℝ C(K, ℝ)) {g : C(K, ℝ)} (hg : ∀ x, 0 ≤ g x) :
    0 ≤ posPartVal Λ g :=
  le_csSup (posPartSet_bddAbove Λ) ⟨0, fun x => ⟨le_rfl, hg x⟩, by simp⟩

private lemma le_posPartVal (Λ : StrongDual ℝ C(K, ℝ)) {g : C(K, ℝ)} (hg : ∀ x, 0 ≤ g x) :
    Λ g ≤ posPartVal Λ g :=
  le_csSup (posPartSet_bddAbove Λ) ⟨g, fun x => ⟨hg x, le_rfl⟩, rfl⟩

private lemma posPartVal_add (Λ : StrongDual ℝ C(K, ℝ)) {g₁ g₂ : C(K, ℝ)}
    (hg₁ : ∀ x, 0 ≤ g₁ x) (hg₂ : ∀ x, 0 ≤ g₂ x) :
    posPartVal Λ (g₁ + g₂) = posPartVal Λ g₁ + posPartVal Λ g₂ := by
  have hg12 : ∀ x, 0 ≤ (g₁ + g₂) x := fun x => add_nonneg (hg₁ x) (hg₂ x)
  apply le_antisymm
  · refine csSup_le (posPartSet_nonempty Λ hg12) ?_
    rintro r ⟨h, hh, rfl⟩
    let h₁ : C(K, ℝ) := ⟨fun x => min (h x) (g₁ x), h.continuous.min g₁.continuous⟩
    let h₂ : C(K, ℝ) := h - h₁
    have hh1 : ∀ x, 0 ≤ h₁ x ∧ h₁ x ≤ g₁ x := fun x =>
      ⟨le_min (hh x).1 (hg₁ x), min_le_right _ _⟩
    have hh2 : ∀ x, 0 ≤ h₂ x ∧ h₂ x ≤ g₂ x := fun x => by
      change 0 ≤ h x - min (h x) (g₁ x) ∧ h x - min (h x) (g₁ x) ≤ g₂ x
      have hadd : (g₁ + g₂) x = g₁ x + g₂ x := rfl
      constructor
      · linarith [min_le_left (h x) (g₁ x)]
      · rcases le_total (h x) (g₁ x) with hle | hle
        · rw [min_eq_left hle]; linarith [hg₂ x]
        · rw [min_eq_right hle]; linarith [(hh x).2, hadd]
    have hsum : h = h₁ + h₂ := by ext x; change h x = h₁ x + (h x - h₁ x); ring
    rw [hsum, map_add]
    exact add_le_add (le_csSup (posPartSet_bddAbove Λ) ⟨h₁, hh1, rfl⟩)
      (le_csSup (posPartSet_bddAbove Λ) ⟨h₂, hh2, rfl⟩)
  · have hstep : ∀ r₁ ∈ {r : ℝ | ∃ h : C(K, ℝ), (∀ x, 0 ≤ h x ∧ h x ≤ g₁ x) ∧ r = Λ h},
        ∀ r₂ ∈ {r : ℝ | ∃ h : C(K, ℝ), (∀ x, 0 ≤ h x ∧ h x ≤ g₂ x) ∧ r = Λ h},
        r₁ + r₂ ≤ posPartVal Λ (g₁ + g₂) := by
      rintro r₁ ⟨h₁, hh1, rfl⟩ r₂ ⟨h₂, hh2, rfl⟩
      rw [← map_add]
      refine le_csSup (posPartSet_bddAbove Λ) ⟨h₁ + h₂, fun x => ?_, rfl⟩
      exact ⟨add_nonneg (hh1 x).1 (hh2 x).1, add_le_add (hh1 x).2 (hh2 x).2⟩
    have h1 : ∀ r₁ ∈ {r : ℝ | ∃ h : C(K, ℝ), (∀ x, 0 ≤ h x ∧ h x ≤ g₁ x) ∧ r = Λ h},
        r₁ + posPartVal Λ g₂ ≤ posPartVal Λ (g₁ + g₂) := by
      intro r₁ hr₁
      have : posPartVal Λ g₂ ≤ posPartVal Λ (g₁ + g₂) - r₁ :=
        csSup_le (posPartSet_nonempty Λ hg₂) fun r₂ hr₂ => by linarith [hstep r₁ hr₁ r₂ hr₂]
      linarith
    have : posPartVal Λ g₁ ≤ posPartVal Λ (g₁ + g₂) - posPartVal Λ g₂ :=
      csSup_le (posPartSet_nonempty Λ hg₁) fun r₁ hr₁ => by linarith [h1 r₁ hr₁]
    linarith

private lemma posPartVal_smul (Λ : StrongDual ℝ C(K, ℝ)) {c : ℝ} (hc : 0 ≤ c)
    {g : C(K, ℝ)} (hg : ∀ x, 0 ≤ g x) :
    posPartVal Λ (c • g) = c * posPartVal Λ g := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp only [zero_smul, zero_mul]
    apply le_antisymm
    · refine csSup_le (posPartSet_nonempty Λ (fun _ => le_rfl)) ?_
      rintro r ⟨h, hh, rfl⟩
      have hh0 : h = 0 := by ext x; exact le_antisymm (hh x).2 (hh x).1
      rw [hh0, map_zero]
    · exact posPartVal_nonneg Λ (fun _ => le_rfl)
  · apply le_antisymm
    · refine csSup_le (posPartSet_nonempty Λ (fun x => mul_nonneg hc (hg x))) ?_
      rintro r ⟨h, hh, rfl⟩
      have hh' : ∀ x, 0 ≤ (c⁻¹ • h) x ∧ (c⁻¹ • h) x ≤ g x := fun x => by
        change 0 ≤ c⁻¹ * h x ∧ c⁻¹ * h x ≤ g x
        refine ⟨mul_nonneg (inv_nonneg.mpr hc) (hh x).1, ?_⟩
        rw [inv_mul_le_iff₀ hcpos]
        exact (hh x).2
      have hle : Λ (c⁻¹ • h) ≤ posPartVal Λ g :=
        le_csSup (posPartSet_bddAbove Λ) ⟨c⁻¹ • h, hh', rfl⟩
      rw [map_smul, smul_eq_mul] at hle
      have := mul_le_mul_of_nonneg_left hle hc
      rwa [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul] at this
    · rw [← le_div_iff₀' hcpos]
      refine csSup_le (posPartSet_nonempty Λ hg) ?_
      rintro r ⟨h, hh, rfl⟩
      rw [le_div_iff₀' hcpos]
      have hhc : ∀ x, 0 ≤ (c • h) x ∧ (c • h) x ≤ (c • g) x := fun x =>
        ⟨mul_nonneg hc (hh x).1, mul_le_mul_of_nonneg_left (hh x).2 hc⟩
      have hle : Λ (c • h) ≤ posPartVal Λ (c • g) :=
        le_csSup (posPartSet_bddAbove Λ) ⟨c • h, hhc, rfl⟩
      rwa [map_smul, smul_eq_mul] at hle

private def posFun (g : C(K, ℝ)) : C(K, ℝ) :=
  ⟨fun x => max (g x) 0, g.continuous.max continuous_const⟩

private def negFun (g : C(K, ℝ)) : C(K, ℝ) :=
  ⟨fun x => max (-g x) 0, g.continuous.neg.max continuous_const⟩

omit [CompactSpace K] in
private lemma posFun_nonneg (g : C(K, ℝ)) (x : K) : 0 ≤ posFun g x := le_max_right _ _

omit [CompactSpace K] in
private lemma negFun_nonneg (g : C(K, ℝ)) (x : K) : 0 ≤ negFun g x := le_max_right _ _

omit [CompactSpace K] in
private lemma posFun_sub_negFun (g : C(K, ℝ)) : g = posFun g - negFun g := by
  ext x
  change g x = max (g x) 0 - max (-g x) 0
  rcases le_total 0 (g x) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

private noncomputable def posFunctional (Λ : StrongDual ℝ C(K, ℝ)) : C_c(K, ℝ) →ₚ[ℝ] ℝ :=
  have hwell : ∀ a₁ b₁ a₂ b₂ : C(K, ℝ),
      (∀ x, 0 ≤ a₁ x) → (∀ x, 0 ≤ b₁ x) → (∀ x, 0 ≤ a₂ x) → (∀ x, 0 ≤ b₂ x) →
      a₁ - b₁ = a₂ - b₂ →
      posPartVal Λ a₁ - posPartVal Λ b₁ = posPartVal Λ a₂ - posPartVal Λ b₂ := by
    intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ heq
    have hsum : a₁ + b₂ = a₂ + b₁ := by
      ext x
      have hx := congr_arg (fun f : C(K, ℝ) => f x) heq
      change a₁ x - b₁ x = a₂ x - b₂ x at hx
      change a₁ x + b₂ x = a₂ x + b₁ x
      linarith
    have := congr_arg (posPartVal Λ) hsum
    rw [posPartVal_add Λ ha₁ hb₂, posPartVal_add Λ ha₂ hb₁] at this
    linarith
  { toFun := fun g => posPartVal Λ (posFun g.toContinuousMap) - posPartVal Λ (negFun g.toContinuousMap)
    map_add' := fun g₁ g₂ => by
      let a₁ := posFun g₁.toContinuousMap
      let b₁ := negFun g₁.toContinuousMap
      let a₂ := posFun g₂.toContinuousMap
      let b₂ := negFun g₂.toContinuousMap
      let a := posFun (g₁ + g₂).toContinuousMap
      let b := negFun (g₁ + g₂).toContinuousMap
      have heq : a - b = (a₁ + a₂) - (b₁ + b₂) := by
        have h0 := posFun_sub_negFun (g₁ + g₂).toContinuousMap
        have h1 := posFun_sub_negFun g₁.toContinuousMap
        have h2 := posFun_sub_negFun g₂.toContinuousMap
        ext x
        have hx0 : (g₁ + g₂).toContinuousMap x = a x - b x := congr_arg (fun f : C(K, ℝ) => f x) h0
        have hx1 : g₁.toContinuousMap x = a₁ x - b₁ x := congr_arg (fun f : C(K, ℝ) => f x) h1
        have hx2 : g₂.toContinuousMap x = a₂ x - b₂ x := congr_arg (fun f : C(K, ℝ) => f x) h2
        change a x - b x = (a₁ x + a₂ x) - (b₁ x + b₂ x)
        have hadd : (g₁ + g₂).toContinuousMap x = g₁.toContinuousMap x + g₂.toContinuousMap x := rfl
        linarith
      have h := hwell a b (a₁ + a₂) (b₁ + b₂) (posFun_nonneg _) (negFun_nonneg _)
        (fun x => add_nonneg (posFun_nonneg _ x) (posFun_nonneg _ x))
        (fun x => add_nonneg (negFun_nonneg _ x) (negFun_nonneg _ x)) heq
      rw [posPartVal_add Λ (posFun_nonneg _) (posFun_nonneg _),
        posPartVal_add Λ (negFun_nonneg _) (negFun_nonneg _)] at h
      linarith
    map_smul' := fun c g => by
      dsimp only [RingHom.id_apply, smul_eq_mul]
      rcases le_total 0 c with hc | hc
      · have heq : posFun (c • g).toContinuousMap - negFun (c • g).toContinuousMap =
            c • posFun g.toContinuousMap - c • negFun g.toContinuousMap := by
          have h0 := posFun_sub_negFun (c • g).toContinuousMap
          have h1 := posFun_sub_negFun g.toContinuousMap
          ext x
          have hx0 : (c • g).toContinuousMap x =
              posFun (c • g).toContinuousMap x - negFun (c • g).toContinuousMap x :=
            congr_arg (fun f : C(K, ℝ) => f x) h0
          have hx1 : g.toContinuousMap x =
              posFun g.toContinuousMap x - negFun g.toContinuousMap x :=
            congr_arg (fun f : C(K, ℝ) => f x) h1
          change posFun (c • g).toContinuousMap x - negFun (c • g).toContinuousMap x =
            c * posFun g.toContinuousMap x - c * negFun g.toContinuousMap x
          have hsm : (c • g).toContinuousMap x = c * g.toContinuousMap x := rfl
          rw [← hx0, hsm, hx1]; ring
        have h := hwell _ _ _ _ (posFun_nonneg _) (negFun_nonneg _)
          (fun x => mul_nonneg hc (posFun_nonneg _ x))
          (fun x => mul_nonneg hc (negFun_nonneg _ x)) heq
        rw [posPartVal_smul Λ hc (posFun_nonneg _),
          posPartVal_smul Λ hc (negFun_nonneg _)] at h
        linarith
      · have hc' : 0 ≤ -c := neg_nonneg.mpr hc
        have heq : posFun (c • g).toContinuousMap - negFun (c • g).toContinuousMap =
            (-c) • negFun g.toContinuousMap - (-c) • posFun g.toContinuousMap := by
          have h0 := posFun_sub_negFun (c • g).toContinuousMap
          have h1 := posFun_sub_negFun g.toContinuousMap
          ext x
          have hx0 : (c • g).toContinuousMap x =
              posFun (c • g).toContinuousMap x - negFun (c • g).toContinuousMap x :=
            congr_arg (fun f : C(K, ℝ) => f x) h0
          have hx1 : g.toContinuousMap x =
              posFun g.toContinuousMap x - negFun g.toContinuousMap x :=
            congr_arg (fun f : C(K, ℝ) => f x) h1
          change posFun (c • g).toContinuousMap x - negFun (c • g).toContinuousMap x =
            (-c) * negFun g.toContinuousMap x - (-c) * posFun g.toContinuousMap x
          have hsm : (c • g).toContinuousMap x = c * g.toContinuousMap x := rfl
          rw [← hx0, hsm, hx1]; ring
        have h := hwell _ _ _ _ (posFun_nonneg _) (negFun_nonneg _)
          (fun x => mul_nonneg hc' (negFun_nonneg _ x))
          (fun x => mul_nonneg hc' (posFun_nonneg _ x)) heq
        rw [posPartVal_smul Λ hc' (negFun_nonneg _),
          posPartVal_smul Λ hc' (posFun_nonneg _)] at h
        linarith
    monotone' := fun g₁ g₂ hle => by
      have hdiff_nn : ∀ x, 0 ≤ (g₂ - g₁).toContinuousMap x := fun x => sub_nonneg.mpr (hle x)
      have heq : posFun g₂.toContinuousMap - negFun g₂.toContinuousMap =
          (posFun g₁.toContinuousMap + (g₂ - g₁).toContinuousMap) - negFun g₁.toContinuousMap := by
        have h1 := posFun_sub_negFun g₁.toContinuousMap
        have h2 := posFun_sub_negFun g₂.toContinuousMap
        ext x
        have hx1 : g₁.toContinuousMap x =
            posFun g₁.toContinuousMap x - negFun g₁.toContinuousMap x :=
          congr_arg (fun f : C(K, ℝ) => f x) h1
        have hx2 : g₂.toContinuousMap x =
            posFun g₂.toContinuousMap x - negFun g₂.toContinuousMap x :=
          congr_arg (fun f : C(K, ℝ) => f x) h2
        change posFun g₂.toContinuousMap x - negFun g₂.toContinuousMap x =
          (posFun g₁.toContinuousMap x + (g₂.toContinuousMap x - g₁.toContinuousMap x)) -
          negFun g₁.toContinuousMap x
        linarith
      have h := hwell _ _ _ _ (posFun_nonneg _) (negFun_nonneg _)
        (fun x => add_nonneg (posFun_nonneg _ x) (hdiff_nn x)) (negFun_nonneg _) heq
      rw [posPartVal_add Λ (posFun_nonneg _) hdiff_nn] at h
      have hnn := posPartVal_nonneg Λ hdiff_nn
      linarith }

private noncomputable def negFunctional (Λ : StrongDual ℝ C(K, ℝ)) : C_c(K, ℝ) →ₚ[ℝ] ℝ where
  toFun g := posFunctional Λ g - Λ g.toContinuousMap
  map_add' g₁ g₂ := by
    have h1 := map_add (posFunctional Λ) g₁ g₂
    have h2 : Λ (g₁ + g₂).toContinuousMap = Λ g₁.toContinuousMap + Λ g₂.toContinuousMap :=
      map_add Λ g₁.toContinuousMap g₂.toContinuousMap
    linarith
  map_smul' c g := by
    have h1 := map_smul (posFunctional Λ) c g
    have h2 : Λ (c • g).toContinuousMap = c * Λ g.toContinuousMap := by
      change Λ (c • g.toContinuousMap) = c * Λ g.toContinuousMap
      rw [map_smul, smul_eq_mul]
    simp only [RingHom.id_apply, smul_eq_mul] at h1 ⊢
    linarith
  monotone' g₁ g₂ hle := by
    have hsub : posFunctional Λ (g₂ - g₁) = posFunctional Λ g₂ - posFunctional Λ g₁ :=
      map_sub (posFunctional Λ) g₂ g₁
    have hsub2 : Λ (g₂ - g₁).toContinuousMap = Λ g₂.toContinuousMap - Λ g₁.toContinuousMap :=
      map_sub Λ g₂.toContinuousMap g₁.toContinuousMap
    have hnn : ∀ x, 0 ≤ (g₂ - g₁).toContinuousMap x := fun x => sub_nonneg.mpr (hle x)
    have hpos : posFunctional Λ (g₂ - g₁) = posPartVal Λ (g₂ - g₁).toContinuousMap := by
      change posPartVal Λ (posFun (g₂ - g₁).toContinuousMap) -
          posPartVal Λ (negFun (g₂ - g₁).toContinuousMap) = _
      have hp : posFun (g₂ - g₁).toContinuousMap = (g₂ - g₁).toContinuousMap := by
        ext x; exact max_eq_left (hnn x)
      have hn : negFun (g₂ - g₁).toContinuousMap = 0 := by
        ext x; exact max_eq_right (neg_nonpos.mpr (hnn x))
      have h0 : posPartVal Λ (0 : C(K, ℝ)) = 0 := by
        apply le_antisymm
        · refine csSup_le (posPartSet_nonempty Λ (fun _ => le_rfl)) ?_
          rintro r ⟨h, hh, rfl⟩
          have : h = 0 := by ext x; exact le_antisymm (hh x).2 (hh x).1
          rw [this, map_zero]
        · exact posPartVal_nonneg Λ (fun _ => le_rfl)
      rw [hp, hn, h0, sub_zero]
    have hge := le_posPartVal Λ hnn
    linarith

private lemma exists_riesz_signed_measures [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (Λ : StrongDual ℝ C(K, ℝ)) :
    ∃ (μ₁ μ₂ : Measure K), IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧
      ∀ g : C(K, ℝ), Λ g = (∫ x, g x ∂μ₁) - (∫ x, g x ∂μ₂) := by
  let Λ₁ := posFunctional Λ
  let Λ₂ := negFunctional Λ
  refine ⟨RealRMK.rieszMeasure Λ₁, RealRMK.rieszMeasure Λ₂,
    inferInstance, inferInstance, fun g => ?_⟩
  have h1 : ∫ x, g x ∂(RealRMK.rieszMeasure Λ₁) = Λ₁ (toCc g) :=
    RealRMK.integral_rieszMeasure Λ₁ (toCc g)
  have h2 : ∫ x, g x ∂(RealRMK.rieszMeasure Λ₂) = Λ₂ (toCc g) :=
    RealRMK.integral_rieszMeasure Λ₂ (toCc g)
  rw [h1, h2]
  change Λ g = Λ₁ (toCc g) - (Λ₁ (toCc g) - Λ g)
  ring

end JordanRiesz

/-! ### Section 3: Namioka-Asplund Ryll-Nardzewski fixed point theorem -/

section RyllNardzewski

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [SeparableSpace B]

private lemma isCompact_convexHull_union {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {S T : Set E} (hS_comp : IsCompact S) (hS_conv : Convex ℝ S)
    (hT_comp : IsCompact T) (hT_conv : Convex ℝ T) :
    IsCompact (convexHull ℝ (S ∪ T)) := by
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · rw [empty_union, hT_conv.convexHull_eq]; exact hT_comp
  rcases T.eq_empty_or_nonempty with rfl | hT_ne
  · rw [union_empty, hS_conv.convexHull_eq]; exact hS_comp
  have heq : convexHull ℝ (S ∪ T) =
      (fun p : (E × E) × ℝ => (1 - p.2) • p.1.1 + p.2 • p.1.2) ''
        ((S ×ˢ T) ×ˢ Icc (0 : ℝ) 1) := by
    apply Subset.antisymm
    · refine convexHull_min ?_ ?_
      · intro x hx
        rcases hx with hxS | hxT
        · obtain ⟨t, ht⟩ := hT_ne
          refine ⟨((x, t), 0), ⟨⟨hxS, ht⟩, left_mem_Icc.mpr zero_le_one⟩, ?_⟩
          simp
        · obtain ⟨s, hs⟩ := hS_ne
          refine ⟨((s, x), 1), ⟨⟨hs, hxT⟩, right_mem_Icc.mpr zero_le_one⟩, ?_⟩
          simp
      · intro x hx y hy a b ha hb hab
        rcases hx with ⟨⟨⟨s₁, t₁⟩, u₁⟩, ⟨⟨hs₁, ht₁⟩, hu₁⟩, rfl⟩
        rcases hy with ⟨⟨⟨s₂, t₂⟩, u₂⟩, ⟨⟨hs₂, ht₂⟩, hu₂⟩, rfl⟩
        let w₁ := a * (1 - u₁) + b * (1 - u₂)
        let w₂ := a * u₁ + b * u₂
        have hw1_nn : 0 ≤ w₁ := add_nonneg (mul_nonneg ha (sub_nonneg.mpr hu₁.2))
          (mul_nonneg hb (sub_nonneg.mpr hu₂.2))
        have hw2_nn : 0 ≤ w₂ := add_nonneg (mul_nonneg ha hu₁.1) (mul_nonneg hb hu₂.1)
        have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; linarith
        have hw2_Icc : w₂ ∈ Icc (0 : ℝ) 1 := ⟨hw2_nn, by linarith⟩
        have h1sub : 1 - w₂ = w₁ := by linarith
        obtain ⟨s, hs, hs_eq⟩ : ∃ s ∈ S, w₁ • s = (a * (1 - u₁)) • s₁ + (b * (1 - u₂)) • s₂ := by
          rcases hw1_nn.eq_or_lt with h0 | hpos
          · have h10 : a * (1 - u₁) = 0 := by
              have ha1 : 0 ≤ a * (1 - u₁) := mul_nonneg ha (sub_nonneg.mpr hu₁.2)
              have hb1 : 0 ≤ b * (1 - u₂) := mul_nonneg hb (sub_nonneg.mpr hu₂.2)
              linarith
            have h20 : b * (1 - u₂) = 0 := by linarith
            exact ⟨s₁, hs₁, by rw [← h0, h10, h20]; simp⟩
          · refine ⟨(a * (1 - u₁) / w₁) • s₁ + (b * (1 - u₂) / w₁) • s₂, ?_, ?_⟩
            · exact hS_conv hs₁ hs₂
                (div_nonneg (mul_nonneg ha (sub_nonneg.mpr hu₁.2)) hw1_nn)
                (div_nonneg (mul_nonneg hb (sub_nonneg.mpr hu₂.2)) hw1_nn)
                (by rw [← add_div, div_self hpos.ne'])
            · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
                mul_div_cancel₀ _ hpos.ne']
        obtain ⟨t, ht, ht_eq⟩ : ∃ t ∈ T, w₂ • t = (a * u₁) • t₁ + (b * u₂) • t₂ := by
          rcases hw2_nn.eq_or_lt with h0 | hpos
          · have h10 : a * u₁ = 0 := by
              have ha2 : 0 ≤ a * u₁ := mul_nonneg ha hu₁.1
              have hb2 : 0 ≤ b * u₂ := mul_nonneg hb hu₂.1
              linarith
            have h20 : b * u₂ = 0 := by linarith
            exact ⟨t₁, ht₁, by rw [← h0, h10, h20]; simp⟩
          · refine ⟨(a * u₁ / w₂) • t₁ + (b * u₂ / w₂) • t₂, ?_, ?_⟩
            · exact hT_conv ht₁ ht₂
                (div_nonneg (mul_nonneg ha hu₁.1) hw2_nn)
                (div_nonneg (mul_nonneg hb hu₂.1) hw2_nn)
                (by rw [← add_div, div_self hpos.ne'])
            · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
                mul_div_cancel₀ _ hpos.ne']
        refine ⟨((s, t), w₂), ⟨⟨hs, ht⟩, hw2_Icc⟩, ?_⟩
        dsimp only
        rw [h1sub, hs_eq, ht_eq, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        abel
    · rintro _ ⟨⟨⟨s, t⟩, u⟩, ⟨⟨hs, ht⟩, hu⟩, rfl⟩
      exact convex_convexHull ℝ (S ∪ T) (subset_convexHull ℝ _ (Or.inl hs))
        (subset_convexHull ℝ _ (Or.inr ht)) (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  rw [heq]
  refine ((hS_comp.prod hT_comp).prod isCompact_Icc).image ?_
  fun_prop

private lemma mem_convexHull_union_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S T : Set E} (hS : Convex ℝ S) (hT : Convex ℝ T) (hS_ne : S.Nonempty) (hT_ne : T.Nonempty)
    {x : E} (hx : x ∈ convexHull ℝ (S ∪ T)) :
    ∃ s ∈ S, ∃ t ∈ T, ∃ a : ℝ, a ∈ Icc (0 : ℝ) 1 ∧ x = (1 - a) • s + a • t := by
  have hsub : convexHull ℝ (S ∪ T) ⊆
      {z : E | ∃ s ∈ S, ∃ t ∈ T, ∃ a : ℝ, a ∈ Icc (0 : ℝ) 1 ∧ z = (1 - a) • s + a • t} := by
    refine convexHull_min ?_ ?_
    · rintro z (hzS | hzT)
      · obtain ⟨t, ht⟩ := hT_ne
        exact ⟨z, hzS, t, ht, 0, left_mem_Icc.mpr zero_le_one, by simp⟩
      · obtain ⟨s, hs⟩ := hS_ne
        exact ⟨s, hs, z, hzT, 1, right_mem_Icc.mpr zero_le_one, by simp⟩
    · rintro x ⟨s₁, hs₁, t₁, ht₁, u₁, hu₁, rfl⟩ y ⟨s₂, hs₂, t₂, ht₂, u₂, hu₂, rfl⟩ a b ha hb hab
      let w₁ := a * (1 - u₁) + b * (1 - u₂)
      let w₂ := a * u₁ + b * u₂
      have hw1_nn : 0 ≤ w₁ := add_nonneg (mul_nonneg ha (sub_nonneg.mpr hu₁.2))
        (mul_nonneg hb (sub_nonneg.mpr hu₂.2))
      have hw2_nn : 0 ≤ w₂ := add_nonneg (mul_nonneg ha hu₁.1) (mul_nonneg hb hu₂.1)
      have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; linarith
      obtain ⟨s, hs, hs_eq⟩ : ∃ s ∈ S, w₁ • s = (a * (1 - u₁)) • s₁ + (b * (1 - u₂)) • s₂ := by
        rcases hw1_nn.eq_or_lt with h0 | hpos
        · have h10 : a * (1 - u₁) = 0 := by
            have := mul_nonneg ha (sub_nonneg.mpr hu₁.2)
            have := mul_nonneg hb (sub_nonneg.mpr hu₂.2); linarith
          have h20 : b * (1 - u₂) = 0 := by linarith
          exact ⟨s₁, hs₁, by rw [← h0, h10, h20]; simp⟩
        · refine ⟨(a * (1 - u₁) / w₁) • s₁ + (b * (1 - u₂) / w₁) • s₂, ?_, ?_⟩
          · exact hS hs₁ hs₂ (div_nonneg (mul_nonneg ha (sub_nonneg.mpr hu₁.2)) hw1_nn)
              (div_nonneg (mul_nonneg hb (sub_nonneg.mpr hu₂.2)) hw1_nn)
              (by rw [← add_div, div_self hpos.ne'])
          · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
              mul_div_cancel₀ _ hpos.ne']
      obtain ⟨t, ht, ht_eq⟩ : ∃ t ∈ T, w₂ • t = (a * u₁) • t₁ + (b * u₂) • t₂ := by
        rcases hw2_nn.eq_or_lt with h0 | hpos
        · have h10 : a * u₁ = 0 := by
            have := mul_nonneg ha hu₁.1; have := mul_nonneg hb hu₂.1; linarith
          have h20 : b * u₂ = 0 := by linarith
          exact ⟨t₁, ht₁, by rw [← h0, h10, h20]; simp⟩
        · refine ⟨(a * u₁ / w₂) • t₁ + (b * u₂ / w₂) • t₂, ?_, ?_⟩
          · exact hT ht₁ ht₂ (div_nonneg (mul_nonneg ha hu₁.1) hw2_nn)
              (div_nonneg (mul_nonneg hb hu₂.1) hw2_nn)
              (by rw [← add_div, div_self hpos.ne'])
          · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
              mul_div_cancel₀ _ hpos.ne']
      refine ⟨s, hs, t, ht, w₂, ⟨hw2_nn, by linarith⟩, ?_⟩
      rw [show 1 - w₂ = w₁ by linarith, hs_eq, ht_eq, smul_add, smul_add,
        smul_smul, smul_smul, smul_smul, smul_smul]
      abel
  exact hsub hx

private lemma extremePoint_mem_union_of_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C S T : Set E} {x : E} (hx : x ∈ C.extremePoints ℝ)
    (hSC : S ⊆ C) (hTC : T ⊆ C) (hS : Convex ℝ S) (hT : Convex ℝ T)
    (hxST : x ∈ convexHull ℝ (S ∪ T)) : x ∈ S ∨ x ∈ T := by
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · rw [empty_union, hT.convexHull_eq] at hxST; exact Or.inr hxST
  rcases T.eq_empty_or_nonempty with rfl | hT_ne
  · rw [union_empty, hS.convexHull_eq] at hxST; exact Or.inl hxST
  obtain ⟨s, hs, t, ht, a, ha, hxeq⟩ := mem_convexHull_union_of_convex hS hT hS_ne hT_ne hxST
  rcases ha.1.eq_or_lt with rfl | ha_pos
  · simp only [sub_zero, one_smul, zero_smul, add_zero] at hxeq; exact Or.inl (hxeq ▸ hs)
  rcases ha.2.eq_or_lt with rfl | ha_lt
  · simp only [sub_self, zero_smul, one_smul, zero_add] at hxeq; exact Or.inr (hxeq ▸ ht)
  have hmem : x ∈ openSegment ℝ s t := ⟨1 - a, a, sub_pos.mpr ha_lt, ha_pos, sub_add_cancel 1 a, hxeq.symm⟩
  have hst : s = x := hx.2 (hSC hs) (hTC ht) hmem
  exact Or.inl (hst ▸ hs)

private lemma isCompact_convexHull_biUnion {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {ι : Type*} (s : Finset ι) (K : ι → Set E)
    (hcomp : ∀ i ∈ s, IsCompact (K i)) (hconv : ∀ i ∈ s, Convex ℝ (K i)) :
    IsCompact (convexHull ℝ (⋃ i ∈ s, K i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h1 : IsCompact (K a) := hcomp a (Finset.mem_insert_self a t)
    have h2 : Convex ℝ (K a) := hconv a (Finset.mem_insert_self a t)
    have h3 : IsCompact (convexHull ℝ (⋃ i ∈ t, K i)) :=
      ih (fun i hi => hcomp i (Finset.mem_insert_of_mem hi))
        (fun i hi => hconv i (Finset.mem_insert_of_mem hi))
    have heq : convexHull ℝ (⋃ i ∈ insert a t, K i) =
        convexHull ℝ (K a ∪ convexHull ℝ (⋃ i ∈ t, K i)) := by
      have hunion : (⋃ i ∈ insert a t, K i) = K a ∪ (⋃ i ∈ t, K i) := by
        ext z; simp
      rw [hunion]
      apply Subset.antisymm
      · refine convexHull_mono (union_subset_union_right _ (subset_convexHull ℝ _))
      · refine convexHull_min ?_ (convex_convexHull ℝ _)
        refine union_subset ((subset_union_left).trans (subset_convexHull ℝ _)) ?_
        exact convexHull_mono subset_union_right
    rw [heq]
    exact isCompact_convexHull_union h1 h2 h3 (convex_convexHull ℝ _)

private lemma extremePoint_mem_biUnion_of_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} (s : Finset ι) {C : Set E} (hC : Convex ℝ C) (K : ι → Set E) {x : E}
    (hx : x ∈ C.extremePoints ℝ)
    (hsub : ∀ i ∈ s, K i ⊆ C) (hconv : ∀ i ∈ s, Convex ℝ (K i))
    (hxK : x ∈ convexHull ℝ (⋃ i ∈ s, K i)) : ∃ i ∈ s, x ∈ K i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hxK
  | insert a t ha ih =>
    have heq : convexHull ℝ (⋃ i ∈ insert a t, K i) =
        convexHull ℝ (K a ∪ convexHull ℝ (⋃ i ∈ t, K i)) := by
      have hunion : (⋃ i ∈ insert a t, K i) = K a ∪ (⋃ i ∈ t, K i) := by ext z; simp
      rw [hunion]
      apply Subset.antisymm
      · exact convexHull_mono (union_subset_union_right _ (subset_convexHull ℝ _))
      · refine convexHull_min ?_ (convex_convexHull ℝ _)
        exact union_subset (subset_union_left.trans (subset_convexHull ℝ _))
          (convexHull_mono subset_union_right)
    rw [heq] at hxK
    have hK_t_sub : convexHull ℝ (⋃ i ∈ t, K i) ⊆ C := by
      refine convexHull_min ?_ hC
      intro z hz
      simp only [mem_iUnion, exists_prop] at hz
      obtain ⟨i, hi, hzi⟩ := hz
      exact hsub i (Finset.mem_insert_of_mem hi) hzi
    rcases extremePoint_mem_union_of_convexHull hx (hsub a (Finset.mem_insert_self a t))
        hK_t_sub (hconv a (Finset.mem_insert_self a t)) (convex_convexHull ℝ _) hxK with hxa | hxt
    · exact ⟨a, Finset.mem_insert_self a t, hxa⟩
    · obtain ⟨i, hi, hxi⟩ := ih (fun i hi => hsub i (Finset.mem_insert_of_mem hi))
        (fun i hi => hconv i (Finset.mem_insert_of_mem hi)) hxt
      exact ⟨i, Finset.mem_insert_of_mem hi, hxi⟩

omit [SeparableSpace B] in
private lemma weak_eval_continuous (l : StrongDual ℝ B) :
    Continuous (fun z : WeakSpace ℝ B => l ((toWeakSpace ℝ B).symm z)) :=
  WeakBilin.eval_continuous (topDualPairing ℝ B).flip l

omit [SeparableSpace B] in
/-- Milman's converse to the Krein-Milman theorem in `WeakSpace ℝ B`. -/
private lemma milman_converse {C A : Set (WeakSpace ℝ B)}
    (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    (hA_comp : IsCompact A) (hAC : A ⊆ C) (hCA : closure (convexHull ℝ A) = C) :
    C.extremePoints ℝ ⊆ A := by
  intro x hx
  by_contra hxA
  have hsep : ∀ a ∈ A, ∃ (l : StrongDual ℝ B) (r : ℝ),
      l ((toWeakSpace ℝ B).symm a) < r ∧ r < l ((toWeakSpace ℝ B).symm x) := by
    intro a ha
    have hne : (toWeakSpace ℝ B).symm a ≠ (toWeakSpace ℝ B).symm x := by
      intro heq
      exact hxA ((toWeakSpace ℝ B).symm.injective heq ▸ ha)
    obtain ⟨l, hl⟩ := geometric_hahn_banach_point_point hne
    exact ⟨l, (l ((toWeakSpace ℝ B).symm a) + l ((toWeakSpace ℝ B).symm x)) / 2,
      by linarith, by linarith⟩
  choose l r hl_lt hr_lt using hsep
  let U : ∀ a ∈ A, Set (WeakSpace ℝ B) := fun a ha => {z | l a ha ((toWeakSpace ℝ B).symm z) < r a ha}
  let W : ∀ a ∈ A, Set (WeakSpace ℝ B) := fun a ha => {z | l a ha ((toWeakSpace ℝ B).symm z) ≤ r a ha}
  have hU_open : ∀ a (ha : a ∈ A), IsOpen (U a ha) := fun a ha =>
    isOpen_lt (weak_eval_continuous (l a ha)) continuous_const
  have hcov : A ⊆ ⋃ (a : ↥A), U a.1 a.2 := by
    intro a ha
    exact mem_iUnion.mpr ⟨⟨a, ha⟩, hl_lt a ha⟩
  obtain ⟨s, hs⟩ := hA_comp.elim_finite_subcover (fun a : ↥A => U a.1 a.2)
    (fun a => hU_open a.1 a.2) hcov
  let K : ↥A → Set (WeakSpace ℝ B) := fun a => closure (convexHull ℝ (A ∩ W a.1 a.2))
  have hK_conv : ∀ a : ↥A, Convex ℝ (K a) := fun a => (convex_convexHull ℝ _).closure
  have hK_subC : ∀ a : ↥A, K a ⊆ C := fun a =>
    closure_minimal (convexHull_min (inter_subset_left.trans hAC) hC_conv) hC_comp.isClosed
  have hK_comp : ∀ a : ↥A, IsCompact (K a) := fun a =>
    hC_comp.of_isClosed_subset isClosed_closure (hK_subC a)
  have hW_cl : ∀ a : ↥A, IsClosed (W a.1 a.2) := fun a =>
    isClosed_le (weak_eval_continuous (l a.1 a.2)) continuous_const
  have hW_conv : ∀ a : ↥A, Convex ℝ (W a.1 a.2) := by
    intro a y hy z hz u v hu hv huv
    change l a.1 a.2 ((toWeakSpace ℝ B).symm (u • y + v • z)) ≤ r a.1 a.2
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc u * l a.1 a.2 ((toWeakSpace ℝ B).symm y) + v * l a.1 a.2 ((toWeakSpace ℝ B).symm z)
        ≤ u * r a.1 a.2 + v * r a.1 a.2 :=
          add_le_add (mul_le_mul_of_nonneg_left hy hu) (mul_le_mul_of_nonneg_left hz hv)
      _ = (u + v) * r a.1 a.2 := by ring
      _ = r a.1 a.2 := by rw [huv, one_mul]
  have hK_subW : ∀ a : ↥A, K a ⊆ W a.1 a.2 := fun a =>
    closure_minimal (convexHull_min inter_subset_right (hW_conv a)) (hW_cl a)
  have hA_sub : A ⊆ ⋃ a ∈ s, K a := by
    intro a ha
    have haU := hs ha
    simp only [mem_iUnion, exists_prop] at haU ⊢
    obtain ⟨b, hbs, hab⟩ := haU
    have habW : a ∈ W b.1 b.2 := le_of_lt (show l b.1 b.2 ((toWeakSpace ℝ B).symm a) < r b.1 b.2 from hab)
    refine ⟨b, hbs, subset_closure (subset_convexHull ℝ _ ⟨ha, habW⟩)⟩
  have hHull_comp : IsCompact (convexHull ℝ (⋃ a ∈ s, K a)) :=
    isCompact_convexHull_biUnion s K (fun a _ => hK_comp a) (fun a _ => hK_conv a)
  have hC_sub : C ⊆ convexHull ℝ (⋃ a ∈ s, K a) := by
    rw [← hCA]
    exact closure_minimal (convexHull_mono hA_sub) hHull_comp.isClosed
  have hxK : x ∈ convexHull ℝ (⋃ a ∈ s, K a) := hC_sub hx.1
  obtain ⟨a, _, hxa⟩ := extremePoint_mem_biUnion_of_convexHull s hC_conv K hx
    (fun b _ => hK_subC b) (fun b _ => hK_conv b) hxK
  have hle : l a.1 a.2 ((toWeakSpace ℝ B).symm x) ≤ r a.1 a.2 := hK_subW a hxa
  linarith [hr_lt a.1 a.2]

/-- Dentability lemma (Namioka-Asplund 1967) in a separable Banach space `B`. -/
private lemma dentability_slice {C : Set (WeakSpace ℝ B)}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    (hC_bdd : ∀ x ∈ C, ‖(toWeakSpace ℝ B).symm x‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Λ : StrongDual ℝ B) (M δ : ℝ), 0 < δ ∧
      (∀ x ∈ C, Λ ((toWeakSpace ℝ B).symm x) ≤ M) ∧
      (∀ η > 0, ∃ x ∈ C, M - η < Λ ((toWeakSpace ℝ B).symm x)) ∧
      ∀ x ∈ C, ∀ y ∈ C,
        M - 2 * δ < Λ ((toWeakSpace ℝ B).symm x) →
        M - 2 * δ < Λ ((toWeakSpace ℝ B).symm y) →
        ‖(toWeakSpace ℝ B).symm x - (toWeakSpace ℝ B).symm y‖ < ε := by
  have : LocallyConvexSpace ℝ (WeakSpace ℝ B) :=
    inferInstanceAs (LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℝ B).flip))
  let Eext : Set (WeakSpace ℝ B) := closure (C.extremePoints ℝ)
  have hEext_sub : Eext ⊆ C := closure_minimal extremePoints_subset hC_comp.isClosed
  have hEext_comp : IsCompact Eext := hC_comp.of_isClosed_subset isClosed_closure hEext_sub
  have hEext_ne : Eext.Nonempty := (hC_comp.extremePoints_nonempty hC_ne).mono subset_closure
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense B
  have hD_ne : D.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, dense_iff_closure_eq, closure_empty] at hD_dense
    exact (univ_nonempty (α := B)).ne_empty hD_dense.symm
  let ballSet : ↥D → Set (WeakSpace ℝ B) := fun d =>
    (toWeakSpace ℝ B) '' Metric.closedBall d.1 (ε / 8)
  have hball_cl : ∀ d : ↥D, IsClosed (ballSet d) := by
    intro d
    have hcb : IsClosed (Metric.closedBall d.1 (ε / 8)) := Metric.isClosed_closedBall
    have hconv : Convex ℝ (Metric.closedBall d.1 (ε / 8)) := convex_closedBall d.1 (ε / 8)
    have hcl := hconv.toWeakSpace_closure ℝ
    rw [hcb.closure_eq] at hcl
    rw [show ballSet d = closure (ballSet d) from hcl]
    exact isClosed_closure
  have hball_conv : ∀ d : ↥D, Convex ℝ (ballSet d) := fun d =>
    (convex_closedBall d.1 (ε / 8)).linear_image (toWeakSpace ℝ B).toLinearMap
  have hcov : (univ : Set ↥Eext) = ⋃ d : ↥D, ((↑) : ↥Eext → WeakSpace ℝ B) ⁻¹' (ballSet d) := by
    ext ⟨z, hz⟩
    simp only [mem_univ, mem_iUnion, mem_preimage, true_iff]
    have hball_open : IsOpen (Metric.ball ((toWeakSpace ℝ B).symm z) (ε / 8)) := Metric.isOpen_ball
    have hball_ne : (Metric.ball ((toWeakSpace ℝ B).symm z) (ε / 8)).Nonempty :=
      Metric.nonempty_ball.mpr (by positivity)
    obtain ⟨d, hdB, hdD⟩ := hD_dense.inter_open_nonempty _ hball_open hball_ne
    refine ⟨⟨d, hdD⟩, (toWeakSpace ℝ B).symm z, ?_, (toWeakSpace ℝ B).apply_symm_apply z⟩
    rw [Metric.mem_closedBall, dist_comm]
    exact le_of_lt (Metric.mem_ball.mp hdB)
  have : CompactSpace ↥Eext := isCompact_iff_compactSpace.mp hEext_comp
  have : BaireSpace ↥Eext := BaireSpace.of_t2Space_locallyCompactSpace
  have : Countable ↥D := hD_cnt.to_subtype
  have hcl_sub : ∀ d : ↥D, IsClosed (((↑) : ↥Eext → WeakSpace ℝ B) ⁻¹' (ballSet d)) := fun d =>
    (hball_cl d).preimage continuous_subtype_val
  have hsome_int : ∃ d : ↥D, (interior (((↑) : ↥Eext → WeakSpace ℝ B) ⁻¹' (ballSet d))).Nonempty := by
    by_contra h
    push Not at h
    have hdense_compl : Dense (⋂ d : ↥D, (((↑) : ↥Eext → WeakSpace ℝ B) ⁻¹' (ballSet d))ᶜ) := by
      refine dense_iInter_of_isOpen (fun d => (hcl_sub d).isOpen_compl) fun d => ?_
      intro x
      rw [closure_compl, h d, compl_empty]
      exact mem_univ x
    have hcompl_eq : (⋂ d : ↥D, (((↑) : ↥Eext → WeakSpace ℝ B) ⁻¹' (ballSet d))ᶜ) = ∅ := by
      rw [← compl_iUnion, ← hcov, compl_univ]
    rw [hcompl_eq, dense_iff_closure_eq, closure_empty] at hdense_compl
    have : Nonempty ↥Eext := hEext_ne.to_subtype
    exact univ_nonempty.ne_empty hdense_compl.symm
  obtain ⟨d₀, ⟨⟨z₀, hz₀⟩, hz₀_int⟩⟩ := hsome_int
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp
    (isOpen_interior (s := ((↑) : ↥Eext → WeakSpace ℝ B) ⁻¹' (ballSet d₀)))
  have hz₀U : z₀ ∈ U := by
    have : (⟨z₀, hz₀⟩ : ↥Eext) ∈ ((↑) : ↥Eext → WeakSpace ℝ B) ⁻¹' U := hU_eq.symm ▸ hz₀_int
    exact this
  have hEU_sub : Eext ∩ U ⊆ ballSet d₀ := by
    intro w ⟨hwE, hwU⟩
    have hw_int : (⟨w, hwE⟩ : ↥Eext) ∈ interior (((↑) : ↥Eext → WeakSpace ℝ B) ⁻¹' (ballSet d₀)) := by
      rw [← hU_eq]; exact hwU
    have hmem : (⟨w, hwE⟩ : ↥Eext) ∈ ((↑) : ↥Eext → WeakSpace ℝ B) ⁻¹' (ballSet d₀) :=
      interior_subset hw_int
    exact hmem
  let C₁ : Set (WeakSpace ℝ B) := closure (convexHull ℝ (Eext \ U))
  let C₂ : Set (WeakSpace ℝ B) := closure (convexHull ℝ (Eext ∩ U))
  have hC₁_conv : Convex ℝ C₁ := (convex_convexHull ℝ _).closure
  have hC₂_conv : Convex ℝ C₂ := (convex_convexHull ℝ _).closure
  have hC₁_subC : C₁ ⊆ C := closure_minimal (convexHull_min (sdiff_subset.trans hEext_sub) hC_conv) hC_comp.isClosed
  have hC₂_subC : C₂ ⊆ C := closure_minimal (convexHull_min (inter_subset_left.trans hEext_sub) hC_conv) hC_comp.isClosed
  have hC₁_comp : IsCompact C₁ := hC_comp.of_isClosed_subset isClosed_closure hC₁_subC
  have hC₂_comp : IsCompact C₂ := hC_comp.of_isClosed_subset isClosed_closure hC₂_subC
  have hC₂_subB : C₂ ⊆ ballSet d₀ :=
    closure_minimal (convexHull_min hEU_sub (hball_conv d₀)) (hball_cl d₀)
  have hC₂_ne : C₂.Nonempty := ⟨z₀, subset_closure (subset_convexHull ℝ _ ⟨hz₀, hz₀U⟩)⟩
  have hC₁_ne_C : C₁ ≠ C := by
    intro heq
    have hcomp_diff : IsCompact (Eext \ U) := hEext_comp.diff hU_open
    have hmil := milman_converse hC_comp hC_conv hcomp_diff (sdiff_subset.trans hEext_sub) heq
    have hsub_cl : Eext ⊆ Eext \ U :=
      closure_minimal hmil hcomp_diff.isClosed
    exact (hsub_cl hz₀).2 hz₀U
  have hC_eq_hull : C = convexHull ℝ (C₁ ∪ C₂) := by
    apply Subset.antisymm
    · rw [← closure_convexHull_extremePoints hC_comp hC_conv]
      have hhull_comp : IsCompact (convexHull ℝ (C₁ ∪ C₂)) :=
        isCompact_convexHull_union hC₁_comp hC₁_conv hC₂_comp hC₂_conv
      refine closure_minimal (convexHull_min ?_ (convex_convexHull ℝ _)) hhull_comp.isClosed
      intro w hw
      have hwE : w ∈ Eext := subset_closure hw
      by_cases hwU : w ∈ U
      · exact subset_convexHull ℝ _ (Or.inr (subset_closure (subset_convexHull ℝ _ ⟨hwE, hwU⟩)))
      · exact subset_convexHull ℝ _ (Or.inl (subset_closure (subset_convexHull ℝ _ ⟨hwE, hwU⟩)))
    · exact convexHull_min (union_subset hC₁_subC hC₂_subC) hC_conv
  have hnot_sub : ¬ C ⊆ C₁ := fun h => hC₁_ne_C (Subset.antisymm hC₁_subC h)
  obtain ⟨w₀, hw₀C, hw₀C₁⟩ := not_subset.mp hnot_sub
  -- Norm-closed convex separation in B yields Λ : StrongDual ℝ B!
  let C₁B : Set B := (toWeakSpace ℝ B).symm '' C₁
  have hC₁B_conv : Convex ℝ C₁B := hC₁_conv.linear_image (toWeakSpace ℝ B).symm.toLinearMap
  have hC₁B_cl : IsClosed C₁B := by
    have heq : C₁B = (toWeakSpaceCLM ℝ B) ⁻¹' C₁ := by
      ext v
      simp only [C₁B, mem_image, mem_preimage]
      constructor
      · rintro ⟨z, hz, rfl⟩
        change (toWeakSpace ℝ B) ((toWeakSpace ℝ B).symm z) ∈ C₁
        rwa [(toWeakSpace ℝ B).apply_symm_apply]
      · intro hv
        exact ⟨toWeakSpace ℝ B v, hv, (toWeakSpace ℝ B).symm_apply_apply v⟩
    rw [heq]
    exact isClosed_closure.preimage (toWeakSpaceCLM ℝ B).continuous
  have hw₀_not : (toWeakSpace ℝ B).symm w₀ ∉ C₁B := by
    rintro ⟨z, hz, heq⟩
    exact hw₀C₁ ((toWeakSpace ℝ B).symm.injective heq ▸ hz)
  obtain ⟨Λ, β, hΛC₁, hβw₀⟩ := geometric_hahn_banach_closed_point hC₁B_conv hC₁B_cl hw₀_not
  have hΛ_cont : Continuous (fun z : WeakSpace ℝ B => Λ ((toWeakSpace ℝ B).symm z)) :=
    weak_eval_continuous Λ
  obtain ⟨zmax, hzmaxC, hzmax⟩ := hC_comp.exists_isMaxOn hC_ne hΛ_cont.continuousOn
  let M : ℝ := Λ ((toWeakSpace ℝ B).symm zmax)
  have hleM : ∀ x ∈ C, Λ ((toWeakSpace ℝ B).symm x) ≤ M := fun x hx => hzmax hx
  have hβ_lt_M : β < M := lt_of_lt_of_le hβw₀ (hleM w₀ hw₀C)
  let δ : ℝ := (M - β) * ε / 32
  have hδ_pos : 0 < δ := by
    have : 0 < M - β := sub_pos.mpr hβ_lt_M
    positivity
  refine ⟨Λ, M, δ, hδ_pos, hleM, fun η hη => ⟨zmax, hzmaxC, by linarith⟩, ?_⟩
  intro x hxC y hyC hxS hyS
  have hclose : ∀ z ∈ C, M - 2 * δ < Λ ((toWeakSpace ℝ B).symm z) →
      ∃ c₂ ∈ C₂, ‖(toWeakSpace ℝ B).symm z - (toWeakSpace ℝ B).symm c₂‖ < ε / 4 := by
    intro z hzC hzS
    rcases C₁.eq_empty_or_nonempty with hC₁_emp | hC₁_ne
    · have hzC₂ : z ∈ C₂ := by
        rw [hC_eq_hull, hC₁_emp, empty_union, hC₂_conv.convexHull_eq] at hzC
        exact hzC
      exact ⟨z, hzC₂, by simp [hε]⟩
    · have hzH : z ∈ convexHull ℝ (C₁ ∪ C₂) := hC_eq_hull ▸ hzC
      obtain ⟨c₁, hc₁, c₂, hc₂, t, ht, hzeq⟩ :=
        mem_convexHull_union_of_convex hC₁_conv hC₂_conv hC₁_ne hC₂_ne hzH
      have hc₁_lt : Λ ((toWeakSpace ℝ B).symm c₁) < β :=
        hΛC₁ ((toWeakSpace ℝ B).symm c₁) ⟨c₁, hc₁, rfl⟩
      have hc₂_le : Λ ((toWeakSpace ℝ B).symm c₂) ≤ M := hleM c₂ (hC₂_subC hc₂)
      have hΛz : Λ ((toWeakSpace ℝ B).symm z) =
          (1 - t) * Λ ((toWeakSpace ℝ B).symm c₁) + t * Λ ((toWeakSpace ℝ B).symm c₂) := by
        rw [hzeq, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
          smul_eq_mul, smul_eq_mul]
      have h1mt_lt : (1 - t) * (M - β) < 2 * δ := by
        have h1 : (1 - t) * Λ ((toWeakSpace ℝ B).symm c₁) ≤ (1 - t) * β :=
          mul_le_mul_of_nonneg_left hc₁_lt.le (sub_nonneg.mpr ht.2)
        have h2 : t * Λ ((toWeakSpace ℝ B).symm c₂) ≤ t * M :=
          mul_le_mul_of_nonneg_left hc₂_le ht.1
        linarith
      have h1mt_bound : 1 - t < ε / 16 := by
        have hpos : 0 < M - β := sub_pos.mpr hβ_lt_M
        have h2δ : 2 * δ = (M - β) * (ε / 16) := by dsimp [δ]; ring
        rw [h2δ] at h1mt_lt
        nlinarith
      refine ⟨c₂, hc₂, ?_⟩
      have hdiff : (toWeakSpace ℝ B).symm z - (toWeakSpace ℝ B).symm c₂ =
          (1 - t) • ((toWeakSpace ℝ B).symm c₁ - (toWeakSpace ℝ B).symm c₂) := by
        rw [hzeq, map_add, map_smul, map_smul, smul_sub, sub_smul, one_smul, sub_smul, one_smul]
        abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      have hnorm2 : ‖(toWeakSpace ℝ B).symm c₁ - (toWeakSpace ℝ B).symm c₂‖ ≤ 2 := by
        calc ‖(toWeakSpace ℝ B).symm c₁ - (toWeakSpace ℝ B).symm c₂‖
            ≤ ‖(toWeakSpace ℝ B).symm c₁‖ + ‖(toWeakSpace ℝ B).symm c₂‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (hC_bdd c₁ (hC₁_subC hc₁)) (hC_bdd c₂ (hC₂_subC hc₂))
          _ = 2 := by norm_num
      calc (1 - t) * ‖(toWeakSpace ℝ B).symm c₁ - (toWeakSpace ℝ B).symm c₂‖
          ≤ (1 - t) * 2 := mul_le_mul_of_nonneg_left hnorm2 (sub_nonneg.mpr ht.2)
        _ < (ε / 16) * 2 := by linarith
        _ < ε / 4 := by linarith
  obtain ⟨cx, hcxC₂, hxcx⟩ := hclose x hxC hxS
  obtain ⟨cy, hcyC₂, hycy⟩ := hclose y hyC hyS
  obtain ⟨bx, hbx, hbx_eq⟩ := hC₂_subB hcxC₂
  obtain ⟨by_, hby, hby_eq⟩ := hC₂_subB hcyC₂
  have hcx_eq : (toWeakSpace ℝ B).symm cx = bx := by
    rw [← hbx_eq, (toWeakSpace ℝ B).symm_apply_apply]
  have hcy_eq : (toWeakSpace ℝ B).symm cy = by_ := by
    rw [← hby_eq, (toWeakSpace ℝ B).symm_apply_apply]
  have hcxcy : ‖(toWeakSpace ℝ B).symm cx - (toWeakSpace ℝ B).symm cy‖ ≤ ε / 4 := by
    rw [hcx_eq, hcy_eq, ← dist_eq_norm]
    calc dist bx by_ ≤ dist bx d₀.1 + dist d₀.1 by_ := dist_triangle _ _ _
      _ = dist bx d₀.1 + dist by_ d₀.1 := by rw [dist_comm d₀.1 by_]
      _ ≤ ε / 8 + ε / 8 := add_le_add (Metric.mem_closedBall.mp hbx) (Metric.mem_closedBall.mp hby)
      _ = ε / 4 := by ring
  calc ‖(toWeakSpace ℝ B).symm x - (toWeakSpace ℝ B).symm y‖
      = ‖((toWeakSpace ℝ B).symm x - (toWeakSpace ℝ B).symm cx) +
          ((toWeakSpace ℝ B).symm cx - (toWeakSpace ℝ B).symm cy) +
          ((toWeakSpace ℝ B).symm cy - (toWeakSpace ℝ B).symm y)‖ := by
        congr 1; abel
    _ ≤ ‖(toWeakSpace ℝ B).symm x - (toWeakSpace ℝ B).symm cx‖ +
        ‖(toWeakSpace ℝ B).symm cx - (toWeakSpace ℝ B).symm cy‖ +
        ‖(toWeakSpace ℝ B).symm cy - (toWeakSpace ℝ B).symm y‖ := by
        calc _ ≤ ‖((toWeakSpace ℝ B).symm x - (toWeakSpace ℝ B).symm cx) +
              ((toWeakSpace ℝ B).symm cx - (toWeakSpace ℝ B).symm cy)‖ +
              ‖(toWeakSpace ℝ B).symm cy - (toWeakSpace ℝ B).symm y‖ := norm_add_le _ _
          _ ≤ _ := by gcongr; exact norm_add_le _ _
    _ = ‖(toWeakSpace ℝ B).symm x - (toWeakSpace ℝ B).symm cx‖ +
        ‖(toWeakSpace ℝ B).symm cx - (toWeakSpace ℝ B).symm cy‖ +
        ‖(toWeakSpace ℝ B).symm y - (toWeakSpace ℝ B).symm cy‖ := by
        rw [norm_sub_rev ((toWeakSpace ℝ B).symm cy)]
    _ < ε / 4 + ε / 4 + ε / 4 := by linarith
    _ < ε := by linarith

/-- Ryll-Nardzewski fixed point theorem (Namioka-Asplund 1967) for a linear isometric group action
on a nonempty weakly compact convex subset of a separable Banach space `B`. -/
private lemma ryll_nardzewski_fixed_point {H : Type*} [Group H]
    (T : H → B →L[ℝ] B) (hT_one : ∀ x, T 1 x = x)
    (hT_mul : ∀ g₁ g₂ x, T (g₁ * g₂) x = T g₁ (T g₂ x))
    (hT_iso : ∀ h x, ‖T h x‖ = ‖x‖)
    {K : Set (WeakSpace ℝ B)} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) (hK_bdd : ∀ x ∈ K, ‖(toWeakSpace ℝ B).symm x‖ ≤ 1)
    (hK_inv : ∀ h x, x ∈ K → WeakSpace.map (T h) x ∈ K) :
    ∃ x ∈ K, ∀ h, WeakSpace.map (T h) x = x := by
  let S : Set (Set (WeakSpace ℝ B)) :=
    {C | C ⊆ K ∧ C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      ∀ h x, x ∈ C → WeakSpace.map (T h) x ∈ C}
  have hZorn : ∃ C ∈ S, ∀ C' ∈ S, C' ⊆ C → C' = C := by
    obtain ⟨C, hCS, hmin⟩ := zorn_superset S fun c hc hchain => by
      rcases c.eq_empty_or_nonempty with rfl | hc_ne
      · exact ⟨K, ⟨Subset.rfl, hK_ne, hK_comp.isClosed, hK_conv, hK_inv⟩, fun _ h => False.elim h⟩
      · refine ⟨⋂₀ c, ⟨?_, ?_, ?_, ?_, ?_⟩, fun C hC => sInter_subset_of_mem hC⟩
        · obtain ⟨C₀, hC₀⟩ := hc_ne
          exact (sInter_subset_of_mem hC₀).trans (hc hC₀).1
        · have : Nonempty c := hc_ne.to_subtype
          rw [sInter_eq_iInter]
          refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
            (fun C : c => C.1) ?_ (fun C => (hc C.2).2.1)
            (fun C => hK_comp.of_isClosed_subset (hc C.2).2.2.1 (hc C.2).1)
            (fun C => (hc C.2).2.2.1)
          intro C₁ C₂
          rcases hchain.total C₁.2 C₂.2 with h12 | h21
          · exact ⟨C₁, Subset.rfl, h12⟩
          · exact ⟨C₂, h21, Subset.rfl⟩
        · exact isClosed_sInter fun C hC => (hc hC).2.2.1
        · exact convex_sInter fun C hC => (hc hC).2.2.2.1
        · intro h x hx C hC
          exact (hc hC).2.2.2.2 h x (hx C hC)
    exact ⟨C, hCS, fun C' hC' hsub => Subset.antisymm hsub (hmin hC' hsub)⟩
  obtain ⟨K₀, ⟨hK₀K, hK₀_ne, hK₀_cl, hK₀_conv, hK₀_inv⟩, hK₀_min⟩ := hZorn
  have hK₀_comp : IsCompact K₀ := hK_comp.of_isClosed_subset hK₀_cl hK₀K
  obtain ⟨x₀, hx₀⟩ := hK₀_ne
  refine ⟨x₀, hK₀K hx₀, fun h => ?_⟩
  have hsing : ∀ y ∈ K₀, y = x₀ := by
    intro y₀ hy₀
    by_contra hne
    have hneB : (toWeakSpace ℝ B).symm x₀ ≠ (toWeakSpace ℝ B).symm y₀ := fun h =>
      hne ((toWeakSpace ℝ B).symm.injective h).symm
    let ε : ℝ := ‖(toWeakSpace ℝ B).symm x₀ - (toWeakSpace ℝ B).symm y₀‖
    have hε : 0 < ε := norm_sub_pos_iff.mpr hneB
    obtain ⟨Λ, M, δ, hδ_pos, hleM, hsupM, hslice⟩ :=
      dentability_slice ⟨x₀, hx₀⟩ hK₀_comp hK₀_conv (fun z hz => hK_bdd z (hK₀K hz)) hε
    let w : WeakSpace ℝ B := (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • y₀
    have hwK₀ : w ∈ K₀ := hK₀_conv hx₀ hy₀ (by norm_num) (by norm_num) (by norm_num)
    let orbW : Set (WeakSpace ℝ B) := {z | ∃ g : H, z = WeakSpace.map (T g) w}
    let Cw : Set (WeakSpace ℝ B) := closure (convexHull ℝ orbW)
    have horb_sub : orbW ⊆ K₀ := by
      rintro _ ⟨g, rfl⟩
      exact hK₀_inv g w hwK₀
    have hCw_sub : Cw ⊆ K₀ := closure_minimal (convexHull_min horb_sub hK₀_conv) hK₀_cl
    have hCw_ne : Cw.Nonempty := ⟨w, subset_closure (subset_convexHull ℝ _ ⟨1, by
      apply (toWeakSpace ℝ B).symm.injective
      change (toWeakSpace ℝ B).symm w = T 1 ((toWeakSpace ℝ B).symm w)
      exact (hT_one _).symm⟩)⟩
    have hCw_inv : ∀ g x, x ∈ Cw → WeakSpace.map (T g) x ∈ Cw := by
      intro g x hx
      have hmaps : MapsTo (WeakSpace.map (T g)) (convexHull ℝ orbW) Cw := by
        have hconv_pre : Convex ℝ (WeakSpace.map (T g) ⁻¹' Cw) :=
          (convex_convexHull ℝ orbW).closure.linear_preimage (WeakSpace.map (T g)).toLinearMap
        refine convexHull_min ?_ hconv_pre
        rintro _ ⟨g', rfl⟩
        refine subset_closure (subset_convexHull ℝ _ ⟨g * g', ?_⟩)
        apply (toWeakSpace ℝ B).symm.injective
        change T g (T g' ((toWeakSpace ℝ B).symm w)) = T (g * g') ((toWeakSpace ℝ B).symm w)
        exact (hT_mul g g' _).symm
      exact hmaps.closure_left (WeakSpace.map (T g)).continuous isClosed_closure hx
    have hCw_eq : Cw = K₀ :=
      hK₀_min Cw ⟨hCw_sub.trans hK₀K, hCw_ne, isClosed_closure,
        (convex_convexHull ℝ _).closure, hCw_inv⟩ hCw_sub
    have hex_g : ∃ g : H, M - δ < Λ ((toWeakSpace ℝ B).symm (WeakSpace.map (T g) w)) := by
      by_contra hno
      push Not at hno
      let Hhalf : Set (WeakSpace ℝ B) := {z | Λ ((toWeakSpace ℝ B).symm z) ≤ M - δ}
      have hH_cl : IsClosed Hhalf := isClosed_le (weak_eval_continuous Λ) continuous_const
      have hH_conv : Convex ℝ Hhalf := by
        intro a ha b hb u v hu hv huv
        change Λ ((toWeakSpace ℝ B).symm (u • a + v • b)) ≤ M - δ
        rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        calc u * Λ ((toWeakSpace ℝ B).symm a) + v * Λ ((toWeakSpace ℝ B).symm b)
            ≤ u * (M - δ) + v * (M - δ) :=
              add_le_add (mul_le_mul_of_nonneg_left ha hu) (mul_le_mul_of_nonneg_left hb hv)
          _ = (u + v) * (M - δ) := by ring
          _ = M - δ := by rw [huv, one_mul]
      have hCw_half : Cw ⊆ Hhalf := by
        refine closure_minimal (convexHull_min ?_ hH_conv) hH_cl
        rintro _ ⟨g, rfl⟩
        exact hno g
      obtain ⟨z, hzK₀, hzgt⟩ := hsupM δ hδ_pos
      have hzle : Λ ((toWeakSpace ℝ B).symm z) ≤ M - δ := hCw_half (hCw_eq.symm ▸ hzK₀)
      linarith
    obtain ⟨g, hg⟩ := hex_g
    have hgx₀ : WeakSpace.map (T g) x₀ ∈ K₀ := hK₀_inv g x₀ hx₀
    have hgy₀ : WeakSpace.map (T g) y₀ ∈ K₀ := hK₀_inv g y₀ hy₀
    have hlin : Λ ((toWeakSpace ℝ B).symm (WeakSpace.map (T g) w)) =
        (1 / 2 : ℝ) * Λ ((toWeakSpace ℝ B).symm (WeakSpace.map (T g) x₀)) +
        (1 / 2 : ℝ) * Λ ((toWeakSpace ℝ B).symm (WeakSpace.map (T g) y₀)) := by
      have hw_map : WeakSpace.map (T g) w =
          (1 / 2 : ℝ) • WeakSpace.map (T g) x₀ + (1 / 2 : ℝ) • WeakSpace.map (T g) y₀ := by
        rw [show w = (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • y₀ from rfl,
          map_add, map_smul, map_smul]
      rw [hw_map, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul]
    have hgx_le : Λ ((toWeakSpace ℝ B).symm (WeakSpace.map (T g) x₀)) ≤ M := hleM _ hgx₀
    have hgy_le : Λ ((toWeakSpace ℝ B).symm (WeakSpace.map (T g) y₀)) ≤ M := hleM _ hgy₀
    have hgx_gt : M - 2 * δ < Λ ((toWeakSpace ℝ B).symm (WeakSpace.map (T g) x₀)) := by linarith
    have hgy_gt : M - 2 * δ < Λ ((toWeakSpace ℝ B).symm (WeakSpace.map (T g) y₀)) := by linarith
    have hlt := hslice _ hgx₀ _ hgy₀ hgx_gt hgy_gt
    have heq_norm : ‖(toWeakSpace ℝ B).symm (WeakSpace.map (T g) x₀) -
        (toWeakSpace ℝ B).symm (WeakSpace.map (T g) y₀)‖ = ε := by
      change ‖T g ((toWeakSpace ℝ B).symm x₀) - T g ((toWeakSpace ℝ B).symm y₀)‖ = ε
      rw [← map_sub, hT_iso]
    linarith
  exact hsing (WeakSpace.map (T h) x₀) (hK₀_inv h x₀ hx₀)

end RyllNardzewski

/-! ### Section 4: Metrizable case (compact second-countable Hausdorff minimal WAP system) -/

section MetrizableCase

variable {H : Type*} {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [SecondCountableTopology Y] [Group H] [MulAction H Y] [ContinuousConstSMul H Y]

private lemma measurable_of_separately_continuous {A : Type*} [TopologicalSpace A]
    [CompactSpace A] [T2Space A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {Φ : A → A → ℝ}
    (h1 : ∀ q : A, Continuous (fun p : A => Φ p q))
    (h2 : ∀ p : A, Continuous (fun q : A => Φ p q)) :
    Measurable (Function.uncurry Φ) := by
  classical
  have : TopologicalSpace.MetrizableSpace A :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable A
  let _ : MetricSpace A := TopologicalSpace.metrizableSpaceMetric A
  rcases isEmpty_or_nonempty A with hE | hNE
  · intro s _
    convert MeasurableSet.empty
    exact Set.eq_empty_of_isEmpty _
  obtain ⟨a₀⟩ := hNE
  -- For each n, cover compact A by finitely many open balls of radius 1/(n+1).
  have hcov : ∀ n : ℕ, ∃ s : Finset A, ∀ q : A, ∃ a ∈ s, dist q a < 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have huniv : (univ : Set A) ⊆ ⋃ a : A, Metric.ball a (1 / ((n : ℝ) + 1)) := fun q _ =>
      mem_iUnion.mpr ⟨q, Metric.mem_ball_self hpos⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
      (fun a : A => Metric.ball a (1 / ((n : ℝ) + 1))) (fun _ => Metric.isOpen_ball) huniv
    refine ⟨s, fun q => ?_⟩
    have hq := hs (mem_univ q)
    simp only [mem_iUnion, exists_prop] at hq
    exact hq
  choose s hs using hcov
  -- Convert each Finset (s n) to a list and pick the first center within 1/(n+1).
  let approx : ℕ → A → A := fun n q =>
    match (s n).toList.find? (fun a => decide (dist q a < 1 / ((n : ℝ) + 1))) with
    | some a => a
    | none => a₀
  have happrox_dist : ∀ n q, dist q (approx n q) < 1 / ((n : ℝ) + 1) := by
    intro n q
    dsimp [approx]
    cases hfind : (s n).toList.find? (fun a => decide (dist q a < 1 / ((n : ℝ) + 1))) with
    | some a =>
      have hpred := List.find?_some hfind
      exact of_decide_eq_true hpred
    | none =>
      exfalso
      obtain ⟨a, ha, hda⟩ := hs n q
      have hal : a ∈ (s n).toList := Finset.mem_toList.mpr ha
      have hfalse := List.find?_eq_none.mp hfind a hal
      simp only [decide_eq_true_eq] at hfalse
      exact hfalse hda
  have happrox_meas : ∀ n, Measurable (approx n) := by
    intro n
    -- Prove by induction on an arbitrary list L that `find?` gives a measurable map.
    suffices hlist : ∀ (L : List A),
        Measurable (fun q : A =>
          match L.find? (fun a => decide (dist q a < 1 / ((n : ℝ) + 1))) with
          | some a => a
          | none => a₀) by
      exact hlist (s n).toList
    intro L
    induction L with
    | nil =>
      simp [measurable_const]
    | cons b tl ih =>
      have hset : MeasurableSet {q : A | dist q b < 1 / ((n : ℝ) + 1)} :=
        (Metric.isOpen_ball (x := b) (ε := 1 / ((n : ℝ) + 1))).measurableSet
      have heq : (fun q : A =>
          match (b :: tl).find? (fun a => decide (dist q a < 1 / ((n : ℝ) + 1))) with
          | some a => a
          | none => a₀) =
          Set.piecewise {q : A | dist q b < 1 / ((n : ℝ) + 1)}
            (fun _ => b)
            (fun q =>
              match tl.find? (fun a => decide (dist q a < 1 / ((n : ℝ) + 1))) with
              | some a => a
              | none => a₀) := by
        ext q
        by_cases hqb : dist q b < 1 / ((n : ℝ) + 1)
        · simp only [List.find?, Set.piecewise, mem_ofPred_eq, hqb, decide_true, ite_true]
        · simp only [List.find?, Set.piecewise, mem_ofPred_eq, hqb, decide_false, ite_false]
      rw [heq]
      exact Measurable.piecewise hset measurable_const ih
  have happrox_range : ∀ n q, approx n q ∈ insert a₀ (s n) := by
    intro n q
    dsimp [approx]
    cases hfind : (s n).toList.find? (fun a => decide (dist q a < 1 / ((n : ℝ) + 1))) with
    | some a =>
      have ha : a ∈ (s n).toList := List.mem_of_find?_eq_some hfind
      exact Finset.mem_insert_of_mem (Finset.mem_toList.mp ha)
    | none =>
      exact Finset.mem_insert_self a₀ (s n)
  let Φn : ℕ → A × A → ℝ := fun n pq => Φ pq.1 (approx n pq.2)
  have hΦn_meas : ∀ n, Measurable (Φn n) := by
    intro n
    have hsum : Φn n = fun pq =>
        ∑ a ∈ insert a₀ (s n),
          Set.indicator ((fun x : A × A => approx n x.2) ⁻¹' {a}) (fun x => Φ x.1 a) pq := by
      ext ⟨p, q⟩
      dsimp [Φn]
      rw [Finset.sum_eq_single (approx n q)]
      · simp [Set.indicator]
      · intro a _ hne
        simp [Set.indicator, Ne.symm hne]
      · intro hnot
        exact absurd (happrox_range n q) hnot
    rw [hsum]
    refine Finset.measurable_sum _ fun a _ => ?_
    refine Measurable.indicator ?_ ?_
    · exact (h1 a).measurable.comp measurable_fst
    · exact (happrox_meas n).comp measurable_snd (measurableSet_singleton a)
  have htend : ∀ pq : A × A, Tendsto (fun n => Φn n pq) atTop (𝓝 (Function.uncurry Φ pq)) := by
    rintro ⟨p, q⟩
    have hq_tend : Tendsto (fun n => approx n q) atTop (𝓝 q) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_comm]
      calc dist q (approx n q) < 1 / ((n : ℝ) + 1) := happrox_dist n q
        _ ≤ 1 / ((N : ℝ) + 1) := by
          gcongr
        _ < ε := hN
    exact ((h2 p).continuousAt.tendsto).comp hq_tend
  exact measurable_of_tendsto_metrizable hΦn_meas (tendsto_pi_nhds.mpr htend)

/-- In a compact second-countable Hausdorff minimal WAP system `(Y, H)`, there is no
idempotent `u ∈ E(Y, H)` with a continuous `f : C(Y, ℝ)` satisfying `0 ≤ f ≤ 1`,
`f y₀ = 1`, and `∀ y, f (u y) = 0`. -/
private lemma no_proper_idempotent_metrizable
    (hmin : ∀ y : Y, Dense (MulAction.orbit H y))
    (hWAP : ∀ p ∈ OMA.S_mo_211099.envelopingSemigroup H Y, Continuous p)
    (u : Y → Y) (hu : u ∈ OMA.S_mo_211099.envelopingSemigroup H Y)
    (f : C(Y, ℝ)) (hf_Icc : ∀ y, f y ∈ Icc (0 : ℝ) 1)
    (y₀ : Y) (hf_y₀ : f y₀ = 1) (hf_u : ∀ y, f (u y) = 0) : False := by
  let EY := ↥(OMA.S_mo_211099.envelopingSemigroup H Y)
  -- Step 1: EY is compact, T2, and second-countable (via restriction to a countable dense set of Y).
  have : CompactSpace EY := isCompact_iff_compactSpace.mp isCompact_enveloping
  obtain ⟨DY, hDY_cnt, hDY_dense⟩ := TopologicalSpace.exists_countable_dense Y
  have : Countable ↥DY := hDY_cnt.to_subtype
  let res : EY → (↥DY → Y) := fun p d => p.1 d.1
  have hres_cont : Continuous res :=
    continuous_pi fun d => (continuous_apply d.1).comp continuous_subtype_val
  have hres_inj : Function.Injective res := by
    intro p q hpq
    apply Subtype.ext
    exact Continuous.ext_on hDY_dense (hWAP p.1 p.2) (hWAP q.1 q.2) fun d hd => congr_fun hpq ⟨d, hd⟩
  have hres_emb : Topology.IsClosedEmbedding res := hres_cont.isClosedEmbedding hres_inj
  have : SecondCountableTopology EY := hres_emb.isInducing.secondCountableTopology
  let _ : MeasurableSpace EY := borel EY
  have : BorelSpace EY := ⟨rfl⟩
  have : SeparableSpace C(EY, ℝ) := ContinuousMap.instSeparableSpace
  -- Step 2: Kernel Φ (p, q) = f (p (q y₀)) is separately continuous and jointly Borel measurable.
  let Φ : EY → EY → ℝ := fun p q => f (p.1 (q.1 y₀))
  have hΦ_Icc : ∀ p q, Φ p q ∈ Icc (0 : ℝ) 1 := fun p q => hf_Icc _
  have hΦ_abs : ∀ p q, |Φ p q| ≤ 1 := fun p q => by
    rw [abs_of_nonneg (hΦ_Icc p q).1]; exact (hΦ_Icc p q).2
  have hΦ_cont1 : ∀ q : EY, Continuous (fun p : EY => Φ p q) := fun q =>
    f.continuous.comp ((continuous_apply (q.1 y₀)).comp continuous_subtype_val)
  have hΦ_cont2 : ∀ p : EY, Continuous (fun q : EY => Φ p q) := fun p =>
    f.continuous.comp ((hWAP p.1 p.2).comp ((continuous_apply y₀).comp continuous_subtype_val))
  have hΦ_meas : Measurable (Function.uncurry Φ) :=
    measurable_of_separately_continuous hΦ_cont1 hΦ_cont2
  -- Step 3: Define I : ProbabilityMeasure EY → C(EY, ℝ) by (I μ) p = ∫ q, Φ p q ∂μ.
  have hI_cont_p : ∀ μ : ProbabilityMeasure EY, Continuous (fun p : EY => ∫ q, Φ p q ∂(μ : Measure EY)) := by
    intro μ
    rw [continuous_iff_seqContinuous]
    intro ps p hps
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (hΦ_cont2 (ps n)).aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun n => Filter.Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs]; exact hΦ_abs (ps n) q)
      (Filter.Eventually.of_forall fun q => ((hΦ_cont1 q).continuousAt.tendsto).comp hps)
  let I : ProbabilityMeasure EY → C(EY, ℝ) := fun μ =>
    ⟨fun p => ∫ q, Φ p q ∂(μ : Measure EY), hI_cont_p μ⟩
  -- Weak continuity of I via Jordan decomposition + RealRMK + Fubini.
  have hI_weak_cont : Continuous (fun μ : ProbabilityMeasure EY => toWeakSpace ℝ C(EY, ℝ) (I μ)) := by
    refine WeakBilin.continuous_of_continuous_eval (topDualPairing ℝ C(EY, ℝ)).flip fun Λ => ?_
    obtain ⟨μ₁, μ₂, hμ₁_fin, hμ₂_fin, hΛ⟩ := exists_riesz_signed_measures Λ
    have hcont_fin : ∀ (ν : Measure EY), IsFiniteMeasure ν →
        Continuous (fun μ : ProbabilityMeasure EY => ∫ p, (I μ) p ∂ν) := by
      intro ν hν_fin
      have hψ_cont : Continuous (fun q : EY => ∫ p, Φ p q ∂ν) := by
        rw [continuous_iff_seqContinuous]
        intro qs q hqs
        refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
          (fun n => (hΦ_cont1 (qs n)).aestronglyMeasurable)
          (integrable_const (1 : ℝ))
          (fun n => Filter.Eventually.of_forall fun p => by
            rw [Real.norm_eq_abs]; exact hΦ_abs p (qs n))
          (Filter.Eventually.of_forall fun p => ((hΦ_cont2 p).continuousAt.tendsto).comp hqs)
      let ψ : C(EY, ℝ) := ⟨fun q => ∫ p, Φ p q ∂ν, hψ_cont⟩
      have hswap : (fun μ : ProbabilityMeasure EY => ∫ p, (I μ) p ∂ν) =
          (fun μ : ProbabilityMeasure EY => ∫ q, ψ q ∂(μ : Measure EY)) := by
        ext μ
        have hint : Integrable (Function.uncurry Φ) (ν.prod (μ : Measure EY)) := by
          refine Integrable.of_bound hΦ_meas.aestronglyMeasurable 1 ?_
          exact Filter.Eventually.of_forall fun pq => by
            rw [Real.norm_eq_abs]; exact hΦ_abs pq.1 pq.2
        exact integral_integral_swap hint
      rw [hswap]
      exact (ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mp
        continuous_id) ψ
    have heq : (fun μ : ProbabilityMeasure EY => Λ (I μ)) =
        (fun μ : ProbabilityMeasure EY => (∫ p, (I μ) p ∂μ₁) - (∫ p, (I μ) p ∂μ₂)) := by
      ext μ; exact hΛ (I μ)
    change Continuous (fun μ : ProbabilityMeasure EY => Λ (I μ))
    rw [heq]
    exact (hcont_fin μ₁ hμ₁_fin).sub (hcont_fin μ₂ hμ₂_fin)
  -- Step 4: K = range (toWeakSpace ∘ I) is weakly compact, nonempty, convex, bounded by 1, R_H-invariant.
  let K : Set (WeakSpace ℝ C(EY, ℝ)) := range (fun μ : ProbabilityMeasure EY => toWeakSpace ℝ C(EY, ℝ) (I μ))
  have hK_comp : IsCompact K := isCompact_range hI_weak_cont
  let idEY : EY := ⟨id, id_mem_enveloping⟩
  have hK_ne : K.Nonempty := ⟨toWeakSpace ℝ C(EY, ℝ) (I ⟨Measure.dirac idEY, inferInstance⟩),
    ⟨Measure.dirac idEY, inferInstance⟩, rfl⟩
  have hK_bdd : ∀ x ∈ K, ‖(toWeakSpace ℝ C(EY, ℝ)).symm x‖ ≤ 1 := by
    rintro _ ⟨μ, rfl⟩
    rw [(toWeakSpace ℝ C(EY, ℝ)).symm_apply_apply]
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro p
    change ‖∫ q, Φ p q ∂(μ : Measure EY)‖ ≤ 1
    calc ‖∫ q, Φ p q ∂(μ : Measure EY)‖
        ≤ ∫ q, ‖Φ p q‖ ∂(μ : Measure EY) := norm_integral_le_integral_norm _
      _ ≤ ∫ q, (1 : ℝ) ∂(μ : Measure EY) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const (1 : ℝ)) (Filter.Eventually.of_forall fun q => ?_)
          dsimp only
          rw [Real.norm_eq_abs]; exact hΦ_abs p q
      _ = 1 := by simp
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨μ₁, rfl⟩ _ ⟨μ₂, rfl⟩ a b ha hb hab
    let μcomb : Measure EY := ENNReal.ofReal a • (μ₁ : Measure EY) + ENNReal.ofReal b • (μ₂ : Measure EY)
    have hprob : IsProbabilityMeasure μcomb := by
      constructor
      simp only [μcomb, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
    let μ : ProbabilityMeasure EY := ⟨μcomb, hprob⟩
    refine ⟨μ, ?_⟩
    apply (toWeakSpace ℝ C(EY, ℝ)).symm.injective
    rw [map_add, map_smul, map_smul]
    simp only [(toWeakSpace ℝ C(EY, ℝ)).symm_apply_apply]
    ext p
    change ∫ q, Φ p q ∂(ENNReal.ofReal a • (μ₁ : Measure EY) + ENNReal.ofReal b • (μ₂ : Measure EY)) =
      a * ∫ q, Φ p q ∂(μ₁ : Measure EY) + b * ∫ q, Φ p q ∂(μ₂ : Measure EY)
    have : IsFiniteMeasure (ENNReal.ofReal a • (μ₁ : Measure EY)) := ⟨by simp⟩
    have : IsFiniteMeasure (ENNReal.ofReal b • (μ₂ : Measure EY)) := ⟨by simp⟩
    have hint1 : Integrable (fun q => Φ p q) (ENNReal.ofReal a • (μ₁ : Measure EY)) :=
      Integrable.of_bound (hΦ_cont2 p).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hΦ_abs p q)
    have hint2 : Integrable (fun q => Φ p q) (ENNReal.ofReal b • (μ₂ : Measure EY)) :=
      Integrable.of_bound (hΦ_cont2 p).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hΦ_abs p q)
    rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]
  -- Right translation action R_h on EY and C(EY, ℝ).
  let rShift : H → EY → EY := fun h p =>
    ⟨p.1 ∘ (fun y => h • y), comp_mem_enveloping p.2 (smul_mem_enveloping h)⟩
  have hrShift_cont : ∀ h : H, Continuous (rShift h) := fun h => by
    refine Continuous.subtype_mk (continuous_pi fun y => ?_) _
    exact (continuous_apply (h • y)).comp continuous_subtype_val
  let R : H → C(EY, ℝ) →L[ℝ] C(EY, ℝ) := fun h =>
    LinearMap.mkContinuous
      { toFun := fun g => ⟨fun p => g (rShift h p), g.continuous.comp (hrShift_cont h)⟩
        map_add' := fun g₁ g₂ => by ext p; rfl
        map_smul' := fun c g => by ext p; rfl }
      1
      (fun g => by
        rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg g)]
        intro p
        exact ContinuousMap.norm_coe_le_norm g (rShift h p))
  have hR_one : ∀ g : C(EY, ℝ), R 1 g = g := by
    intro g; ext p
    change g (rShift 1 p) = g p
    congr 1; apply Subtype.ext; ext y; exact congr_arg p.1 (one_smul H y)
  have hR_mul : ∀ h₁ h₂ : H, ∀ g : C(EY, ℝ), R (h₁ * h₂) g = R h₁ (R h₂ g) := by
    intro h₁ h₂ g; ext p
    change g (rShift (h₁ * h₂) p) = g (rShift h₂ (rShift h₁ p))
    congr 1; apply Subtype.ext; ext y
    change p.1 ((h₁ * h₂) • y) = p.1 (h₁ • (h₂ • y))
    rw [mul_smul]
  have hR_iso : ∀ h : H, ∀ g : C(EY, ℝ), ‖R h g‖ = ‖g‖ := by
    intro h g
    apply le_antisymm
    · rw [ContinuousMap.norm_le _ (norm_nonneg g)]
      intro p
      exact ContinuousMap.norm_coe_le_norm g (rShift h p)
    · rw [ContinuousMap.norm_le _ (norm_nonneg (R h g))]
      intro p
      have hback : rShift h (rShift h⁻¹ p) = p := by
        apply Subtype.ext; ext y
        change p.1 (h⁻¹ • (h • y)) = p.1 y
        rw [inv_smul_smul]
      have hle := ContinuousMap.norm_coe_le_norm (R h g) (rShift h⁻¹ p)
      change ‖g (rShift h (rShift h⁻¹ p))‖ ≤ ‖R h g‖ at hle
      rwa [hback] at hle
  -- Left translation on EY: lShift h q = (h • ·) ∘ q, so Φ (rShift h p) q = Φ p (lShift h q)!
  let lShift : H → EY → EY := fun h q =>
    ⟨(fun y => h • q.1 y), smul_comp_mem_enveloping h q.2⟩
  have hlShift_cont : ∀ h : H, Continuous (lShift h) := fun h => by
    refine Continuous.subtype_mk (continuous_pi fun y => ?_) _
    exact (continuous_const_smul h).comp ((continuous_apply y).comp continuous_subtype_val)
  have hK_inv : ∀ h : H, ∀ x ∈ K, WeakSpace.map (R h) x ∈ K := by
    rintro h _ ⟨μ, rfl⟩
    let μ' : ProbabilityMeasure EY :=
      ⟨(μ : Measure EY).map (lShift h), Measure.isProbabilityMeasure_map (hlShift_cont h).measurable.aemeasurable⟩
    refine ⟨μ', ?_⟩
    apply (toWeakSpace ℝ C(EY, ℝ)).symm.injective
    simp only [(toWeakSpace ℝ C(EY, ℝ)).symm_apply_apply]
    change I μ' = R h (I μ)
    ext p
    change ∫ q, Φ p q ∂((μ : Measure EY).map (lShift h)) =
      ∫ q, Φ (rShift h p) q ∂(μ : Measure EY)
    rw [integral_map (hlShift_cont h).measurable.aemeasurable (hΦ_cont2 p).aestronglyMeasurable]
    rfl
  -- Step 5: Apply Namioka-Asplund Ryll-Nardzewski to obtain an R_H-fixed point I μ* ∈ K!
  obtain ⟨xstar, ⟨μstar, hxstar_eq⟩, hfix⟩ :=
    ryll_nardzewski_fixed_point R hR_one hR_mul hR_iso hK_ne hK_comp hK_conv hK_bdd hK_inv
  have hI_fix : ∀ h : H, R h (I μstar) = I μstar := by
    intro h
    have hf := hfix h
    rw [← hxstar_eq] at hf
    exact (toWeakSpace ℝ C(EY, ℝ)).injective hf
  -- Step 6: Continuity + density of H in EY forces (I μstar) to be constant = (I μstar) u = 0!
  have hI_comp : ∀ p q : EY, (I μstar) ⟨p.1 ∘ q.1, comp_mem_enveloping p.2 q.2⟩ = (I μstar) p := by
    intro p
    let g₁ : EY → ℝ := fun q => (I μstar) ⟨p.1 ∘ q.1, comp_mem_enveloping p.2 q.2⟩
    let g₂ : EY → ℝ := fun _ => (I μstar) p
    have hg₁_cont : Continuous g₁ := by
      refine (I μstar).continuous.comp ((continuous_pi fun y => ?_).subtype_mk _)
      exact (hWAP p.1 p.2).comp ((continuous_apply y).comp continuous_subtype_val)
    have hagree : EqOn g₁ g₂ (Subtype.val ⁻¹' (range fun (h : H) (y : Y) => h • y)) := by
      rintro q ⟨h, hq⟩
      have heq : (⟨p.1 ∘ q.1, comp_mem_enveloping p.2 q.2⟩ : EY) = rShift h p := by
        apply Subtype.ext; ext y; exact congr_arg p.1 (congr_fun hq.symm y)
      change (I μstar) ⟨p.1 ∘ q.1, comp_mem_enveloping p.2 q.2⟩ = (I μstar) p
      rw [heq]
      exact congr_arg (fun F : C(EY, ℝ) => F p) (hI_fix h)
    have hdense_sub : Dense (Subtype.val ⁻¹' (range fun (h : H) (y : Y) => h • y) : Set EY) := by
      intro q
      rw [mem_closure_iff]
      intro W hW hqW
      obtain ⟨U, hU_open, hUW⟩ := isOpen_induced_iff.mp hW
      have hqU : q.1 ∈ U := by rw [← hUW] at hqW; exact hqW
      have hq_cl : q.1 ∈ closure (range fun (h : H) (y : Y) => h • y) := q.2
      obtain ⟨r, hrU, hrH⟩ := mem_closure_iff.mp hq_cl U hU_open hqU
      refine ⟨⟨r, subset_closure hrH⟩, ?_, hrH⟩
      rw [← hUW]; exact hrU
    intro q
    exact congr_fun (Continuous.ext_on hdense_sub hg₁_cont continuous_const hagree) q
  have hI_u : (I μstar) ⟨u, hu⟩ = 0 := by
    change ∫ q, f (u (q.1 y₀)) ∂(μstar : Measure EY) = 0
    simp [hf_u]
  have hI_zero : ∀ p : EY, (I μstar) p = 0 := by
    intro p
    have h1 : (I μstar) p = (I μstar) idEY := by
      have := hI_comp idEY p
      simpa [idEY] using this
    have h2 : (I μstar) ⟨u, hu⟩ = (I μstar) idEY := by
      have := hI_comp idEY ⟨u, hu⟩
      simpa [idEY] using this
    linarith
  -- Step 7: Kill shot — minimality gives finite a ⊆ H with 1/2 ≤ ∑ h ∈ a, f (h • y); integrate!
  let U : Set Y := {y | (1 / 2 : ℝ) < f y}
  have hU_open : IsOpen U := isOpen_lt continuous_const f.continuous
  have hU_ne : U.Nonempty := ⟨y₀, by change (1 / 2 : ℝ) < f y₀; rw [hf_y₀]; norm_num⟩
  have hcov_Y : (univ : Set Y) ⊆ ⋃ h : H, (fun y : Y => h • y) ⁻¹' U := by
    intro y _
    obtain ⟨z, hzU, hzorb⟩ := (hmin y).inter_open_nonempty U hU_open hU_ne
    obtain ⟨h, rfl⟩ := hzorb
    exact mem_iUnion.mpr ⟨h, hzU⟩
  obtain ⟨a, ha⟩ := isCompact_univ.elim_finite_subcover
    (fun h : H => (fun y : Y => h • y) ⁻¹' U)
    (fun h => hU_open.preimage (continuous_const_smul h)) hcov_Y
  have hsum_ge : ∀ y : Y, (1 / 2 : ℝ) ≤ ∑ h ∈ a, f (h • y) := by
    intro y
    have hy := ha (mem_univ y)
    simp only [mem_iUnion, mem_preimage, exists_prop] at hy
    obtain ⟨h₀, hh₀a, hh₀U⟩ := hy
    have hle : f (h₀ • y) ≤ ∑ h ∈ a, f (h • y) :=
      Finset.single_le_sum (fun h _ => (hf_Icc (h • y)).1) hh₀a
    exact le_trans hh₀U.le hle
  have hcontra : (1 / 2 : ℝ) ≤ 0 := by
    calc (1 / 2 : ℝ)
        = ∫ _ : EY, (1 / 2 : ℝ) ∂(μstar : Measure EY) := by simp
      _ ≤ ∫ q : EY, (∑ h ∈ a, f (h • q.1 y₀)) ∂(μstar : Measure EY) := by
          refine integral_mono (integrable_const _) ?_ (fun q => hsum_ge (q.1 y₀))
          refine integrable_finsetSum a fun h _ => ?_
          exact Integrable.of_bound
            (hΦ_cont2 ⟨(fun y => h • y), smul_mem_enveloping h⟩).aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun q => by
              rw [Real.norm_eq_abs]; exact hΦ_abs ⟨(fun y => h • y), smul_mem_enveloping h⟩ q)
      _ = ∑ h ∈ a, ∫ q : EY, f (h • q.1 y₀) ∂(μstar : Measure EY) := by
          refine integral_finsetSum a fun h _ => ?_
          exact Integrable.of_bound
            (hΦ_cont2 ⟨(fun y => h • y), smul_mem_enveloping h⟩).aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun q => by
              rw [Real.norm_eq_abs]; exact hΦ_abs ⟨(fun y => h • y), smul_mem_enveloping h⟩ q)
      _ = ∑ h ∈ a, (I μstar) ⟨(fun y => h • y), smul_mem_enveloping h⟩ := rfl
      _ = ∑ _h ∈ a, (0 : ℝ) := by
          refine Finset.sum_congr rfl fun h _ => hI_zero _
      _ = 0 := by simp
  linarith

end MetrizableCase

/-! ### Section 5: Countable Lowenheim-Skolem reduction from general compact Hausdorff `X` -/

section GeneralReduction

variable {G : Type*} {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [Group G] [MulAction G X] [ContinuousConstSMul G X]

private structure Stage (G X : Type*) [TopologicalSpace X] where
  F : Set C(X, ℝ)
  H : Set G
  D : Set X

private def boxOf {X : Type*} [TopologicalSpace X] {F : Set C(X, ℝ)}
    (b : Finset (↥F × ℚ × ℚ)) : Set X :=
  {x : X | ∀ p ∈ b, (p.2.1 : ℝ) < p.1.1 x ∧ p.1.1 x < (p.2.2 : ℝ)}

omit [CompactSpace X] [T2Space X] [Group G] [MulAction G X] [ContinuousConstSMul G X] in
private lemma isOpen_boxOf {F : Set C(X, ℝ)} (b : Finset (↥F × ℚ × ℚ)) :
    IsOpen (boxOf b) := by
  have heq : boxOf b = ⋂ p ∈ b, ({x : X | (p.2.1 : ℝ) < p.1.1 x} ∩ {x : X | p.1.1 x < (p.2.2 : ℝ)}) := by
    ext x; simp [boxOf]
  rw [heq]
  exact isOpen_biInter_finset fun p _ =>
    (isOpen_lt continuous_const p.1.1.continuous).inter (isOpen_lt p.1.1.continuous continuous_const)

private lemma exists_unique_idempotent_general
    (hmin : ∀ x : X, Dense (MulAction.orbit G x))
    (hWAP : ∀ p ∈ OMA.S_mo_211099.envelopingSemigroup G X, Continuous p)
    (u : X → X) (hu : u ∈ OMA.S_mo_211099.envelopingSemigroup G X) (huu : u ∘ u = u) :
    u = id := by
  classical
  by_contra hne
  have hx₀_ex : ∃ x₀ : X, x₀ ∉ range u := by
    by_contra hall
    push Not at hall
    apply hne
    ext x
    obtain ⟨y, hy⟩ := hall x
    calc u x = u (u y) := by rw [hy]
      _ = (u ∘ u) y := rfl
      _ = u y := by rw [huu]
      _ = x := hy
  obtain ⟨x₀, hx₀⟩ := hx₀_ex
  have hu_cont : Continuous u := hWAP u hu
  have hrange_cl : IsClosed (range u) := (isCompact_range hu_cont).isClosed
  have hdisj : Disjoint (range u) {x₀} := by
    rw [disjoint_singleton_right]; exact hx₀
  obtain ⟨f₀, hf₀_u, hf₀_x₀, hf₀_Icc⟩ :=
    exists_continuous_zero_one_of_isClosed hrange_cl isClosed_singleton hdisj
  -- Define one recursion step adding shifts, u-compositions, box witnesses/covers, and u-approximants.
  let uCM : C(X, X) := ⟨u, hu_cont⟩
  let smulCM : G → C(X, X) := fun g => ⟨fun x => g • x, continuous_const_smul g⟩
  let boxCov : ∀ {F : Set C(X, ℝ)} (b : Finset (↥F × ℚ × ℚ)), (boxOf b).Nonempty → Finset G :=
    fun b hne_b =>
      have hcov : (univ : Set X) ⊆ ⋃ g : G, (fun x : X => g • x) ⁻¹' boxOf b := by
        intro x _
        obtain ⟨z, hzU, hzorb⟩ := (hmin x).inter_open_nonempty (boxOf b) (isOpen_boxOf b) hne_b
        obtain ⟨g, rfl⟩ := hzorb
        exact mem_iUnion.mpr ⟨g, hzU⟩
      Classical.choose (isCompact_univ.elim_finite_subcover
        (fun g : G => (fun x : X => g • x) ⁻¹' boxOf b)
        (fun g => (isOpen_boxOf b).preimage (continuous_const_smul g)) hcov)
  have hboxCov : ∀ {F : Set C(X, ℝ)} (b : Finset (↥F × ℚ × ℚ)) (hne_b : (boxOf b).Nonempty)
      (x : X), ∃ g ∈ boxCov b hne_b, g • x ∈ boxOf b := by
    intro F b hne_b x
    have hcov : (univ : Set X) ⊆ ⋃ g : G, (fun x : X => g • x) ⁻¹' boxOf b := by
      intro z _
      obtain ⟨w, hwU, hworb⟩ := (hmin z).inter_open_nonempty (boxOf b) (isOpen_boxOf b) hne_b
      obtain ⟨g, rfl⟩ := hworb
      exact mem_iUnion.mpr ⟨g, hwU⟩
    have hspec := Classical.choose_spec (isCompact_univ.elim_finite_subcover
      (fun g : G => (fun x : X => g • x) ⁻¹' boxOf b)
      (fun g => (isOpen_boxOf b).preimage (continuous_const_smul g)) hcov)
    have hx := hspec (mem_univ x)
    simp only [mem_iUnion, mem_preimage, exists_prop] at hx
    exact hx
  let approxG : ∀ {D : Set X} {F : Set C(X, ℝ)}, Finset ↥D × Finset ↥F × ℕ → G :=
    fun {D F} t =>
      let W : Set (X → X) :=
        {p | ∀ x ∈ t.1, ∀ f ∈ t.2.1, |f.1 (p x.1) - f.1 (u x.1)| < 1 / ((t.2.2 : ℝ) + 1)}
      have hW_open : IsOpen W := by
        have heq : W = ⋂ x ∈ t.1, ⋂ f ∈ t.2.1,
            {p : X → X | |f.1 (p x.1) - f.1 (u x.1)| < 1 / ((t.2.2 : ℝ) + 1)} := by
          ext p; simp [W]
        rw [heq]
        refine isOpen_biInter_finset fun x _ => isOpen_biInter_finset fun f _ => ?_
        refine isOpen_lt ?_ continuous_const
        exact ((f.1.continuous.comp (continuous_apply x.1)).sub continuous_const).abs
      have huW : u ∈ W := fun x _ f _ => by simp; positivity
      have hex : ∃ g : G, (fun x => g • x) ∈ W := by
        obtain ⟨r, hrW, ⟨g, rfl⟩⟩ := mem_closure_iff.mp hu W hW_open huW
        exact ⟨g, hrW⟩
      Classical.choose hex
  have happroxG : ∀ {D : Set X} {F : Set C(X, ℝ)} (t : Finset ↥D × Finset ↥F × ℕ),
      ∀ x ∈ t.1, ∀ f ∈ t.2.1,
        |f.1 ((approxG t) • x.1) - f.1 (u x.1)| < 1 / ((t.2.2 : ℝ) + 1) := by
    intro D F t
    let W : Set (X → X) :=
      {p | ∀ x ∈ t.1, ∀ f ∈ t.2.1, |f.1 (p x.1) - f.1 (u x.1)| < 1 / ((t.2.2 : ℝ) + 1)}
    have hW_open : IsOpen W := by
      have heq : W = ⋂ x ∈ t.1, ⋂ f ∈ t.2.1,
          {p : X → X | |f.1 (p x.1) - f.1 (u x.1)| < 1 / ((t.2.2 : ℝ) + 1)} := by
        ext p; simp [W]
      rw [heq]
      refine isOpen_biInter_finset fun x _ => isOpen_biInter_finset fun f _ => ?_
      refine isOpen_lt ?_ continuous_const
      exact ((f.1.continuous.comp (continuous_apply x.1)).sub continuous_const).abs
    have huW : u ∈ W := fun x _ f _ => by simp; positivity
    have hex : ∃ g : G, (fun x => g • x) ∈ W := by
      obtain ⟨r, hrW, ⟨g, rfl⟩⟩ := mem_closure_iff.mp hu W hW_open huW
      exact ⟨g, hrW⟩
    exact Classical.choose_spec hex
  let step : Stage G X → Stage G X := fun st =>
    { F := st.F ∪ ((fun f : C(X, ℝ) => f.comp uCM) '' st.F) ∪
            image2 (fun (h : G) (f : C(X, ℝ)) => f.comp (smulCM h)) st.H st.F
      H := st.H ∪ (Inv.inv '' st.H) ∪ image2 (· * ·) st.H st.H ∪
            (⋃ b : {b : Finset (↥st.F × ℚ × ℚ) // (boxOf b).Nonempty}, (boxCov b.1 b.2 : Set G)) ∪
            range (fun t : Finset ↥st.D × Finset ↥st.F × ℕ => approxG t)
      D := st.D ∪ range (fun b : {b : Finset (↥st.F × ℚ × ℚ) // (boxOf b).Nonempty} =>
            Classical.choose b.2) }
  let stage : ℕ → Stage G X := Nat.rec ⟨{f₀}, {1}, {x₀}⟩ (fun _ st => step st)
  have hstage_mono : ∀ n, (stage n).F ⊆ (stage (n + 1)).F ∧
      (stage n).H ⊆ (stage (n + 1)).H ∧ (stage n).D ⊆ (stage (n + 1)).D := by
    intro n
    refine ⟨?_, ?_, ?_⟩
    · exact subset_union_left.trans subset_union_left
    · exact (((subset_union_left.trans subset_union_left).trans subset_union_left).trans subset_union_left)
    · exact subset_union_left
  have hstage_le : ∀ {m n}, m ≤ n → (stage m).F ⊆ (stage n).F ∧
      (stage m).H ⊆ (stage n).H ∧ (stage m).D ⊆ (stage n).D := by
    intro m n hmn
    induction hmn with
    | refl => exact ⟨Subset.rfl, Subset.rfl, Subset.rfl⟩
    | step _ ih =>
      refine ⟨ih.1.trans (hstage_mono _).1, ih.2.1.trans (hstage_mono _).2.1,
        ih.2.2.trans (hstage_mono _).2.2⟩
  have hstage_cnt : ∀ n, (stage n).F.Countable ∧ (stage n).H.Countable ∧ (stage n).D.Countable := by
    intro n
    induction n with
    | zero => exact ⟨countable_singleton _, countable_singleton _, countable_singleton _⟩
    | succ n ih =>
      rcases ih with ⟨hF, hH, hD⟩
      have : Countable ↥(stage n).F := hF.to_subtype
      have : Countable ↥(stage n).D := hD.to_subtype
      refine ⟨?_, ?_, ?_⟩
      · exact (hF.union (hF.image _)).union (hH.image2 hF _)
      · refine (((hH.union (hH.image _)).union (hH.image2 hH _)).union ?_).union (countable_range _)
        exact countable_iUnion fun b => (boxCov b.1 b.2).countable_toSet
      · exact hD.union (countable_range _)
  let ℱ : Set C(X, ℝ) := ⋃ n, (stage n).F
  let Hset : Set G := ⋃ n, (stage n).H
  let D : Set X := ⋃ n, (stage n).D
  have hℱ_cnt : ℱ.Countable := countable_iUnion fun n => (hstage_cnt n).1
  have hD_cnt : D.Countable := countable_iUnion fun n => (hstage_cnt n).2.2
  have : Countable ↥ℱ := hℱ_cnt.to_subtype
  have : Countable ↥D := hD_cnt.to_subtype
  have hf₀_mem : f₀ ∈ ℱ := mem_iUnion.mpr ⟨0, mem_singleton f₀⟩
  have hx₀_mem : x₀ ∈ D := mem_iUnion.mpr ⟨0, mem_singleton x₀⟩
  -- Hset is a Subgroup of G.
  let H : Subgroup G :=
    { carrier := Hset
      one_mem' := mem_iUnion.mpr ⟨0, mem_singleton 1⟩
      mul_mem' := fun {a b} ha hb => by
        obtain ⟨m, hm⟩ := mem_iUnion.mp ha
        obtain ⟨n, hn⟩ := mem_iUnion.mp hb
        let k := max m n
        have hak : a ∈ (stage k).H := (hstage_le (le_max_left m n)).2.1 hm
        have hbk : b ∈ (stage k).H := (hstage_le (le_max_right m n)).2.1 hn
        refine mem_iUnion.mpr ⟨k + 1, ?_⟩
        exact Or.inl (Or.inl (Or.inr ⟨a, hak, b, hbk, rfl⟩))
      inv_mem' := fun {a} ha => by
        obtain ⟨m, hm⟩ := mem_iUnion.mp ha
        refine mem_iUnion.mpr ⟨m + 1, ?_⟩
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨a, hm, rfl⟩))) }
  -- ℱ is closed under u-composition and H-shifts.
  have hℱ_u : ∀ f ∈ ℱ, f.comp uCM ∈ ℱ := by
    intro f hf
    obtain ⟨n, hn⟩ := mem_iUnion.mp hf
    exact mem_iUnion.mpr ⟨n + 1, Or.inl (Or.inr ⟨f, hn, rfl⟩)⟩
  have hℱ_H : ∀ (h : H), ∀ f ∈ ℱ, f.comp (smulCM h.1) ∈ ℱ := by
    intro h f hf
    obtain ⟨m, hm⟩ := mem_iUnion.mp h.2
    obtain ⟨n, hn⟩ := mem_iUnion.mp hf
    let k := max m n
    have hhk : h.1 ∈ (stage k).H := (hstage_le (le_max_left m n)).2.1 hm
    have hfk : f ∈ (stage k).F := (hstage_le (le_max_right m n)).1 hn
    exact mem_iUnion.mpr ⟨k + 1, Or.inr ⟨h.1, hhk, f, hfk, rfl⟩⟩
  -- Finite subsets of ℱ and D land in some single stage n.
  have hfin_F : ∀ s : Finset ↥ℱ, ∃ n, ∀ f ∈ s, f.1 ∈ (stage n).F := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | insert a t _ ih =>
      obtain ⟨n₁, hn₁⟩ := ih
      obtain ⟨n₂, hn₂⟩ := mem_iUnion.mp a.2
      refine ⟨max n₁ n₂, fun f hf => ?_⟩
      rcases Finset.mem_insert.mp hf with rfl | hft
      · exact (hstage_le (le_max_right n₁ n₂)).1 hn₂
      · exact (hstage_le (le_max_left n₁ n₂)).1 (hn₁ f hft)
  have hfin_D : ∀ s : Finset ↥D, ∃ n, ∀ x ∈ s, x.1 ∈ (stage n).D := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | insert a t _ ih =>
      obtain ⟨n₁, hn₁⟩ := ih
      obtain ⟨n₂, hn₂⟩ := mem_iUnion.mp a.2
      refine ⟨max n₁ n₂, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxt
      · exact (hstage_le (le_max_right n₁ n₂)).2.2 hn₂
      · exact (hstage_le (le_max_left n₁ n₂)).2.2 (hn₁ x hxt)
  -- Define compact second-countable Hausdorff quotient Y := range π ⊆ (↥ℱ → ℝ).
  let π : X → (↥ℱ → ℝ) := fun x f => f.1 x
  have hπ_cont : Continuous π := continuous_pi fun f => f.1.continuous
  let Y := ↥(range π)
  have hY_comp : IsCompact (range π) := isCompact_range hπ_cont
  have : CompactSpace Y := isCompact_iff_compactSpace.mp hY_comp
  let πY : X → Y := fun x => ⟨π x, mem_range_self x⟩
  have hπY_cont : Continuous πY := hπ_cont.subtype_mk _
  have hπY_surj : Function.Surjective πY := by
    rintro ⟨_, ⟨x, rfl⟩⟩; exact ⟨x, rfl⟩
  -- Define continuous H-action on Y and continuous idempotent ū : Y → Y directly on coordinates.
  let shiftF : H → ↥ℱ → ↥ℱ := fun h f => ⟨f.1.comp (smulCM h.1), hℱ_H h f.1 f.2⟩
  let compUF : ↥ℱ → ↥ℱ := fun f => ⟨f.1.comp uCM, hℱ_u f.1 f.2⟩
  have hsmul_mem : ∀ (h : H) (y : Y), (fun f : ↥ℱ => y.1 (shiftF h f)) ∈ range π := by
    rintro h ⟨_, ⟨x, rfl⟩⟩
    exact ⟨h.1 • x, by ext f; rfl⟩
  let _ : MulAction H Y :=
    { smul := fun h y => ⟨fun f => y.1 (shiftF h f), hsmul_mem h y⟩
      one_smul := fun y => by
        apply Subtype.ext; ext f
        rcases y with ⟨_, ⟨x, rfl⟩⟩
        change f.1 ((1 : G) • x) = f.1 x
        rw [one_smul]
      mul_smul := fun h₁ h₂ y => by
        apply Subtype.ext; ext f
        rcases y with ⟨_, ⟨x, rfl⟩⟩
        change f.1 ((h₁.1 * h₂.1) • x) = f.1 (h₁.1 • (h₂.1 • x))
        rw [mul_smul] }
  have : ContinuousConstSMul H Y :=
    ⟨fun h => by
      refine Continuous.subtype_mk (continuous_pi fun f => ?_) _
      exact (continuous_apply (shiftF h f)).comp continuous_subtype_val⟩
  have hπY_smul : ∀ (h : H) (x : X), h • πY x = πY (h.1 • x) := fun h x => by
    apply Subtype.ext; ext f; rfl
  have hu_mem : ∀ y : Y, (fun f : ↥ℱ => y.1 (compUF f)) ∈ range π := by
    rintro ⟨_, ⟨x, rfl⟩⟩
    exact ⟨u x, by ext f; rfl⟩
  let ū : Y → Y := fun y => ⟨fun f => y.1 (compUF f), hu_mem y⟩
  have hū_cont : Continuous ū := by
    refine Continuous.subtype_mk (continuous_pi fun f => ?_) _
    exact (continuous_apply (compUF f)).comp continuous_subtype_val
  have hπY_u : ∀ x : X, ū (πY x) = πY (u x) := fun x => by
    apply Subtype.ext; ext f; rfl
  -- Basic rational boxes around points of Y give density of πY '' D AND minimality of (Y, H)!
  have hbox_in_open : ∀ {U : Set Y}, IsOpen U → U.Nonempty →
      ∃ (n : ℕ) (b : Finset (↥(stage n).F × ℚ × ℚ)),
        (boxOf b).Nonempty ∧ ∀ x ∈ boxOf b, πY x ∈ U := by
    intro U hU_open ⟨y₁, hy₁U⟩
    obtain ⟨V, hV_open, hVU⟩ := isOpen_induced_iff.mp hU_open
    have hy₁V : y₁.1 ∈ V := by rw [← hVU] at hy₁U; exact hy₁U
    rw [isOpen_pi_iff] at hV_open
    obtain ⟨s, W, hW, hWsub⟩ := hV_open y₁.1 hy₁V
    have hrat : ∀ f ∈ s, ∃ q r : ℚ, (q : ℝ) < y₁.1 f ∧ y₁.1 f < (r : ℝ) ∧
        Ioo (q : ℝ) (r : ℝ) ⊆ W f := by
      intro f hf
      obtain ⟨hWf_open, hy₁W⟩ := hW f hf
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hWf_open (y₁.1 f) hy₁W
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show y₁.1 f - ε < y₁.1 f by linarith)
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show y₁.1 f < y₁.1 f + ε by linarith)
      refine ⟨q, r, hq2, hr1, fun t ht => hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    choose q r hq hr hIoo using hrat
    obtain ⟨n, hn⟩ := hfin_F s
    let b : Finset (↥(stage n).F × ℚ × ℚ) :=
      s.attach.image fun f => (⟨f.1.1, hn f.1 f.2⟩, q f.1 f.2, r f.1 f.2)
    obtain ⟨x₁, hx₁⟩ := hπY_surj y₁
    refine ⟨n, b, ⟨x₁, ?_⟩, ?_⟩
    · intro p hp
      obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp hp
      have hfx₁ : f.1.1 x₁ = y₁.1 f.1 := congr_fun (congr_arg Subtype.val hx₁) f.1
      rw [hfx₁]
      exact ⟨hq f.1 f.2, hr f.1 f.2⟩
    · intro x hx
      rw [← hVU]
      apply hWsub
      intro f hf
      have hmem : (⟨f.1, hn f hf⟩, q f hf, r f hf) ∈ b :=
        Finset.mem_image.mpr ⟨⟨f, hf⟩, Finset.mem_attach _ _, rfl⟩
      exact hIoo f hf (hx _ hmem)
  have hD_dense_Y : Dense (πY '' D) := by
    rw [dense_iff_inter_open]
    intro U hU_open hU_ne
    obtain ⟨n, b, hne_b, hbU⟩ := hbox_in_open hU_open hU_ne
    let xd : X := Classical.choose hne_b
    have hxd_box : xd ∈ boxOf b := Classical.choose_spec hne_b
    have hxd_D : xd ∈ D := mem_iUnion.mpr ⟨n + 1, Or.inr ⟨⟨b, hne_b⟩, rfl⟩⟩
    exact ⟨πY xd, hbU xd hxd_box, xd, hxd_D, rfl⟩
  have hmin_Y : ∀ y : Y, Dense (MulAction.orbit H y) := by
    intro y
    rw [dense_iff_inter_open]
    intro U hU_open hU_ne
    obtain ⟨n, b, hne_b, hbU⟩ := hbox_in_open hU_open hU_ne
    obtain ⟨x, rfl⟩ := hπY_surj y
    obtain ⟨g, hg_cov, hgx⟩ := hboxCov b hne_b x
    have hg_H : g ∈ H := mem_iUnion.mpr
      ⟨n + 1, Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨b, hne_b⟩, hg_cov⟩))⟩
    let gh : H := ⟨g, hg_H⟩
    exact ⟨gh • πY x, by rw [hπY_smul]; exact hbU _ hgx, gh, rfl⟩
  -- Step: Prove (Y, H) is WAP and ū ∈ E(Y, H)!
  let EH : Set (X → X) := closure (range fun (h : H) (x : X) => h.1 • x)
  have hEH_sub : EH ⊆ OMA.S_mo_211099.envelopingSemigroup G X :=
    closure_mono fun _ ⟨h, hh⟩ => ⟨h.1, hh⟩
  have hEH_comp : IsCompact EH := isClosed_closure.isCompact
  have hEH_resp : ∀ q ∈ EH, ∀ x₁ x₂ : X, πY x₁ = πY x₂ → πY (q x₁) = πY (q x₂) := by
    intro q hq x₁ x₂ h12
    apply Subtype.ext; ext f
    have hcl : IsClosed {p : X → X | f.1 (p x₁) = f.1 (p x₂)} :=
      isClosed_eq (f.1.continuous.comp (continuous_apply x₁))
        (f.1.continuous.comp (continuous_apply x₂))
    have hsub : (range fun (h : H) (x : X) => h.1 • x) ⊆ {p : X → X | f.1 (p x₁) = f.1 (p x₂)} := by
      rintro _ ⟨h, rfl⟩
      exact congr_fun (congr_arg Subtype.val h12) (shiftF h f)
    exact closure_minimal hsub hcl hq
  let desc : (X → X) → (Y → Y) := fun q y => πY (q (Classical.choose (hπY_surj y)))
  have hdesc_apply : ∀ q ∈ EH, ∀ x : X, desc q (πY x) = πY (q x) := by
    intro q hq x
    exact hEH_resp q hq _ x (Classical.choose_spec (hπY_surj (πY x)))
  have hdesc_cont_y : ∀ q ∈ EH, Continuous (desc q) := by
    intro q hq
    have hquot : Topology.IsQuotientMap πY :=
      (hπY_cont.isClosedMap).isQuotientMap hπY_cont hπY_surj
    rw [hquot.continuous_iff]
    have heq : desc q ∘ πY = πY ∘ q := funext fun x => hdesc_apply q hq x
    rw [heq]
    exact hπY_cont.comp (hWAP q (hEH_sub hq))
  have hdesc_cont_q : ContinuousOn desc EH := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_pi fun y => ?_
    obtain ⟨x, rfl⟩ := hπY_surj y
    change Continuous (fun q : ↥EH => desc q.1 (πY x))
    have heq : (fun q : ↥EH => desc q.1 (πY x)) = (fun q : ↥EH => πY (q.1 x)) :=
      funext fun q => hdesc_apply q.1 q.2 x
    rw [heq]
    exact hπY_cont.comp ((continuous_apply x).comp continuous_subtype_val)
  have hEY_sub : OMA.S_mo_211099.envelopingSemigroup H Y ⊆ desc '' EH := by
    have hcl : IsClosed (desc '' EH) := (hEH_comp.image_of_continuousOn hdesc_cont_q).isClosed
    refine closure_minimal ?_ hcl
    rintro _ ⟨h, rfl⟩
    refine ⟨fun x => h.1 • x, subset_closure ⟨h, rfl⟩, ?_⟩
    ext y
    obtain ⟨x, rfl⟩ := hπY_surj y
    rw [hdesc_apply _ (subset_closure ⟨h, rfl⟩) x, ← hπY_smul]
  have hWAP_Y : ∀ r ∈ OMA.S_mo_211099.envelopingSemigroup H Y, Continuous r := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := hEY_sub hr
    exact hdesc_cont_y q hq
  -- Prove ū ∈ E(Y, H) using a diagonal sequence h_k ∈ H approximating u on D for all f ∈ ℱ.
  have hū_mem_EY : ū ∈ OMA.S_mo_211099.envelopingSemigroup H Y := by
    have : Nonempty ↥D := ⟨⟨x₀, hx₀_mem⟩⟩
    have : Nonempty ↥ℱ := ⟨⟨f₀, hf₀_mem⟩⟩
    obtain ⟨enumD, henumD⟩ := exists_surjective_nat ↥D
    obtain ⟨enumF, henumF⟩ := exists_surjective_nat ↥ℱ
    have hseq : ∀ k : ℕ, ∃ h : H, ∀ i ≤ k, ∀ j ≤ k,
        |(enumF j).1 (h.1 • (enumD i).1) - (enumF j).1 (u (enumD i).1)| < 1 / ((k : ℝ) + 1) := by
      intro k
      let SD : Finset ↥D := (Finset.range (k + 1)).image enumD
      let SF : Finset ↥ℱ := (Finset.range (k + 1)).image enumF
      obtain ⟨n₁, hn₁⟩ := hfin_D SD
      obtain ⟨n₂, hn₂⟩ := hfin_F SF
      let n := max n₁ n₂
      let SDn : Finset ↥(stage n).D := SD.attach.image fun x =>
        ⟨x.1.1, (hstage_le (le_max_left n₁ n₂)).2.2 (hn₁ x.1 x.2)⟩
      let SFn : Finset ↥(stage n).F := SF.attach.image fun f =>
        ⟨f.1.1, (hstage_le (le_max_right n₁ n₂)).1 (hn₂ f.1 f.2)⟩
      let g : G := approxG (SDn, SFn, k)
      have hgH : g ∈ H := mem_iUnion.mpr ⟨n + 1, Or.inr ⟨(SDn, SFn, k), rfl⟩⟩
      refine ⟨⟨g, hgH⟩, fun i hi j hj => ?_⟩
      have hiSD : enumD i ∈ SD := Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩
      have hjSF : enumF j ∈ SF := Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
      have hiSDn : ⟨(enumD i).1, (hstage_le (le_max_left n₁ n₂)).2.2 (hn₁ _ hiSD)⟩ ∈ SDn :=
        Finset.mem_image.mpr ⟨⟨enumD i, hiSD⟩, Finset.mem_attach _ _, rfl⟩
      have hjSFn : ⟨(enumF j).1, (hstage_le (le_max_right n₁ n₂)).1 (hn₂ _ hjSF)⟩ ∈ SFn :=
        Finset.mem_image.mpr ⟨⟨enumF j, hjSF⟩, Finset.mem_attach _ _, rfl⟩
      exact happroxG (SDn, SFn, k) _ hiSDn _ hjSFn
    choose hk hhk using hseq
    let seq : ℕ → X → X := fun k x => (hk k).1 • x
    have hseq_EH : ∀ k, seq k ∈ EH := fun k => subset_closure ⟨hk k, rfl⟩
    obtain ⟨q, hqEH, hq_clust⟩ := hEH_comp.exists_clusterPt (f := Filter.map seq atTop)
      (by rw [Filter.le_principal_iff, Filter.mem_map]; exact Filter.Eventually.of_forall hseq_EH)
    have hdesc_q_mem : desc q ∈ OMA.S_mo_211099.envelopingSemigroup H Y := by
      change desc q ∈ closure (range fun (h : H) (y : Y) => h • y)
      rw [mem_closure_iff]
      intro W hW hqW
      have hpre_open : IsOpen ((↑) ⁻¹' (desc ⁻¹' W) : Set ↥EH) :=
        hW.preimage (continuousOn_iff_continuous_domRestrict.mp hdesc_cont_q)
      obtain ⟨U, hU_open, hUW⟩ := isOpen_induced_iff.mp hpre_open
      have hqU : q ∈ U := by
        have : (⟨q, hqEH⟩ : ↥EH) ∈ ((↑) : ↥EH → (X → X)) ⁻¹' U := by
          rw [hUW]; exact hqW
        exact this
      obtain ⟨r, hrU, ⟨h, rfl⟩⟩ := mem_closure_iff.mp hqEH U hU_open hqU
      have hrW : desc (fun x => h.1 • x) ∈ W := by
        have : (⟨fun x => h.1 • x, subset_closure ⟨h, rfl⟩⟩ : ↥EH) ∈ ((↑) : ↥EH → (X → X)) ⁻¹' U := hrU
        rw [hUW] at this; exact this
      have heq : desc (fun x => h.1 • x) = fun y : Y => h • y := by
        ext y; obtain ⟨x, rfl⟩ := hπY_surj y
        rw [hdesc_apply _ (subset_closure ⟨h, rfl⟩) x, ← hπY_smul]
      exact ⟨fun y => h • y, heq ▸ hrW, h, rfl⟩
    have hagree_D : EqOn (desc q) ū (πY '' D) := by
      rintro _ ⟨x, hxD, rfl⟩
      rw [hdesc_apply q hqEH x, hπY_u x]
      apply Subtype.ext; ext f
      obtain ⟨i, hi⟩ := henumD ⟨x, hxD⟩
      obtain ⟨j, hj⟩ := henumF f
      have htend : Tendsto (fun k => f.1 (seq k x)) atTop (𝓝 (f.1 (u x))) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨max N (max i j), fun k hk_ge => ?_⟩
        rw [Real.dist_eq]
        have hi_le : i ≤ k := (le_max_left i j).trans ((le_max_right N _).trans hk_ge)
        have hj_le : j ≤ k := (le_max_right i j).trans ((le_max_right N _).trans hk_ge)
        have hN_le : N ≤ k := (le_max_left N _).trans hk_ge
        have hlt := hhk k i hi_le j hj_le
        have hix : (enumD i).1 = x := congr_arg Subtype.val hi
        have hjf : (enumF j).1 = f.1 := congr_arg Subtype.val hj
        rw [hix, hjf] at hlt
        calc |f.1 (seq k x) - f.1 (u x)| < 1 / ((k : ℝ) + 1) := hlt
          _ ≤ 1 / ((N : ℝ) + 1) := by gcongr
          _ < ε := hN
      have hclust_f : MapClusterPt (f.1 (q x)) atTop (fun k => f.1 (seq k x)) := by
        have hcont_ev : Continuous (fun p : X → X => f.1 (p x)) :=
          f.1.continuous.comp (continuous_apply x)
        exact hq_clust.map hcont_ev.continuousAt tendsto_map
      by_contra hne_val
      obtain ⟨U₁, U₂, hU₁, hU₂, h1, h2, hdisj⟩ := t2_separation hne_val
      have hev : ∀ᶠ k in atTop, f.1 (seq k x) ∈ U₂ := htend.eventually (hU₂.mem_nhds h2)
      have hfr : ∃ᶠ k in atTop, f.1 (seq k x) ∈ U₁ :=
        (mapClusterPt_iff_frequently.mp hclust_f) U₁ (hU₁.mem_nhds h1)
      obtain ⟨k, hk1, hk2⟩ := (hfr.and_eventually hev).exists
      exact Set.disjoint_left.mp hdisj hk1 hk2
    have hdesc_eq_u : desc q = ū :=
      Continuous.ext_on hD_dense_Y (hdesc_cont_y q hqEH) hū_cont hagree_D
    exact hdesc_eq_u ▸ hdesc_q_mem
  -- Define fY : C(Y, ℝ) from f₀ ∈ ℱ and derive False via no_proper_idempotent_metrizable!
  let fY : C(Y, ℝ) := ⟨fun y => y.1 ⟨f₀, hf₀_mem⟩,
    (continuous_apply (⟨f₀, hf₀_mem⟩ : ↥ℱ)).comp continuous_subtype_val⟩
  have hfY_Icc : ∀ y : Y, fY y ∈ Icc (0 : ℝ) 1 := by
    intro y; obtain ⟨x, rfl⟩ := hπY_surj y; exact hf₀_Icc x
  have hfY_y₀ : fY (πY x₀) = 1 := hf₀_x₀ (mem_singleton x₀)
  have hfY_u : ∀ y : Y, fY (ū y) = 0 := by
    intro y; obtain ⟨x, rfl⟩ := hπY_surj y
    rw [hπY_u x]
    exact hf₀_u (mem_range_self x)
  exact no_proper_idempotent_metrizable hmin_Y hWAP_Y ū hū_mem_EY fY hfY_Icc (πY x₀) hfY_y₀ hfY_u

end GeneralReduction

end Mo211099

theorem OMA.solution : type_of% @OMA.S_mo_211099.main := by
  intro G X _ _ _ _ _ _ hmin hWAP
  exact Mo211099.distal_of_unique_idempotent
    (fun u hu huu => Mo211099.exists_unique_idempotent_general hmin hWAP u hu huu)
