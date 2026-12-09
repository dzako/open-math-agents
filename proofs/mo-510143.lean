import OMAStatements.S_mo_510143

/-!
For a scheme epimorphism, an affine cover can be indexed by the points of the source.
On its affine charts we descend from the kernels of restriction to the source. The
successor step tests sections against the closed subschemes given by the current ideals.

Localization at a single section commutes with the decreasing intersection at the
first uncountable ordinal. Its denominators are powers with natural number exponents.
The stabilized ideals therefore define an ideal sheaf contained in the kernel of the
epimorphism. A closed immersion that is also epic is an isomorphism, so this kernel
vanishes. Cardinal bounds on the quotient rings at each stage now bound the final
affine chart rings. We encode a basis of affine opens as a small diagram to conclude.
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace SchemeQuotientGeometry

theorem epi_left {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) [Epi f] : Epi f.left := by
  constructor
  intro Z g h he
  let T : Over S := Over.mk (Limits.prod.snd : Z ⨯ S ⟶ S)
  let g' : Y ⟶ T := Over.homMk (Limits.prod.lift g Y.hom) (Limits.prod.lift_snd _ _)
  let h' : Y ⟶ T := Over.homMk (Limits.prod.lift h Y.hom) (Limits.prod.lift_snd _ _)
  have hc : f ≫ g' = f ≫ h' := by
    apply Over.OverMorphism.ext
    change f.left ≫ Limits.prod.lift g Y.hom = f.left ≫ Limits.prod.lift h Y.hom
    apply Limits.prod.hom_ext <;> simp [he]
  have hg : g' = h' := (cancel_epi f).mp hc
  have eq := congrArg (fun q : Y ⟶ T ↦ q.left ≫ Limits.prod.fst) hg
  change Limits.prod.lift g Y.hom ≫ Limits.prod.fst =
    Limits.prod.lift h Y.hom ≫ Limits.prod.fst at eq
  simpa only [Limits.prod.lift_fst] using eq

theorem eq_top_of_epi_open {Y : Scheme.{u}} (U : Y.Opens) [Epi U.ι] : U = ⊤ := by
  have hh : pushout.inl U.ι U.ι = pushout.inr U.ι U.ι :=
    (cancel_epi U.ι).mp pushout.condition
  apply top_unique
  intro y hy
  let F := span U.ι U.ι
  have hyy : colimit.ι F WalkingSpan.left y = colimit.ι F WalkingSpan.right y :=
    congrArg (fun m : Y ⟶ pushout U.ι U.ι ↦ m y) hh
  obtain ⟨i, fl, fr, x, hx, _⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff F).mp hyy
  cases i with
  | none =>
    have hf : fl = WalkingSpan.Hom.fst := Subsingleton.elim _ _
    subst fl
    have hv : U.ι x = y := hx
    exact hv ▸ x.2
  | some j =>
    cases j
    · change WidePushoutShape.Hom (some WalkingPair.left) (some WalkingPair.right) at fr
      cases fr
    · change WidePushoutShape.Hom (some WalkingPair.right) (some WalkingPair.left) at fl
      cases fl

theorem specializes_image {X Y : Scheme.{u}} (f : X ⟶ Y) [Epi f] (y : Y) :
    ∃ x : X, Specializes y (f x) := by
  classical
  by_contra hn
  let U : Y.Opens := ⟨(closure ({y} : Set Y))ᶜ, isClosed_closure.isOpen_compl⟩
  have hU : Set.range f ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    have hx : f x ∈ U := by
      change f x ∉ closure ({y} : Set Y)
      intro h
      exact hn ⟨x, specializes_iff_mem_closure.mpr h⟩
    exact ⟨⟨f x, hx⟩, rfl⟩
  let g : X ⟶ U.toScheme := IsOpenImmersion.lift U.ι f hU
  have hg : g ≫ U.ι = f := IsOpenImmersion.lift_fac _ _ _
  let : Epi (g ≫ U.ι) := hg ▸ inferInstanceAs (Epi f)
  have : Epi U.ι := epi_of_epi g U.ι
  have hy : y ∈ U := (eq_top_of_epi_open U).symm ▸ Set.mem_univ y
  exact hy (subset_closure (Set.mem_singleton y))

theorem bounded_affine_cover {X Y : Scheme.{u}} (f : X ⟶ Y) [Epi f] :
    ∃ U : X → Y.affineOpens, (⨆ x, (U x).1) = ⊤ := by
  classical
  have h : ∀ x : X, ∃ U : Y.affineOpens, f x ∈ U.1 := by
    intro x
    obtain ⟨U, hU, hx, _⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (f x)) isOpen_univ
    obtain ⟨Ua, hUa, rfl⟩ := hU
    exact ⟨⟨Ua, hUa⟩, hx⟩
  choose U hU using h
  refine ⟨U, top_unique fun y _ ↦ ?_⟩
  obtain ⟨x, hx⟩ := specializes_image f y
  exact Opens.mem_iSup.mpr ⟨x, hx.mem_open (U x).1.isOpen (hU x)⟩

end SchemeQuotientGeometry

open Cardinal Ordinal

namespace SchemeQuotientDescent

private theorem exists_exponent_at_all_stages {P : Ordinal.{u} → ℕ → Prop}
    (hP : ∀ {a b}, a ≤ b → ∀ n, P b n → P a n)
    (h : ∀ a < (ω₁ : Ordinal.{u}), ∃ n, P a n) :
    ∃ n, ∀ a < (ω₁ : Ordinal.{u}), P a n := by
  classical
  by_contra hn
  push Not at hn
  choose a ha hna using hn
  have hs : (⨆ n, a n) < (ω₁ : Ordinal.{u}) := Ordinal.iSup_lt_omega_one ha
  obtain ⟨n, hgood⟩ := h (⨆ n, a n) hs
  exact hna n (hP (Ordinal.le_iSup a n) n hgood)

theorem map_iInf_before_omega_one {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (s : R) [IsLocalization (Submonoid.powers s) S] {J : Ordinal.{v} → Ideal R}
    (hJ : Antitone J) :
    Ideal.map (algebraMap R S) (⨅ a : Set.Iio (ω₁ : Ordinal.{v}), J a.1) =
      ⨅ a : Set.Iio (ω₁ : Ordinal.{v}), Ideal.map (algebraMap R S) (J a.1) := by
  apply le_antisymm
  · exact le_iInf fun a ↦ Ideal.map_mono (iInf_le _ a)
  · intro x hx
    obtain ⟨r, t, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers s) x
    have hstage : ∀ a < (ω₁ : Ordinal.{v}), ∃ n : ℕ, s ^ n * r ∈ J a := by
      intro a ha
      have hxa := (Ideal.mem_iInf.mp hx) ⟨a, ha⟩
      simpa only [IsLocalization.mk'_mem_map_algebraMap_iff, Submonoid.mem_powers_iff,
        exists_exists_eq_and] using hxa
    obtain ⟨n, hn⟩ :=
      exists_exponent_at_all_stages (P := fun a n ↦ s ^ n * r ∈ J a)
        (fun hab k hk ↦ hJ hab hk) hstage
    simp only [IsLocalization.mk'_mem_map_algebraMap_iff, Submonoid.mem_powers_iff,
      exists_exists_eq_and, Ideal.mem_iInf]
    exact ⟨n, fun a ↦ hn a.1 a.2⟩

section Decreasing

variable {L : Type u} [CompleteLattice L]

noncomputable def decrease (F : L → L) (start : L) (a : Ordinal.{v}) : L :=
  (transfiniteIterate (I := Lᵒᵈ) F a start : Lᵒᵈ)

@[simp] theorem decrease_zero (F : L → L) (start : L) : decrease F start (0 : Ordinal.{v}) = start := by
  exact transfiniteIterate_bot (I := Lᵒᵈ) F start

@[simp] theorem decrease_succ (F : L → L) (start : L) (a : Ordinal.{v}) :
    decrease F start (a + 1) = F (decrease F start a) := by
  rw [← Order.succ_eq_add_one]
  exact transfiniteIterate_succ (I := Lᵒᵈ) F start a (not_isMax a)

theorem decrease_limit (F : L → L) (start : L) {a : Ordinal.{v}} (ha : Order.IsSuccLimit a) :
    decrease F start a = ⨅ b : Set.Iio a, decrease F start b.1 :=
  transfiniteIterate_limit (I := Lᵒᵈ) F start a ha

theorem decrease_antitone (F : L → L) (start : L) (hF : ∀ i, F i ≤ i) :
    Antitone (fun a : Ordinal.{v} ↦ decrease F start a) :=
  monotone_transfiniteIterate (I := Lᵒᵈ) F start hF

theorem decrease_fixed (F : L → L) (start : L) (hF : ∀ i, F i ≤ i)
    (hc : ∀ I : Ordinal.{v} → L, Antitone I →
      (⨅ a : Set.Iio (ω₁ : Ordinal.{v}), F (I a.1)) ≤
        F (⨅ a : Set.Iio (ω₁ : Ordinal.{v}), I a.1)) :
    decrease F start (ω₁ : Ordinal.{v}) = F (decrease F start (ω₁ : Ordinal.{v})) := by
  apply le_antisymm ?_ (hF _)
  have hlim : Order.IsSuccLimit (ω₁ : Ordinal.{v}) := Cardinal.isSuccLimit_omega 1
  rw [decrease_limit F start hlim]
  refine le_trans ?_ (hc _ (decrease_antitone F start hF))
  refine le_iInf fun a ↦ ?_
  rw [← decrease_succ F start a.1]
  exact iInf_le (fun b : Set.Iio (ω₁ : Ordinal.{v}) ↦ decrease F start b.1)
    ⟨a.1 + 1, hlim.succ_lt_iff.mpr a.2⟩

end Decreasing

end SchemeQuotientDescent

open Cardinal Ordinal

namespace SchemeQuotientBounds

noncomputable def stageBound (base : Cardinal.{u}) (a : Ordinal.{u}) : Cardinal.{u} :=
  ℶ_ (base.ord + ω * (a + 1))

theorem base_le_stage (base : Cardinal.{u}) (a : Ordinal.{u}) :
    base ≤ stageBound base a :=
  (le_beth_ord base).trans (beth_le_beth.mpr le_self_add)

theorem stage_succ (base : Cardinal.{u}) (a : Ordinal.{u}) :
    (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ stageBound base a) ≤ stageBound base (a + 1) := by
  rw [stageBound, ← beth_add_one, ← beth_add_one, stageBound, mul_add_one ω (a + 1), ← add_assoc]
  apply beth_le_beth.mpr
  rw [add_assoc]
  exact add_le_add_right (by simpa only [one_add_one_eq_two, Nat.cast_ofNat] using
    (Ordinal.natCast_lt_omega0 2).le) _

theorem stages_before {base : Cardinal.{u}} {a b : Ordinal.{u}} (h : a < b) :
    stageBound base a ≤ ℶ_ (base.ord + ω * b) := by
  have hs : a + 1 ≤ b := by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt h
  exact beth_le_beth.mpr (add_le_add_right (mul_le_mul_right hs _) _)

theorem stage_limit_room (base : Cardinal.{u}) (a : Ordinal.{u}) :
    2 ^ (ℶ_ (base.ord + ω * a)) ≤ stageBound base a := by
  rw [← beth_add_one, stageBound, mul_add_one, ← add_assoc]
  exact beth_le_beth.mpr (add_le_add_right (by simpa using (Ordinal.natCast_lt_omega0 1).le) _)

theorem mk_pi_le_two_power {T : Type u} {V : T → Type u} (c : Cardinal.{u})
    (hc : ℵ₀ ≤ c) (hT : #T ≤ c) (hV : ∀ t, #(V t) ≤ c) :
    #(∀ t, V t) ≤ 2 ^ c := by
  classical
  let e (t : T) : V t ↪ c.out :=
    Classical.choice ((Cardinal.le_def (V t) c.out).mp (by simpa using hV t))
  have h : #(∀ t, V t) ≤ #(T → c.out) :=
    Cardinal.mk_le_of_injective (f := fun v t ↦ e t (v t)) (by
      intro a b hab
      funext t
      exact (e t).injective (congrFun hab t))
  exact h.trans (by
    rw [Cardinal.mk_arrow, Cardinal.mk_out, Cardinal.lift_id, Cardinal.lift_id,
      ← Cardinal.power_self_eq hc]
    exact Cardinal.power_le_power_left (aleph0_pos.trans_le hc).ne' hT)

theorem quotient_iInf_le {R : Type u} [CommRing R] {ι : Type u} (I : ι → Ideal R)
    (c : Cardinal.{u}) (hc : ℵ₀ ≤ c) (hi : #ι ≤ c) (h : ∀ i, #(R ⧸ I i) ≤ c) :
    #(R ⧸ (⨅ i, I i)) ≤ 2 ^ c := by
  let φ (i : ι) : R ⧸ (⨅ j, I j) →+* R ⧸ I i :=
    Ideal.quotientMap (I i) (RingHom.id R) (by simpa using iInf_le I i)
  have hf : Function.Injective (fun r i ↦ φ i r) := by
    intro x y hxy
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.Quotient.eq]
    apply Ideal.mem_iInf.mpr
    intro i
    exact Ideal.Quotient.eq.mp (congrFun hxy i)
  exact (Cardinal.mk_le_of_injective hf).trans (mk_pi_le_two_power c hc hi h)

end SchemeQuotientBounds

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace SchemeQuotientKernel

abbrev chartRing {Y : Scheme.{u}} (U : Y.affineOpens) := Γ(Y, U.1)

def closedChart {Y : Scheme.{u}} (U : Y.affineOpens) (I : Ideal (chartRing U)) :
    Spec (CommRingCat.of (chartRing U ⧸ I)) ⟶ Y :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ U.2.fromSpec

@[simp] theorem closedChart_preimage {Y : Scheme.{u}} (U : Y.affineOpens)
    (I : Ideal (chartRing U)) : closedChart U I ⁻¹ᵁ U.1 = ⊤ := by
  change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) ⁻¹ᵁ
    (U.2.fromSpec ⁻¹ᵁ U.1) = ⊤
  have hv : (U.2.fromSpec ⁻¹ᵁ U.1) = ⊤ := U.2.fromSpec_preimage_self
  rw [hv, Opens.map_top]

theorem closedChart_app_ker {Y : Scheme.{u}} (U : Y.affineOpens) (I : Ideal (chartRing U)) :
    RingHom.ker ((closedChart U I).app U.1).hom = I := by
  let q := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let Z := Spec (CommRingCat.of (chartRing U ⧸ I))
  have hU : IsAffineOpen U.1 := U.2
  have hpre := closedChart_preimage U I
  have hcomp : (Spec.map q ≫ hU.fromSpec) ⁻¹ᵁ U.1 = ⊤ := hpre
  have hcomp' : ⊤ ≤ (Spec.map q) ⁻¹ᵁ (hU.fromSpec ⁻¹ᵁ U.1) := hcomp.ge
  have eq : (closedChart U I).appLE U.1 ⊤ hpre.ge =
      q ≫ (Scheme.ΓSpecIso _).inv := by
    change (Spec.map q ≫ hU.fromSpec).appLE U.1 ⊤ hcomp.ge =
      q ≫ (Scheme.ΓSpecIso _).inv
    rw [Scheme.ΓSpecIso_inv_naturality]
    refine (Scheme.Hom.comp_appLE (Spec.map q) hU.fromSpec U.1 ⊤ hcomp.ge).trans ?_
    change hU.fromSpec.app U.1 ≫
      (Spec.map q).appLE (hU.fromSpec ⁻¹ᵁ U.1) ⊤ hcomp' = _
    rw [IsAffineOpen.fromSpec_app_self, Category.assoc, Scheme.Hom.map_appLE]
    rfl
  have heq : (closedChart U I).app U.1 ≫ Z.presheaf.map (eqToHom hpre.symm).op =
      q ≫ (Scheme.ΓSpecIso _).inv := eq
  ext a
  rw [RingHom.mem_ker, ← map_eq_zero_iff
    (Z.presheaf.map (eqToHom hpre.symm).op).hom
    (ConcreteCategory.bijective_of_isIso (Z.presheaf.map (eqToHom hpre.symm).op)).injective,
    ← CommRingCat.comp_apply, heq, CommRingCat.comp_apply,
    map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).injective]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem restriction_ker_le {X Y : Scheme.{u}} (g : X ⟶ Y) {V W : Y.Opens} (h : W ≤ V) :
    (RingHom.ker (g.app V).hom).map (Y.presheaf.map (homOfLE h).op).hom ≤
      RingHom.ker (g.app W).hom := by
  refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_
  rw [Ideal.mem_comap, RingHom.mem_ker, ← CommRingCat.comp_apply, g.naturality,
    CommRingCat.comp_apply, ha, map_zero]

theorem map_ker_basicOpen {X Y : Scheme.{u}} (g : X ⟶ Y) (V : Y.affineOpens)
    (hV : IsCompact ((g ⁻¹ᵁ V.1 : X.Opens) : Set X)) (s : chartRing V) :
    (RingHom.ker (g.app V.1).hom).map
        (Y.presheaf.map (homOfLE (Y.basicOpen_le s)).op).hom =
      RingHom.ker (g.app (Y.basicOpen s)).hom := by
  refine le_antisymm (restriction_ker_le g _) ?_
  intro x hx
  have := V.2.isLocalization_basicOpen s
  obtain ⟨a, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (.powers s) x
  refine (IsLocalization.mk'_mem_map_algebraMap_iff _ _ _ _ _).mpr ?_
  suffices ∃ (W : X.Opens) (hW : W = X.basicOpen ((g.app V.1).hom s)),
      letI := hW.trans_le (X.basicOpen_le _)
      ((g.app V.1).hom a |_ W) = 0 by
    obtain ⟨_, rfl, hh⟩ := this
    obtain ⟨m, hm⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact
      X (U := g ⁻¹ᵁ V.1) hV (g.app V.1 a) (g.app V.1 s) hh
    exact ⟨_, ⟨m, rfl⟩, by simpa using hm⟩
  refine ⟨g ⁻¹ᵁ Y.basicOpen s, by simp, ?_⟩
  replace hx : (Y.presheaf.map (homOfLE (Y.basicOpen_le s)).op ≫ g.app _).hom a = 0 := by
    trans (g.app (Y.basicOpen s)).hom (algebraMap (chartRing V) _ a)
    · simp [-NatTrans.naturality, RingHom.algebraMap_toAlgebra]
    · rw [RingHom.mem_ker] at hx
      rw [← IsLocalization.mk'_spec' (M := .powers s), map_mul, hx, mul_zero]
  rwa [g.naturality] at hx

theorem closedChart_ker_basicOpen {Y : Scheme.{u}} (U : Y.affineOpens)
    (I : Ideal (chartRing U)) (s : chartRing U) :
    RingHom.ker ((closedChart U I).app (Y.basicOpen s)).hom =
      I.map (Y.presheaf.map (homOfLE (Y.basicOpen_le s)).op).hom := by
  rw [← map_ker_basicOpen (closedChart U I) U, closedChart_app_ker]
  rw [closedChart_preimage]
  exact isCompact_univ

theorem app_zero_of_cover {X Y : Scheme.{u}} (g : X ⟶ Y) {ι : Type*} {V : Y.Opens}
    (W : ι → Y.Opens) (hW : ∀ i, W i ≤ V)
    (hcover : ∀ x : X, g x ∈ V → ∃ i, g x ∈ W i)
    (a : Γ(Y, V)) (h : ∀ i, g.app (W i) (Y.presheaf.map (homOfLE (hW i)).op a) = 0) :
    g.app V a = 0 := by
  apply X.IsSheaf.section_ext
  intro x hx
  obtain ⟨i, hi⟩ := hcover x hx
  let j : (g ⁻¹ᵁ W i) ⟶ (g ⁻¹ᵁ V) := (Opens.map g.base).map (homOfLE (hW i))
  have eq := congrArg (fun m : Γ(Y, V) ⟶ Γ(X, g ⁻¹ᵁ W i) ↦ m a)
    (g.naturality (homOfLE (hW i)).op)
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply, h i] at eq
  refine ⟨g ⁻¹ᵁ W i, j.le, hi, ?_⟩
  rw [map_zero]
  exact eq.symm

end SchemeQuotientKernel

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Cardinal Ordinal
open SchemeQuotientDescent SchemeQuotientKernel

namespace SchemeQuotientStable

variable {X Y : Scheme.{u}} {ι : Type u} (U : ι → Y.affineOpens)

abbrev Family := ∀ i, Ideal (chartRing (U i))

def start (f : X ⟶ Y) : Family U := fun i ↦ RingHom.ker (f.app (U i).1).hom

def step (I : Family U) : Family U := fun i ↦
  I i ⊓ ⨅ j, RingHom.ker ((closedChart (U j) (I j)).app (U i).1).hom

theorem step_le (I : Family U) : step U I ≤ I := fun _ ↦ inf_le_left

theorem kernel_iInf {V : Y.Opens} (A : Y.affineOpens) (I : Ordinal.{u} → Ideal (chartRing A))
    (hI : Antitone I) :
    (⨅ a : Set.Iio (ω₁ : Ordinal.{u}), RingHom.ker ((closedChart A (I a.1)).app V).hom) ≤
      RingHom.ker ((closedChart A (⨅ a : Set.Iio (ω₁ : Ordinal.{u}), I a.1)).app V).hom := by
  intro x hx
  let J := ⨅ a : Set.Iio (ω₁ : Ordinal.{u}), I a.1
  let g := closedChart A J
  let T := {s : chartRing A // Y.basicOpen s ≤ V}
  apply app_zero_of_cover g (ι := T) (fun s ↦ Y.basicOpen s.1) (fun s ↦ s.2)
  · intro y hy
    have hyA : g y ∈ A.1 := by
      change y ∈ g ⁻¹ᵁ A.1
      simp [g, closedChart_preimage]
    obtain ⟨s, hs, hys⟩ := A.2.exists_basicOpen_le ⟨g y, hy⟩ hyA
    exact ⟨⟨s, hs⟩, hys⟩
  · intro s
    change _ ∈ RingHom.ker ((closedChart A J).app (Y.basicOpen s.1)).hom
    rw [closedChart_ker_basicOpen]
    have := A.2.isLocalization_basicOpen s.1
    change Y.presheaf.map (homOfLE s.2).op x ∈
      Ideal.map (algebraMap _ _) (⨅ a : Set.Iio (ω₁ : Ordinal.{u}), I a.1)
    rw [map_iInf_before_omega_one s.1 hI, Ideal.mem_iInf]
    intro a
    have ha := (Ideal.mem_iInf.mp hx) a
    change _ ∈ (I a.1).map (Y.presheaf.map (homOfLE (Y.basicOpen_le s.1)).op).hom
    rw [← closedChart_ker_basicOpen A (I a.1) s.1]
    exact restriction_ker_le (closedChart A (I a.1)) s.2
      (Ideal.mem_map_of_mem _ ha)

theorem step_continuous (I : Ordinal.{u} → Family U) (hI : Antitone I) :
    (⨅ a : Set.Iio (ω₁ : Ordinal.{u}), step U (I a.1)) ≤
      step U (⨅ a : Set.Iio (ω₁ : Ordinal.{u}), I a.1) := by
  intro i x hx
  simp only [iInf_apply, step, Ideal.mem_inf, Ideal.mem_iInf] at hx ⊢
  refine ⟨fun a ↦ (hx a).1, fun j ↦ ?_⟩
  have he : ((⨅ a : Set.Iio (ω₁ : Ordinal.{u}), I a.1) : Family U) j =
      ⨅ a : Set.Iio (ω₁ : Ordinal.{u}), I a.1 j := iInf_apply
  let K (J : Ideal (chartRing (U j))) : Ideal (chartRing (U i)) :=
    RingHom.ker ((closedChart (U j) J).app (U i).1).hom
  change x ∈ K ((⨅ a : Set.Iio (ω₁ : Ordinal.{u}), I a.1) j)
  exact (congrArg K he).symm ▸ kernel_iInf (U j) (fun a ↦ I a j)
    (fun _ _ hab ↦ hI hab j) (Ideal.mem_iInf.mpr (fun a ↦ (hx a).2 j))

def stages (f : X ⟶ Y) (a : Ordinal.{u}) : Family U :=
  decrease (step U) (start U f) a

theorem stages_antitone (f : X ⟶ Y) : Antitone (stages U f) :=
  decrease_antitone _ _ (step_le U)

theorem stages_fixed (f : X ⟶ Y) : stages U f ω₁ = step U (stages U f ω₁) :=
  decrease_fixed _ _ (step_le U) (step_continuous U)

def tested (f : X ⟶ Y) (I : Family U) (V : Y.Opens) : Ideal Γ(Y, V) :=
  RingHom.ker (f.app V).hom ⊓ ⨅ i, RingHom.ker ((closedChart (U i) (I i)).app V).hom

theorem tested_map_le (f : X ⟶ Y) (I : Family U) {V W : Y.Opens} (h : W ≤ V) :
    (tested U f I V).map (Y.presheaf.map (homOfLE h).op).hom ≤ tested U f I W := by
  refine le_inf ((Ideal.map_mono inf_le_left).trans (restriction_ker_le f h))
    (le_iInf fun i ↦ ?_)
  exact (Ideal.map_mono (inf_le_right.trans (iInf_le _ i))).trans
    (restriction_ker_le (closedChart (U i) (I i)) h)

theorem tested_eq_own (f : X ⟶ Y) (I : Family U) (h0 : I ≤ start U f) (hI : I = step U I)
    (i : ι) : tested U f I (U i).1 = I i := by
  refine le_antisymm ?_ ?_
  · exact inf_le_right.trans ((iInf_le _ i).trans_eq (closedChart_app_ker (U i) (I i)))
  · refine le_inf (h0 i) ?_
    exact (congrFun hI i).trans_le inf_le_right

theorem tested_at_chart_basic (f : X ⟶ Y) (I : Family U) (h0 : I ≤ start U f) (hI : I = step U I)
    (i : ι) (s : chartRing (U i)) :
    tested U f I (Y.basicOpen s) = RingHom.ker ((closedChart (U i) (I i)).app (Y.basicOpen s)).hom := by
  refine le_antisymm (inf_le_right.trans (iInf_le _ i)) ?_
  rw [closedChart_ker_basicOpen, ← tested_eq_own U f I h0 hI i]
  exact tested_map_le U f I _

theorem tested_of_cover (f : X ⟶ Y) (I : Family U) {V : Y.Opens} {T : Type u}
    (W : T → Y.Opens) (hWV : ∀ t, W t ≤ V) (hV : ∀ x : V, ∃ t, x.1 ∈ W t)
    (a : Γ(Y, V)) (ha : ∀ t, Y.presheaf.map (homOfLE (hWV t)).op a ∈ tested U f I (W t)) :
    a ∈ tested U f I V := by
  refine Ideal.mem_inf.mpr ⟨?_, Ideal.mem_iInf.mpr fun i ↦ ?_⟩
  · exact app_zero_of_cover f W hWV (fun x hx ↦ hV ⟨f x, hx⟩) a
      (fun t ↦ (Ideal.mem_inf.mp (ha t)).1)
  · let g := closedChart (U i) (I i)
    exact app_zero_of_cover g W hWV (fun x hx ↦ hV ⟨g x, hx⟩) a
      (fun t ↦ Ideal.mem_iInf.mp (Ideal.mem_inf.mp (ha t)).2 i)

theorem tested_basicOpen (f : X ⟶ Y) (I : Family U)
    (hU : (⨆ i, (U i).1) = ⊤) (h0 : I ≤ start U f) (hI : I = step U I)
    (V : Y.affineOpens) (s : chartRing V) :
    (tested U f I V.1).map (Y.presheaf.map (homOfLE (Y.basicOpen_le s)).op).hom =
      tested U f I (Y.basicOpen s) := by
  classical
  refine le_antisymm (tested_map_le U f I _) ?_
  intro x hx
  have := V.2.isLocalization_basicOpen s
  obtain ⟨a, t, rfl⟩ := IsLocalization.exists_mk'_eq (.powers s) x
  have ha : algebraMap (chartRing V) Γ(Y, Y.basicOpen s) a ∈ tested U f I (Y.basicOpen s) := by
    rw [← IsLocalization.mk'_spec' (M := .powers s) Γ(Y, Y.basicOpen s) a t]
    exact Ideal.mul_mem_left _ _ hx
  have hlocal (y : V.1) :
      ∃ (W : Y.Opens) (hW : W ≤ V.1), y.1 ∈ W ∧
        ∃ n : ℕ, Y.presheaf.map (homOfLE hW).op (s ^ n * a) ∈ tested U f I W := by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hU.ge (Set.mem_univ y.1))
    obtain ⟨r, q, hq, hy⟩ := exists_basicOpen_le_affine_inter V.2 (U i).2 y.1 ⟨y.2, hi⟩
    let W := Y.basicOpen r
    have hW : W ≤ V.1 := Y.basicOpen_le r
    let g := closedChart (U i) (I i)
    let Z := Spec (CommRingCat.of (chartRing (U i) ⧸ I i))
    have htest : tested U f I W = RingHom.ker (g.app W).hom := by
      change tested U f I (Y.basicOpen r) = RingHom.ker (g.app (Y.basicOpen r)).hom
      rw [hq, tested_at_chart_basic U f I h0 hI]
    have hgW : IsCompact ((g ⁻¹ᵁ W : Z.Opens) : Set Z) := by
      change IsCompact ((g ⁻¹ᵁ Y.basicOpen r : Z.Opens) : Set Z)
      rw [hq, Scheme.preimage_basicOpen]
      have hgA : IsAffineOpen (g ⁻¹ᵁ (U i).1) := by
        rw [closedChart_preimage]
        exact isAffineOpen_top _
      exact (hgA.basicOpen (g.app (U i).1 q)).isCompact
    let R := Y.presheaf.map (homOfLE hW).op
    let sW : Γ(Y, W) := R s
    let W' := Y.basicOpen sW
    have hW's : W' ≤ Y.basicOpen s := by
      change Y.basicOpen (Y.presheaf.map (homOfLE hW).op s) ≤ _
      rw [Scheme.basicOpen_res]
      exact inf_le_right
    have hW' : W' ≤ W := Y.basicOpen_le sW
    have ha' : Y.presheaf.map (homOfLE hW').op (R a) ∈ tested U f I W' := by
      have hm := tested_map_le U f I hW's (Ideal.mem_map_of_mem _ ha)
      convert hm using 1
      change (Y.presheaf.map (homOfLE hW).op ≫ Y.presheaf.map (homOfLE hW').op) a =
        (Y.presheaf.map (homOfLE (Y.basicOpen_le s)).op ≫
          Y.presheaf.map (homOfLE hW's).op) a
      rw [← Functor.map_comp, ← Functor.map_comp]
      rfl
    have hker : Y.presheaf.map (homOfLE hW').op (R a) ∈ RingHom.ker (g.app W').hom :=
      Ideal.mem_iInf.mp (Ideal.mem_inf.mp ha').2 i
    let WA : Y.affineOpens := ⟨W, V.2.basicOpen r⟩
    have := WA.2.isLocalization_basicOpen sW
    rw [← map_ker_basicOpen g WA hgW sW] at hker
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff (.powers sW)
        Γ(Y, W') (RingHom.ker (g.app W).hom) (R a)).mp hker
    refine ⟨W, hW, hy, n, ?_⟩
    rw [htest]
    simpa only [map_mul, map_pow] using hn
  choose W hWV hyW n hn using hlocal
  obtain ⟨F, hF⟩ := V.2.isCompact.elim_finite_subcover
    (fun y ↦ (W y : Set Y)) (fun y ↦ (W y).isOpen)
    (by intro y hy; exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyW ⟨y, hy⟩⟩)
  let N := F.sup n
  refine (IsLocalization.mk'_mem_map_algebraMap_iff (.powers s) _ _ _ _).mpr
    ⟨s ^ N, ⟨N, rfl⟩, ?_⟩
  refine tested_of_cover U f I (fun y : F ↦ W y.1) (fun y ↦ hWV y.1) ?_ _ ?_
  · intro y
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hF y.2)
    obtain ⟨hzF, hy⟩ := Set.mem_iUnion.mp hz
    exact ⟨⟨z, hzF⟩, hy⟩
  · intro y
    have hny : n y.1 ≤ N := Finset.le_sup y.2
    rw [← Nat.sub_add_cancel hny, pow_add, mul_assoc, map_mul]
    exact Ideal.mul_mem_left _ _ (hn y.1)

def sheafOfFixed (f : X ⟶ Y) (I : Family U)
    (hU : (⨆ i, (U i).1) = ⊤) (h0 : I ≤ start U f) (hI : I = step U I) :
    Y.IdealSheafData where
  ideal V := tested U f I V.1
  map_ideal_basicOpen := tested_basicOpen U f I hU h0 hI

theorem sheafOfFixed_le_ker (f : X ⟶ Y) (I : Family U)
    (hU : (⨆ i, (U i).1) = ⊤) (h0 : I ≤ start U f) (hI : I = step U I) :
    sheafOfFixed U f I hU h0 hI ≤ f.ker :=
  Scheme.IdealSheafData.le_ofIdeals_iff.mpr fun _ ↦ inf_le_left

end SchemeQuotientStable

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Cardinal Ordinal
open SchemeQuotientBounds SchemeQuotientDescent SchemeQuotientKernel SchemeQuotientStable

namespace SchemeQuotientSize

theorem mk_away_le {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (r : R) [IsLocalization (.powers r) S] (c : Cardinal.{u}) (hc : ℵ₀ ≤ c) (hR : #R ≤ c) :
    #S ≤ c := by
  let q (a : R × ℕ) : S :=
    IsLocalization.mk' (M := .powers r) S a.1 ⟨r ^ a.2, ⟨a.2, rfl⟩⟩
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨a, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (.powers r) x
    exact ⟨(a, n), rfl⟩
  calc
    #S ≤ #(R × ℕ) := Cardinal.mk_le_of_surjective hq
    _ = #R * (ℵ₀ : Cardinal.{u}) := by simp [Cardinal.mk_prod]
    _ ≤ c * c := mul_le_mul' hR hc
    _ = c := Cardinal.mul_eq_self hc

theorem affine_sections_le {Y : Scheme.{u}} [IsAffine Y] (V : Y.Opens)
    (c : Cardinal.{u}) (hc : ℵ₀ ≤ c) (hY : #Γ(Y, ⊤) ≤ c) :
    #Γ(Y, V) ≤ 2 ^ c := by
  let T := {s : Γ(Y, ⊤) // Y.basicOpen s ≤ V}
  let e (a : Γ(Y, V)) (s : T) : Γ(Y, Y.basicOpen s.1) :=
    Y.presheaf.map (homOfLE s.2).op a
  have he : Function.Injective e := by
    intro a b hab
    apply Y.IsSheaf.section_ext
    intro y hy
    obtain ⟨s, hs, hys⟩ := (isAffineOpen_top Y).exists_basicOpen_le ⟨y, hy⟩ (Set.mem_univ y)
    exact ⟨_, hs, hys, congrFun hab ⟨s, hs⟩⟩
  refine (Cardinal.mk_le_of_injective he).trans
    (mk_pi_le_two_power c hc ((Cardinal.mk_le_of_injective Subtype.val_injective).trans hY) ?_)
  intro s
  have := (isAffineOpen_top Y).isLocalization_basicOpen s.1
  exact mk_away_le s.1 c hc hY

theorem spec_sections_le (R : CommRingCat.{u}) (V : (Spec R).Opens)
    (c : Cardinal.{u}) (hc : ℵ₀ ≤ c) (hR : #R ≤ c) :
    #Γ(Spec R, V) ≤ 2 ^ c :=
  affine_sections_le V c hc
    ((Cardinal.mk_congr (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.toEquiv).le.trans hR)

theorem quotient_ker_le {A B : Type u} [CommRing A] [CommRing B] (g : A →+* B) :
    #(A ⧸ RingHom.ker g) ≤ #B :=
  (Cardinal.mk_congr g.quotientKerEquivRange.toEquiv).le.trans
    (Cardinal.mk_le_of_injective Subtype.val_injective)

def seed (X : Scheme.{u}) : Cardinal.{u} :=
  max ℵ₁ (max #X #(Σ V : X.Opens, Γ(X, V)))

theorem seed_aleph1 (X : Scheme.{u}) : ℵ₁ ≤ seed X := le_max_left _ _

theorem seed_points (X : Scheme.{u}) : #X ≤ seed X :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem seed_sections (X : Scheme.{u}) (V : X.Opens) : #Γ(X, V) ≤ seed X := by
  exact (Cardinal.mk_le_of_injective (f := fun a ↦ (⟨V, a⟩ : Σ W : X.Opens, Γ(X, W)))
    (by intro a b h; simpa using h)).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem stage_card {X Y : Scheme.{u}} (f : X ⟶ Y) (U : X → Y.affineOpens)
    (a : Ordinal.{u}) : a ≤ ω₁ → ∀ i : X,
      #(chartRing (U i) ⧸ stages U f a i) ≤ stageBound (seed X) a := by
  classical
  induction a using Ordinal.limitRecOn with
  | zero =>
    intro _ i
    rw [stages, decrease_zero, start]
    exact (quotient_ker_le _).trans ((seed_sections X _).trans (base_le_stage _ _))
  | add_one a ih =>
    intro ha i
    let c := stageBound (seed X) a
    have hc : ℵ₀ ≤ c := (aleph0_lt_aleph_one.le.trans (seed_aleph1 X)).trans (base_le_stage _ _)
    have hX : #X ≤ c := (seed_points X).trans (base_le_stage _ _)
    have hi : ∀ i : X, #(chartRing (U i) ⧸ stages U f a i) ≤ c :=
      ih (le_self_add.trans ha)
    let R := chartRing (U i)
    let K : Option X → Ideal R
      | none => stages U f a i
      | some j => RingHom.ker ((closedChart (U j) (stages U f a j)).app (U i).1).hom
    have hK : (⨅ j, K j) = stages U f (a + 1) i := by
      rw [stages, decrease_succ, step, iInf_option]
      rfl
    have hp : #(R ⧸ (⨅ j, K j)) ≤ (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ c) := by
      refine quotient_iInf_le K (2 ^ c) (hc.trans (Cardinal.cantor c).le) ?_ ?_
      · rw [Cardinal.mk_option]
        exact ((add_le_add_left hX 1).trans_eq (Cardinal.add_one_eq hc)).trans
          (Cardinal.cantor c).le
      · intro j
        cases j with
        | none => exact (hi i).trans (Cardinal.cantor c).le
        | some j =>
          exact (quotient_ker_le _).trans (spec_sections_le _ _ c hc (hi j))
    rw [← hK]
    exact hp.trans (stage_succ _ _)
  | limit a ha ih =>
    intro hab i
    let c := ℶ_ ((seed X).ord + ω * a)
    have hbase : seed X ≤ c := (le_beth_ord _).trans (beth_le_beth.mpr le_self_add)
    have hc : ℵ₀ ≤ c := (aleph0_lt_aleph_one.le.trans (seed_aleph1 X)).trans hbase
    let T := Shrink.{u} (Set.Iio a)
    let e : T ≃ Set.Iio a := (equivShrink _).symm
    have hT : #T = a.card := by
      apply Cardinal.lift_injective.{u + 1}
      rw [Cardinal.lift_mk_shrink', Cardinal.mk_Iio_ordinal, Cardinal.lift_lift]
    have hTc : #T ≤ c := hT.trans_le
      ((Ordinal.card_le_card hab).trans (by
        rw [Ordinal.card_omega]
        exact (seed_aleph1 X).trans hbase))
    have he : (⨅ b : T, stages U f (e b).1 i) = stages U f a i := by
      rw [stages, decrease_limit _ _ ha, iInf_apply]
      exact e.iInf_congr fun _ ↦ rfl
    rw [← he]
    refine (quotient_iInf_le _ c hc hTc fun b ↦ ?_).trans (stage_limit_room _ _)
    exact (ih (e b).1 (e b).2 ((e b).2.le.trans hab) i).trans (stages_before (e b).2)

end SchemeQuotientSize

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace SchemeQuotientDouble

private def affineProperty : MorphismProperty Scheme.{u} := @IsAffineHom

private instance : MorphismProperty.IsMultiplicative affineProperty.{u} :=
  inferInstanceAs (MorphismProperty.IsMultiplicative (@IsAffineHom : MorphismProperty Scheme.{u}))

private instance : MorphismProperty.IsStableUnderBaseChange affineProperty.{u} :=
  isAffineHom_isStableUnderBaseChange

private instance : IsZariskiLocalAtTarget affineProperty.{u} :=
  @HasAffineProperty.instIsZariskiLocalAtTarget affineProperty.{u}
    (fun X _ _ _ ↦ IsAffine X) instHasAffinePropertyIsAffineHomIsAffine

abbrev AffOver (S : Scheme.{u}) := MorphismProperty.Over affineProperty ⊤ S

instance (S : Scheme.{u}) : Category.{u} (AffOver S) := by
  exact MorphismProperty.Comma.instCategory (𝟭 Scheme.{u}) (Functor.fromPUnit.{0} S)
    affineProperty ⊤ ⊤

private theorem affine_source {S : Scheme.{u}} [IsAffine S] (A : AffOver S) :
    IsAffine A.left :=
  letI : IsAffineHom A.hom := A.prop
  isAffine_of_isAffineHom (show A.left ⟶ S from A.hom)

def affineOverEquiv (S : Scheme.{u}) [IsAffine S] :
    AffOver S ≌ Over (AffineScheme.of S) where
  functor.obj A := Over.mk (X := AffineScheme.of S) (Y := AffineScheme.mk A.left (affine_source A))
    (InducedCategory.homMk A.hom)
  functor.map f := Over.homMk (InducedCategory.homMk f.left) (by
    apply InducedCategory.hom_ext
    exact MorphismProperty.Over.w f)
  inverse.obj A := MorphismProperty.Over.mk ⊤ A.hom.hom (isAffineHom_of_isAffine A.hom.hom)
  inverse.map f := MorphismProperty.Over.homMk f.left.hom
    (congrArg InducedCategory.Hom.hom (Over.w f))
  unitIso := NatIso.ofComponents (fun A ↦ MorphismProperty.Over.isoMk (Iso.refl A.left)) (by
    intro A B f
    apply MorphismProperty.Over.Hom.ext
    change f.left ≫ 𝟙 B.left = 𝟙 A.left ≫ f.left
    simp)
  counitIso := NatIso.ofComponents (fun A ↦ Over.isoMk (Iso.refl A.left)) (by
    intro A B f
    apply Over.OverMorphism.ext
    change f.left ≫ 𝟙 B.left = 𝟙 A.left ≫ f.left
    simp)

def ringEquiv (S : Scheme.{u}) [IsAffine S] :=
  (affineOverEquiv S).trans
    ((Over.post (X := AffineScheme.of S) AffineScheme.equivCommRingCat.functor).asEquivalence.trans
      (Over.opEquivOpUnder Γ(S, ⊤)))

private instance {T S : Scheme.{u}} (t : T ⟶ S) :
    MorphismProperty.HasPullbacksAlong affineProperty t where
  hasPullback _ _ := inferInstance

private instance {T S : Scheme.{u}} (t : T ⟶ S) :
    MorphismProperty.IsStableUnderBaseChangeAlong affineProperty t where
  of_isPullback h hA := MorphismProperty.IsStableUnderBaseChange.of_isPullback h hA

private abbrev affPullback {T S : Scheme.{u}} (t : T ⟶ S) :
    AffOver S ⥤ AffOver T :=
  MorphismProperty.Over.pullback affineProperty ⊤ t

private theorem appTop_pushout {T S : Scheme.{u}} [IsAffine T] [IsAffine S]
    (t : T ⟶ S) (A : AffOver S) :
    IsPushout A.hom.appTop t.appTop (pullback.fst A.hom t).appTop
      (pullback.snd A.hom t).appTop := by
  let a : A.left ⟶ S := A.hom
  have : IsAffine A.left := affine_source A
  exact isPushout_appTop_of_isPullback (X := A.left) (Y := T) (Z := S)
    (IsPullback.of_hasPullback a t)

def pullRingIso {T S : Scheme.{u}} [IsAffine T] [IsAffine S] (t : T ⟶ S) (A : AffOver S) :
    ((ringEquiv T).functor.obj ((affPullback t).obj A)).unop ≅
      (Under.pushout t.appTop).obj (((ringEquiv S).functor.obj A).unop) :=
  Under.isoMk (appTop_pushout t A).isoPushout (appTop_pushout t A).inr_isoPushout_hom

def pullRingNatIso {T S : Scheme.{u}} [IsAffine T] [IsAffine S] (t : T ⟶ S) :
    affPullback t ⋙ (ringEquiv T).functor ≅ (ringEquiv S).functor ⋙ (Under.pushout t.appTop).op :=
  NatIso.ofComponents (fun A ↦ (pullRingIso t A).symm.op) (by
    intro A B f
    let g : pullback A.hom t ⟶ pullback B.hom t := ((affPullback t).map f).left
    have hf : g ≫ pullback.fst B.hom t = pullback.fst A.hom t ≫ f.left :=
      pullback.lift_fst _ _ _
    have hs : g ≫ pullback.snd B.hom t = pullback.snd A.hom t :=
      pullback.lift_snd _ _ _
    have hw : B.hom.appTop ≫ f.left.appTop ≫ pushout.inl A.hom.appTop t.appTop =
        t.appTop ≫ pushout.inr A.hom.appTop t.appTop := by
      rw [← Category.assoc, ← Scheme.Hom.comp_appTop, MorphismProperty.Over.w f,
        pushout.condition]
    apply Quiver.Hom.unop_inj
    apply Under.UnderMorphism.ext
    change (appTop_pushout t B).isoPushout.inv ≫ g.appTop =
      pushout.desc (f.left.appTop ≫ pushout.inl A.hom.appTop t.appTop)
        (pushout.inr A.hom.appTop t.appTop) hw ≫ (appTop_pushout t A).isoPushout.inv
    apply pushout.hom_ext
    · rw [IsPushout.inl_isoPushout_inv_assoc, pushout.inl_desc_assoc, Category.assoc,
        IsPushout.inl_isoPushout_inv]
      rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop]
      exact congrArg Scheme.Hom.appTop hf
    · rw [IsPushout.inr_isoPushout_inv_assoc, pushout.inr_desc_assoc,
        IsPushout.inr_isoPushout_inv]
      rw [← Scheme.Hom.comp_appTop]
      exact congrArg Scheme.Hom.appTop hs)

theorem affPullback_preserves {T S : Scheme.{u}} [IsAffine T] [IsAffine S]
    (t : T ⟶ S) [Flat t] : PreservesColimitsOfShape WalkingSpan (affPullback t) := by
  let := CommRingCat.Under.preservesFiniteLimits_of_flat t.appTop (Scheme.Hom.flat_appTop t)
  let : PreservesColimitsOfShape WalkingSpan ((Under.pushout t.appTop).op) :=
    preservesColimitsOfShape_op _ _
  let : PreservesColimitsOfShape WalkingSpan
      (affPullback t ⋙ (ringEquiv T).functor) :=
    preservesColimitsOfShape_of_natIso (pullRingNatIso t).symm
  exact preservesColimitsOfShape_of_reflects_of_preserves (affPullback t) (ringEquiv T).functor

end SchemeQuotientDouble

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace SchemeQuotientDouble

theorem affineClosedIso {S : Scheme.{u}} [IsAffine S] {A B : AffOver S}
    (g : A ⟶ B) [Epi g] [IsClosedImmersion g.left] : IsIso g.left := by
  have : IsAffine A.left := affine_source A
  have : IsAffine B.left := affine_source B
  have : Epi ((ringEquiv S).functor.map g) := inferInstance
  have : Mono ((ringEquiv S).functor.map g).unop := inferInstance
  have hmono : Mono g.left.appTop :=
    Under.mono_right_of_mono ((ringEquiv S).functor.map g).unop
  have hsurj := g.left.app_surjective ⊤ (isAffineOpen_top _)
  have hr : IsIso g.left.appTop := (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨ConcreteCategory.injective_of_mono_of_preservesPullback _, hsurj⟩
  let h := AffineScheme.ofHom g.left
  have : IsIso (AffineScheme.equivCommRingCat.functor.map h) :=
    inferInstanceAs (IsIso g.left.appTop.op)
  have : IsIso h := isIso_of_reflects_iso _ AffineScheme.equivCommRingCat.functor
  exact AffineScheme.forgetToScheme.map_isIso h

private theorem epi_map_of_identified {C D : Type*} [Category* C] [Category* D]
    {A B : C} (z : A ⟶ B) (G : C ⥤ D) (c : Cocone (span z z ⋙ G)) (hc : IsColimit c)
    (h : c.ι.app WalkingSpan.left = c.ι.app WalkingSpan.right) : Epi (G.map z) := by
  constructor
  intro W u v he
  let e := spanCompIso G z z
  let s := (Cocone.precompose e.hom).obj (PushoutCocone.mk u v he)
  have hl : s.ι.app WalkingSpan.left = u := Category.id_comp u
  have hr : s.ι.app WalkingSpan.right = v := Category.id_comp v
  exact hl.symm.trans ((hc.fac s WalkingSpan.left).symm.trans
    ((congrArg (fun k ↦ k ≫ hc.desc s) h).trans ((hc.fac s WalkingSpan.right).trans hr)))

/-- Glue the two copies of the target over the closed source on a directed affine cover. -/
theorem closed_immersion_epi_isIso {X Y : Scheme.{u}} (i : X ⟶ Y)
    [IsClosedImmersion i] [Epi i] : IsIso i := by
  let X' : AffOver Y := MorphismProperty.Over.mk ⊤ i (inferInstanceAs (IsAffineHom i))
  let Y' : AffOver Y :=
    MorphismProperty.Over.mk ⊤ (𝟙 Y) (inferInstanceAs (IsAffineHom (𝟙 Y)))
  let j : X' ⟶ Y' := MorphismProperty.Over.homMk i (Category.comp_id _)
  have hj : Epi j := ⟨fun g h he ↦ MorphismProperty.Over.Hom.ext <|
    (cancel_epi i).mp (congrArg (fun k ↦ k.left) he)⟩
  let cov := Y.directedAffineCover
  have ha (a : cov.I₀) : IsAffine (cov.X a) := a.2
  let D := span j j
  let hcol (a : cov.I₀) : HasColimit (D ⋙ affPullback (cov.f a)) := by
    have : IsAffine (cov.X a) := ha a
    exact Adjunction.hasColimit_of_comp_equivalence _ (ringEquiv (cov.X a)).functor
  let hpres {a b : cov.I₀} (h : a ⟶ b) :
      PreservesColimitsOfShape WalkingSpan (affPullback (cov.trans h)) := by
    have : IsAffine (cov.X a) := ha a
    have : IsAffine (cov.X b) := ha b
    exact affPullback_preserves (cov.trans h)
  let d : Scheme.Cover.ColimitGluingData D cov :=
    { cocone a := letI := hcol a; colimit.cocone _
      isColimit a := letI := hcol a; colimit.isColimit _
      prop_trans := fun {a b} h ↦ by
        have : IsAffine (cov.X a) := ha a
        have : IsAffine (cov.X b) := ha b
        exact isAffineHom_of_isAffine (cov.trans h) }
  let c := d.gluedCocone
  have ce : (c.ι.app WalkingSpan.left).left = (c.ι.app WalkingSpan.right).left := by
    apply (cancel_epi i).mp
    have h₁ := congrArg (fun k ↦ k.left) (c.w WalkingSpan.Hom.fst)
    have h₂ := congrArg (fun k ↦ k.left) (c.w WalkingSpan.Hom.snd)
    exact h₁.trans h₂.symm
  have hl (a : cov.I₀) : (d.cocone a).ι.app WalkingSpan.left =
      (d.cocone a).ι.app WalkingSpan.right := by
    apply MorphismProperty.Over.Hom.ext
    apply (cancel_mono (colimit.ι d.relativeGluingData.functor a)).mp
    exact (d.fst_gluedCocone_ι WalkingSpan.left a).symm.trans
      ((congrArg (fun z ↦ pullback.fst (𝟙 Y) (cov.f a) ≫ z) ce).trans
        (d.fst_gluedCocone_ι WalkingSpan.right a))
  apply (IsZariskiLocalAtTarget.iff_of_openCover
    (P := MorphismProperty.isomorphisms Scheme) cov).mpr
  intro a
  have : IsAffine (cov.X a) := ha a
  let G := affPullback (cov.f a)
  let g := G.map j
  have : Epi g := epi_map_of_identified j G _ (d.isColimit a) (hl a)
  have hbase : IsClosedImmersion (pullback.snd i (cov.f a)) :=
    instIsClosedImmersionSndScheme i (cov.f a)
  have hiso : IsIso (pullback.snd (𝟙 Y) (cov.f a)) :=
    pullback_snd_iso_of_left_iso (𝟙 Y) (cov.f a)
  have he : g.left ≫ pullback.snd (𝟙 Y) (cov.f a) = pullback.snd i (cov.f a) := by
    change pullback.lift _ (pullback.snd i (cov.f a)) _ ≫ _ = _
    apply pullback.lift_snd
  have hc : IsClosedImmersion (g.left ≫ pullback.snd (𝟙 Y) (cov.f a)) := by
    rw [he]
    exact hbase
  have hm := @IsIso.mono_of_iso _ _ _ _ (pullback.snd (𝟙 Y) (cov.f a)) hiso
  have hsep := @IsSeparated.isSeparated_of_mono _ _ (pullback.snd (𝟙 Y) (cov.f a)) hm
  have hclosed : IsClosedImmersion g.left :=
    @IsClosedImmersion.of_comp _ _ _ g.left (pullback.snd (𝟙 Y) (cov.f a)) hc hsep
  have hg : IsIso g.left := affineClosedIso g
  change IsIso (pullback.snd i (cov.f a))
  rw [← he]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ hg hiso

theorem ker_eq_bot_of_epi {X Y : Scheme.{u}} (f : X ⟶ Y) [Epi f] : f.ker = ⊥ := by
  have : Epi (f.toImage ≫ f.imageι) := by
    rw [f.toImage_imageι]
    infer_instance
  have : Epi f.imageι := epi_of_epi f.toImage f.imageι
  exact (Scheme.isIso_subschemeι_iff_eq_bot _).mp (closed_immersion_epi_isIso f.imageι)

end SchemeQuotientDouble

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Cardinal
open SchemeQuotientKernel SchemeQuotientSize

namespace SchemeQuotientPresentation

structure RingOn (B : Type u) where
  carrier : Set B
  ring : CommRing carrier

def RingOn.obj {B : Type u} (A : RingOn B) : CommRingCat.{u} :=
  @CommRingCat.of A.carrier A.ring

theorem ringOn_of_le (A : CommRingCat.{u}) (c : Cardinal.{u}) (h : #A ≤ c) :
    ∃ B : RingOn c.out, Nonempty (A ≅ B.obj) := by
  obtain ⟨f⟩ := (Cardinal.le_def A c.out).mp (by simpa using h)
  let e := Equiv.ofInjective f f.injective
  let := e.symm.commRing
  exact ⟨⟨Set.range f, inferInstance⟩, ⟨e.symm.ringEquiv.symm.toCommRingCatIso⟩⟩

structure Code (A B : Type u) : Type u where
  index : Set A
  order : Preorder index
  ring : index → RingOn B
  arrow : ∀ {i j : index}, order.le i j → (Spec (ring i).obj ⟶ Spec (ring j).obj)
  arrow_id : ∀ i, @arrow i i (order.le_refl i) = 𝟙 (Spec (ring i).obj)
  arrow_comp : ∀ (i j k : index) (hij : order.le i j) (hjk : order.le j k),
    arrow (order.le_trans _ _ _ hij hjk) = arrow hij ≫ arrow hjk

def Code.diagram {A B : Type u} (d : Code A B) :
    letI : Preorder d.index := d.order
    d.index ⥤ Scheme.{u} := by
  letI : Preorder d.index := d.order
  exact
    { obj := fun i ↦ Spec (d.ring i).obj
      map := fun f ↦ d.arrow (leOfHom f)
      map_id := d.arrow_id
      map_comp := fun f g ↦ d.arrow_comp _ _ _ (leOfHom f) (leOfHom g) }

def Witness (A B : Type u) : Type u :=
  {d : Code A B // letI : Preorder d.index := d.order; HasColimit d.diagram}

def representative {A B : Type u} (d : Witness A B) : Scheme.{u} := by
  letI : Preorder d.1.index := d.1.order
  letI : HasColimit d.1.diagram := d.2
  exact colimit d.1.diagram

/-- All bounded affine covers give diagrams drawn from one small type. -/
theorem represented_by_bounded_cover {Y : Scheme.{u}} {J : Type u}
    (U : J → Y.affineOpens) (hU : (⨆ j, (U j).1) = ⊤) (c : Cardinal.{u})
    (hc : ℵ₀ ≤ c) (hcr : ∀ j, #(chartRing (U j)) ≤ c) :
    ∃ d : Witness (J × c.out) c.out, Nonempty (representative d ≅ Y) := by
  classical
  let embed (j : J) : chartRing (U j) ↪ c.out :=
    Classical.choice ((Cardinal.le_def (chartRing (U j)) c.out).mp (by simpa using hcr j))
  let enc (a : Σ j : J, chartRing (U j)) : J × c.out := (a.1, embed a.1 a.2)
  have henc : Function.Injective enc := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    have hij : i = j := congrArg Prod.fst h
    subst j
    have eq : x = y := (embed i).injective (congrArg Prod.snd h)
    subst y
    rfl
  let T := Set.range enc
  let e : (Σ j : J, chartRing (U j)) ≃ T := Equiv.ofInjective enc henc
  let V (t : T) : Y.Opens := Y.basicOpen (e.symm t).2
  have hVa (t : T) : IsAffineOpen (V t) := (U (e.symm t).1).2.basicOpen (e.symm t).2
  have hVcover : (⨆ t, V t) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hU.ge (Set.mem_univ x))
    refine Opens.mem_iSup.mpr ⟨e ⟨j, 1⟩, ?_⟩
    change x ∈ Y.basicOpen (e.symm (e ⟨j, 1⟩)).2
    rw [e.symm_apply_apply, Scheme.basicOpen_one]
    exact hj
  have hVB : Opens.IsBasis (Set.range V) := by
    apply Opens.isBasis_iff_nbhd.mpr
    intro W x hx
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hU.ge (Set.mem_univ x))
    obtain ⟨s, hs, hxs⟩ := (U j).2.exists_basicOpen_le ⟨x, hx⟩ hj
    refine ⟨V (e ⟨j, s⟩), ⟨_, rfl⟩, ?_⟩
    change x ∈ Y.basicOpen (e.symm (e ⟨j, s⟩)).2 ∧
      Y.basicOpen (e.symm (e ⟨j, s⟩)).2 ≤ W
    rw [e.symm_apply_apply]
    exact ⟨hxs, hs⟩
  have hVr (t : T) : #Γ(Y, V t) ≤ c := by
    have := (U (e.symm t).1).2.isLocalization_basicOpen (e.symm t).2
    exact mk_away_le (e.symm t).2 c hc (hcr (e.symm t).1)
  have hR (t : T) := ringOn_of_le Γ(Y, V t) c (hVr t)
  choose R hR using hR
  let Riso (t : T) : Γ(Y, V t) ≅ (R t).obj := Classical.choice (hR t)
  let iso (t : T) : (V t).toScheme ≅ Spec (R t).obj :=
    (hVa t).isoSpec ≪≫ (Scheme.Spec.mapIso (Riso t).op).symm
  let order : Preorder T := Preorder.lift V
  let d : Code (J × c.out) c.out :=
    { index := Set.range enc
      order := order
      ring := R
      arrow := fun {i j} h ↦ (iso i).inv ≫ Y.homOfLE h ≫ (iso j).hom
      arrow_id := by intro i; simp
      arrow_comp := by
        intro i j k hij hjk
        have hcomp : Y.homOfLE (order.le_trans _ _ _ hij hjk) =
            Y.homOfLE hij ≫ Y.homOfLE hjk := by
          apply (cancel_mono (V k).ι).mp
          simp
        rw [hcomp]
        simp [Category.assoc] }
  let cov := Y.openCoverOfIsOpenCover V hVcover
  have hrange (i : cov.I₀) : (cov.f i).opensRange = V i := (V i).opensRange_ι
  have hranges : (fun i : cov.I₀ ↦ (cov.f i).opensRange) = V := funext hrange
  letI : Preorder cov.I₀ := order
  letI : cov.LocallyDirected :=
    Scheme.Cover.LocallyDirected.ofIsBasisOpensRange
      (fun {i j} ↦ by change V i ≤ V j ↔ _; rw [hrange, hrange])
      (by rw [hranges]; exact hVB)
  letI : Preorder d.index := d.order
  have hi : cov.functorOfLocallyDirected ≅ d.diagram :=
    NatIso.ofComponents iso (by
      intro i j h
      change cov.trans h ≫ (iso j).hom =
        (iso i).hom ≫ ((iso i).inv ≫ Y.homOfLE (leOfHom h) ≫ (iso j).hom)
      rw [Iso.hom_inv_id_assoc]
      rfl)
  let hcol := (IsColimit.precomposeHomEquiv hi.symm cov.coconeOfLocallyDirected).symm
    cov.isColimitCoconeOfLocallyDirected
  let hd : HasColimit d.diagram := HasColimit.mk ⟨_, hcol⟩
  refine ⟨⟨d, hd⟩, ⟨?_⟩⟩
  change colimit d.diagram ≅ Y
  exact colimit.isoColimitCocone ⟨_, hcol⟩

end SchemeQuotientPresentation

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Cardinal Ordinal
open SchemeQuotientBounds SchemeQuotientGeometry SchemeQuotientKernel SchemeQuotientStable
open SchemeQuotientSize SchemeQuotientDouble SchemeQuotientPresentation

namespace SchemeQuotientConclusion

def bound (X : Scheme.{u}) : Cardinal.{u} := stageBound (seed X) ω₁

abbrev TargetCode (X : Scheme.{u}) := Witness (X × (bound X).out) (bound X).out

theorem represented_epic_target {X Y : Scheme.{u}} (f : X ⟶ Y) [Epi f] :
    ∃ d : TargetCode X, Nonempty (representative d ≅ Y) := by
  obtain ⟨U, hU⟩ := bounded_affine_cover f
  let I := stages U f ω₁
  have h0 : I ≤ start U f :=
    (stages_antitone U f zero_le).trans_eq (decrease_zero _ _)
  have hI : I = step U I := stages_fixed U f
  let S := sheafOfFixed U f I hU h0 hI
  have hS : S = ⊥ := by
    apply le_bot_iff.mp
    rw [← ker_eq_bot_of_epi f]
    exact sheafOfFixed_le_ker U f I hU h0 hI
  have hi (i : X) : I i = ⊥ := by
    calc
      I i = S.ideal (U i) := (tested_eq_own U f I h0 hI i).symm
      _ = ⊥ := by rw [hS]; rfl
  apply represented_by_bounded_cover U hU (bound X)
  · exact (aleph0_lt_aleph_one.le.trans (seed_aleph1 X)).trans (base_le_stage _ _)
  · intro i
    have hc := stage_card f U ω₁ le_rfl i
    rw [show stages U f ω₁ i = ⊥ from hi i] at hc
    exact (Cardinal.mk_congr (RingEquiv.quotientBot (chartRing (U i))).toEquiv).ge.trans hc

structure OverCode {S : Scheme.{u}} (X : Over S) : Type u where
  target : TargetCode X.left
  hom : representative target ⟶ S
  arrow : X.left ⟶ representative target
  comm : arrow ≫ hom = X.hom
  epic : Epi arrow

def OverCode.subobject {S : Scheme.{u}} {X : Over S} (d : OverCode X) : Subobject (op X) := by
  letI : Epi d.arrow := d.epic
  let h : X ⟶ Over.mk d.hom := Over.homMk d.arrow d.comm
  letI : Epi h.left := inferInstanceAs (Epi d.arrow)
  letI : Epi h := Over.epi_of_epi_left h
  exact Subobject.mk h.op

theorem every_epic_quotient_is_coded {S : Scheme.{u}} (X : Over S) :
    Function.Surjective (OverCode.subobject (X := X)) := by
  apply Subobject.ind
  intro Y g hg
  let f : X ⟶ Y.unop := g.unop
  have : Epi f := inferInstanceAs (Epi g.unop)
  have : Epi f.left := epi_left f
  obtain ⟨d, ⟨e⟩⟩ := represented_epic_target f.left
  let p := e.hom ≫ Y.unop.hom
  let a := f.left ≫ e.inv
  have ea : a ≫ p = X.hom := by simp [p, a, Over.w]
  let q : OverCode X := ⟨d, p, a, ea, inferInstance⟩
  refine ⟨q, ?_⟩
  let i : Over.mk p ≅ Y.unop := Over.isoMk e rfl
  apply Subobject.mk_eq_mk_of_comm _ g i.symm.op
  apply Quiver.Hom.unop_inj
  apply Over.OverMorphism.ext
  rfl

theorem wellCopowered_over (S : Scheme.{u}) : WellPowered.{u} (Over S)ᵒᵖ where
  subobject_small X := small_of_surjective (every_epic_quotient_is_coded X.unop)

end SchemeQuotientConclusion

theorem OMA.solution : type_of% @OMA.S_mo_510143.main := by
  intro k _
  letI : WellPowered.{0} (Over (Spec (CommRingCat.of k)))ᵒᵖ :=
    SchemeQuotientConclusion.wellCopowered_over _
  refine ⟨fun X ↦ ?_⟩
  have : Small.{0} (Subobject X) := inferInstance
  exact small_lift (Subobject X)
