import OMAStatements.S_mo_316499
import Mathlib

/-!
# Twisted Universal Coefficient Theorem for `ℤ/2ℤ` group cohomology

Proof of `OMA.S_mo_316499.main`.

For any group `G` and sign character `χ : G →* ℤˣ`, the short exact sequence of
`G`-representations `0 → signRep χ --(×2)--> signRep χ --(mod 2)--> Rep.trivial ℤ G (ZMod 2) → 0`
induces a long exact sequence in group cohomology:
`Hⁿ(G, ℤ^χ) --(×2)--> Hⁿ(G, ℤ^χ) --> Hⁿ(G, ℤ/2ℤ) --δ--> Hⁿ⁺¹(G, ℤ^χ) --(×2)--> Hⁿ⁺¹(G, ℤ^χ)`.
Thus `Hⁿ(G, ℤ/2ℤ)` sits in a short exact sequence of elementary abelian `2`-groups
between `Hⁿ(G, ℤ^χ) / 2 Hⁿ(G, ℤ^χ)` and `Hⁿ⁺¹(G, ℤ^χ)[2]`. Viewing the middle and quotient
terms as `ZMod 2`-vector spaces, the surjective quotient map admits a linear section, yielding
the desired additive equivalence.
-/

namespace OMA.P_mo_316499

open CategoryTheory

private lemma zmod2_cases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide

private noncomputable def zmod2Smul (M : Type*) [Zero M] (c : ZMod 2) (x : M) : M :=
  if c = 0 then 0 else x

private lemma exists_section_of_two_torsion {U W' : Type*} [AddCommGroup U] [AddCommGroup W']
    (h2U : ∀ u : U, u + u = 0) (h2W' : ∀ w : W', w + w = 0)
    (π : U →+ W') (hπ : Function.Surjective π) :
    ∃ s : W' →+ U, ∀ w : W', π (s w) = w := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  let _ : Module (ZMod 2) U := {
    smul := zmod2Smul U
    one_smul := fun x => by change zmod2Smul U 1 x = x; simp [zmod2Smul]
    mul_smul := fun a b x => by
      change zmod2Smul U (a * b) x = zmod2Smul U a (zmod2Smul U b x)
      rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
        simp [zmod2Smul]
    smul_zero := fun a => by change zmod2Smul U a 0 = 0; simp [zmod2Smul]
    smul_add := fun a x y => by
      change zmod2Smul U a (x + y) = zmod2Smul U a x + zmod2Smul U a y
      rcases zmod2_cases a with rfl | rfl <;> simp [zmod2Smul]
    add_smul := fun a b x => by
      change zmod2Smul U (a + b) x = zmod2Smul U a x + zmod2Smul U b x
      rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
        simp [zmod2Smul, h11, h2U x]
    zero_smul := fun x => by change zmod2Smul U 0 x = 0; simp [zmod2Smul] }
  let _ : Module (ZMod 2) W' := {
    smul := zmod2Smul W'
    one_smul := fun x => by change zmod2Smul W' 1 x = x; simp [zmod2Smul]
    mul_smul := fun a b x => by
      change zmod2Smul W' (a * b) x = zmod2Smul W' a (zmod2Smul W' b x)
      rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
        simp [zmod2Smul]
    smul_zero := fun a => by change zmod2Smul W' a 0 = 0; simp [zmod2Smul]
    smul_add := fun a x y => by
      change zmod2Smul W' a (x + y) = zmod2Smul W' a x + zmod2Smul W' a y
      rcases zmod2_cases a with rfl | rfl <;> simp [zmod2Smul]
    add_smul := fun a b x => by
      change zmod2Smul W' (a + b) x = zmod2Smul W' a x + zmod2Smul W' b x
      rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
        simp [zmod2Smul, h11, h2W' x]
    zero_smul := fun x => by change zmod2Smul W' 0 x = 0; simp [zmod2Smul] }
  let π₂ : U →ₗ[ZMod 2] W' := {
    toFun := π
    map_add' := π.map_add
    map_smul' := fun c u => by
      change π (zmod2Smul U c u) = zmod2Smul W' c (π u)
      rcases zmod2_cases c with rfl | rfl <;> simp [zmod2Smul] }
  obtain ⟨s, hs⟩ := π₂.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  exact ⟨s.toAddMonoidHom, fun w => LinearMap.congr_fun hs w⟩

private lemma map_add_id {G : Type} [Group G] (A : Rep ℤ G) (k : ℕ) :
    (groupCohomology.functor ℤ G k).map (𝟙 A + 𝟙 A) =
      𝟙 (groupCohomology A k) + 𝟙 (groupCohomology A k) := by
  dsimp [groupCohomology.functor, groupCohomology.map]
  have hadd : groupCohomology.cochainsMap (MonoidHom.id G) (𝟙 A + 𝟙 A) =
      groupCohomology.cochainsMap (MonoidHom.id G) (𝟙 A) +
        groupCohomology.cochainsMap (MonoidHom.id G) (𝟙 A) :=
    Functor.map_add (groupCohomology.cochainsFunctor ℤ G)
  rw [hadd, HomologicalComplex.homologyMap_add]
  simp only [groupCohomology.cochainsMap_id, HomologicalComplex.homologyMap_id]
  rfl

private def toRepLinearMap {V : Type} [AddCommGroup V] (m₁ : Module ℤ V) (m₂ : Module ℤ ℤ)
    (f : V →+ ℤ) :
    @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) V ℤ _ _ m₁ m₂ :=
  (Subsingleton.elim (AddCommGroup.toIntModule V) m₁) ▸
    (Subsingleton.elim (AddCommGroup.toIntModule ℤ) m₂) ▸ f.toIntLinearMap

private lemma toRepLinearMap_apply {V : Type} [AddCommGroup V] (m₁ : Module ℤ V) (m₂ : Module ℤ ℤ)
    (f : V →+ ℤ) (x : V) : (toRepLinearMap m₁ m₂ f) x = f x := by
  have h₁ : AddCommGroup.toIntModule V = m₁ := Subsingleton.elim _ _
  have h₂ : AddCommGroup.toIntModule ℤ = m₂ := Subsingleton.elim _ _
  cases h₁
  cases h₂
  rfl

private lemma rep_lin_ext {R G : Type} [CommRing R] [Monoid G] {T A : Rep R G}
    {f g : @LinearMap R R _ _ (RingHom.id R) T.V A.V _ _ T.hV2 A.hV2}
    (h : ∀ t : T.V, f t = g t) : f = g := by
  cases f with
  | mk a₁ _ =>
    cases g with
    | mk a₂ _ =>
      cases a₁
      cases a₂
      congr
      exact funext h

private def repHomOfLinear {R G : Type} [CommRing R] [Monoid G] {T A : Rep R G}
    (f : @LinearMap R R _ _ (RingHom.id R) T.V A.V _ _ T.hV2 A.hV2)
    (hf : ∀ g : G, f ∘ₗ T.ρ g = A.ρ g ∘ₗ f) : T ⟶ A :=
  Rep.ofHom ⟨f, hf⟩

private lemma repHomOfLinear_apply {R G : Type} [CommRing R] [Monoid G] {T A : Rep R G}
    (f : @LinearMap R R _ _ (RingHom.id R) T.V A.V _ _ T.hV2 A.hV2)
    (hf : ∀ g : G, f ∘ₗ T.ρ g = A.ρ g ∘ₗ f) (t : T.V) :
    (repHomOfLinear f hf).hom t = f t := by
  unfold repHomOfLinear
  rw [Rep.hom_ofHom]
  rfl

private lemma repHom_intertwine_apply {R G : Type} [CommRing R] [Monoid G] {T A : Rep R G}
    (k : T ⟶ A) (g : G) (t : T.V) : k.hom (T.ρ g t) = A.ρ g (k.hom t) :=
  congrArg (fun l => l t) (k.hom.2 g)

private noncomputable def halfRepHom {G : Type} [Group G] (χ : G →* ℤˣ)
    {T : Rep ℤ G} (k : T ⟶ OMA.S_mo_316499.signRep χ)
    (hk : ∀ t : T.V, ((k.hom t : ℤ) : ZMod 2) = 0) :
    T ⟶ OMA.S_mo_316499.signRep χ :=
  let fAdd : T.V →+ ℤ := {
    toFun := fun t => k.hom t / 2
    map_zero' := by simp
    map_add' := fun t₁ t₂ => by
      obtain ⟨m₁, hm₁⟩ := ZMod.intCast_eq_zero_iff_even.mp (hk t₁)
      obtain ⟨m₂, hm₂⟩ := ZMod.intCast_eq_zero_iff_even.mp (hk t₂)
      rw [map_add, hm₁, hm₂]
      omega }
  let fLin := toRepLinearMap T.hV2 (OMA.S_mo_316499.signRep χ).hV2 fAdd
  repHomOfLinear fLin fun g => by
    refine rep_lin_ext fun t => ?_
    have hgt := repHom_intertwine_apply k g t
    obtain ⟨m, hm⟩ := ZMod.intCast_eq_zero_iff_even.mp (hk t)
    change fLin (T.ρ g t) = (χ g : ℤ) * fLin t
    rw [toRepLinearMap_apply, toRepLinearMap_apply]
    change k.hom (T.ρ g t) / 2 = (χ g : ℤ) * (k.hom t / 2)
    rw [hgt]
    change ((χ g : ℤ) * k.hom t) / 2 = (χ g : ℤ) * (k.hom t / 2)
    rw [hm, show (χ g : ℤ) * (m + m) = 2 * ((χ g : ℤ) * m) by ring,
      show m + m = 2 * m by ring,
      Int.mul_ediv_cancel_left _ (by decide),
      Int.mul_ediv_cancel_left _ (by decide)]

private lemma halfRepHom_apply {G : Type} [Group G] (χ : G →* ℤˣ)
    {T : Rep ℤ G} (k : T ⟶ OMA.S_mo_316499.signRep χ)
    (hk : ∀ t : T.V, ((k.hom t : ℤ) : ZMod 2) = 0) (t : T.V) :
    (halfRepHom χ k hk).hom t = k.hom t / 2 := by
  unfold halfRepHom
  rw [repHomOfLinear_apply]
  exact toRepLinearMap_apply T.hV2 (OMA.S_mo_316499.signRep χ).hV2 _ t

end OMA.P_mo_316499

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_316499.main := by
  intro G _ χ n V W U
  let A : Rep ℤ G := OMA.S_mo_316499.signRep χ
  let B : Rep ℤ G := Rep.trivial ℤ G (ZMod 2)
  let twoA : A ⟶ A := 𝟙 A + 𝟙 A
  let modTwo : A ⟶ B := Rep.ofHom
    ⟨(Int.castAddHom (ZMod 2)).toIntLinearMap, fun g => by
      apply LinearMap.ext
      intro x
      change (((χ g : ℤ) * x : ℤ) : ZMod 2) = (x : ZMod 2)
      rcases Int.units_eq_one_or (χ g) with h | h <;> simp [h, CharTwo.neg_eq]⟩
  have hcomp : twoA ≫ modTwo = 0 := by
    apply Rep.hom_ext
    refine DFunLike.ext _ _ fun x => ?_
    change ((x + x : ℤ) : ZMod 2) = 0
    rw [Int.cast_add]
    exact CharTwo.add_self_eq_zero _
  have htwoA_apply : ∀ x : ℤ, twoA.hom x = x + x := fun _ => rfl
  have hmodTwo_apply : ∀ x : ℤ, modTwo.hom x = (x : ZMod 2) := fun _ => rfl
  have hmono : Mono twoA := ⟨fun {Z} p q hpq => by
    apply Rep.hom_ext
    refine DFunLike.ext _ _ fun z => ?_
    have hz := congrArg (fun φ : Z ⟶ A => φ.hom z) hpq
    change twoA.hom (p.hom z) = twoA.hom (q.hom z) at hz
    rw [htwoA_apply, htwoA_apply] at hz
    have hz' : (p.hom z : ℤ) + (p.hom z : ℤ) = (q.hom z : ℤ) + (q.hom z : ℤ) := hz
    have hadd_inj : ∀ a b : ℤ, a + a = b + b → a = b := fun a b h => by omega
    exact hadd_inj _ _ hz'⟩
  have hepi : Epi modTwo := ⟨fun {Z} p q hpq => by
    apply Rep.hom_ext
    refine DFunLike.ext _ _ fun (y : ZMod 2) => ?_
    have hy : modTwo.hom (y.val : ℤ) = y := by
      rw [hmodTwo_apply]
      simp
    have hz := congrArg (fun φ : A ⟶ Z => φ.hom (y.val : ℤ)) hpq
    change p.hom (modTwo.hom (y.val : ℤ)) = q.hom (modTwo.hom (y.val : ℤ)) at hz
    rw [hy] at hz
    exact hz⟩
  have hk_even : ∀ {T : Rep ℤ G} (k : T ⟶ A), k ≫ modTwo = 0 →
      ∀ t : T.V, ((k.hom t : ℤ) : ZMod 2) = 0 := by
    intro T k hk t
    have h := congrArg (fun φ : T ⟶ B => φ.hom t) hk
    exact h
  have hlim : Limits.IsLimit (Limits.KernelFork.ofι twoA hcomp) := by
    refine Limits.KernelFork.IsLimit.ofι twoA hcomp
      (fun {T} k hk => OMA.P_mo_316499.halfRepHom χ k (hk_even k hk))
      (fun {T} k hk => by
        apply Rep.hom_ext
        refine DFunLike.ext _ _ fun t => ?_
        obtain ⟨m, hm⟩ := ZMod.intCast_eq_zero_iff_even.mp (hk_even k hk t)
        change twoA.hom ((OMA.P_mo_316499.halfRepHom χ k (hk_even k hk)).hom t) = k.hom t
        rw [OMA.P_mo_316499.halfRepHom_apply, htwoA_apply, hm]
        have hadd : (m + m) / 2 + (m + m) / 2 = m + m := by omega
        exact hadd)
      (fun {T} k hk m hm => by
        rw [← cancel_mono twoA, hm]
        apply Rep.hom_ext
        refine DFunLike.ext _ _ fun t => ?_
        obtain ⟨r, hr⟩ := ZMod.intCast_eq_zero_iff_even.mp (hk_even k hk t)
        change k.hom t = twoA.hom ((OMA.P_mo_316499.halfRepHom χ k (hk_even k hk)).hom t)
        rw [OMA.P_mo_316499.halfRepHom_apply, htwoA_apply, hr]
        have hadd : r + r = (r + r) / 2 + (r + r) / 2 := by omega
        exact hadd)
  let sc : ShortComplex (Rep ℤ G) := ShortComplex.mk twoA modTwo hcomp
  have hsc : sc.ShortExact := {
    mono_f := hmono
    epi_g := hepi
    exact := ShortComplex.exact_of_f_is_kernel sc hlim }
  have hmap2V : ((groupCohomology.functor ℤ G n).map twoA).hom =
      LinearMap.id + (LinearMap.id : V →ₗ[ℤ] V) := by
    dsimp [twoA]
    rw [OMA.P_mo_316499.map_add_id A n]
    rfl
  have hmap2W : ((groupCohomology.functor ℤ G (n + 1)).map twoA).hom =
      LinearMap.id + (LinearMap.id : W →ₗ[ℤ] W) := by
    dsimp [twoA]
    rw [OMA.P_mo_316499.map_add_id A (n + 1)]
    rfl
  have hB2 : (𝟙 B + 𝟙 B : B ⟶ B) = 0 := by
    apply Rep.hom_ext
    refine DFunLike.ext _ _ fun (x : ZMod 2) => ?_
    change x + x = 0
    exact CharTwo.add_self_eq_zero _
  have h2U : ∀ u : U, u + u = 0 := by
    have hU2 : (𝟙 U + 𝟙 U : U ⟶ U) = 0 := by
      rw [← OMA.P_mo_316499.map_add_id B n, hB2, Functor.map_zero]
      rfl
    intro u
    have hu := congrArg (fun f : U ⟶ U => f u) hU2
    simpa using hu
  let gMap : V →ₗ[ℤ] U := ((groupCohomology.functor ℤ G n).map modTwo).hom
  let δMap : U →ₗ[ℤ] W := (groupCohomology.δ hsc n (n + 1) rfl).hom
  have hker_g : LinearMap.range (LinearMap.id + (LinearMap.id : V →ₗ[ℤ] V)) = LinearMap.ker gMap := by
    have hex := (groupCohomology.mapShortComplex₂_exact hsc n).moduleCat_range_eq_ker
    dsimp only [groupCohomology.mapShortComplex₂, ShortComplex.map, sc] at hex
    let fV : V ⟶ V := (groupCohomology.functor ℤ G n).map twoA
    let gV : V ⟶ U := (groupCohomology.functor ℤ G n).map modTwo
    have hexV : fV.hom.range = gV.hom.ker := hex
    have hfV : fV.hom = LinearMap.id + (LinearMap.id : V →ₗ[ℤ] V) := hmap2V
    rw [hfV] at hexV
    exact hexV
  have hker_δ : LinearMap.range gMap = LinearMap.ker δMap :=
    (groupCohomology.mapShortComplex₃_exact hsc rfl).moduleCat_range_eq_ker
  have hrange_δ : LinearMap.range δMap = LinearMap.ker (LinearMap.id + (LinearMap.id : W →ₗ[ℤ] W)) := by
    have hex :=
      (groupCohomology.mapShortComplex₁_exact hsc (i := n) (j := n + 1) rfl).moduleCat_range_eq_ker
    dsimp only [groupCohomology.mapShortComplex₁, ShortComplex.SnakeInput.L₂',
      ShortComplex.map, sc] at hex
    let fW : W ⟶ W := (groupCohomology.functor ℤ G (n + 1)).map twoA
    have hexW : δMap.range = fW.hom.ker := hex
    have hfW : fW.hom = LinearMap.id + (LinearMap.id : W →ₗ[ℤ] W) := hmap2W
    rw [hfW] at hexW
    exact hexW
  let Q := LinearMap.range (LinearMap.id + (LinearMap.id : V →ₗ[ℤ] V))
  let W' : Submodule ℤ W := LinearMap.ker (LinearMap.id + (LinearMap.id : W →ₗ[ℤ] W))
  let ι : (V ⧸ Q) →+ U :=
    QuotientAddGroup.lift Q.toAddSubgroup gMap.toAddMonoidHom (fun v hv => by
      change v ∈ Q at hv
      dsimp [Q] at hv
      rw [hker_g, LinearMap.mem_ker] at hv
      exact hv)
  have hι_apply : ∀ v : V, ι (Submodule.Quotient.mk v) = gMap v := fun _ => rfl
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective Q q
    rw [hι_apply] at hq
    have hv : v ∈ Q := by
      dsimp [Q]
      rw [hker_g]
      exact LinearMap.mem_ker.mpr hq
    exact (Submodule.Quotient.mk_eq_zero Q).mpr hv
  have hι_range : Set.range ι = (LinearMap.ker δMap : Set U) := by
    ext u
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective Q q
      rw [hι_apply]
      change δMap (gMap v) = 0
      rw [← LinearMap.mem_ker, ← hker_δ]
      exact LinearMap.mem_range_self gMap v
    · intro hu
      change u ∈ LinearMap.ker δMap at hu
      rw [← hker_δ] at hu
      obtain ⟨v, hv⟩ := hu
      exact ⟨Submodule.Quotient.mk v, by rw [hι_apply, hv]⟩
  let πLin := δMap.codRestrict W' (fun u => by
    change δMap u ∈ LinearMap.ker (LinearMap.id + (LinearMap.id : W →ₗ[ℤ] W))
    rw [← hrange_δ]
    exact LinearMap.mem_range_self δMap u)
  let π : U →+ W' := πLin.toAddMonoidHom
  have hπ_surj : Function.Surjective π := by
    rintro ⟨w, hw⟩
    have hw' : w ∈ LinearMap.range δMap := hrange_δ.symm ▸ hw
    obtain ⟨u, hu⟩ := hw'
    exact ⟨u, Subtype.ext hu⟩
  have hπ_ker : ∀ u : U, π u = 0 ↔ u ∈ Set.range ι := by
    intro u
    rw [hι_range]
    change πLin u = 0 ↔ δMap u = 0
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have h2W' : ∀ w : W', w + w = 0 := by
    rintro ⟨w, hw⟩
    apply Subtype.ext
    change w + w = 0
    exact LinearMap.mem_ker.mp hw
  obtain ⟨s, hπs⟩ := OMA.P_mo_316499.exists_section_of_two_torsion h2U h2W' π hπ_surj
  let e : (V ⧸ Q) × W' ≃+ U := {
    toFun := fun p => ι p.1 + s p.2
    invFun := fun u =>
      (Classical.choose (show u - s (π u) ∈ Set.range ι from
        (hπ_ker (u - s (π u))).mp (by simp [hπs])), π u)
    left_inv := fun p => by
      rcases p with ⟨v', w'⟩
      have hπval : π (ι v' + s w') = w' := by
        rw [map_add, (hπ_ker (ι v')).mpr ⟨v', rfl⟩, zero_add, hπs]
      refine Prod.ext ?_ hπval
      dsimp
      have hspec := Classical.choose_spec (show (ι v' + s w') - s (π (ι v' + s w')) ∈ Set.range ι from
        (hπ_ker _).mp (by simp [hπs]))
      conv_rhs at hspec => rw [hπval, add_sub_cancel_right]
      exact hι_inj hspec
    right_inv := fun u => by
      dsimp
      have hspec := Classical.choose_spec (show u - s (π u) ∈ Set.range ι from
        (hπ_ker _).mp (by simp [hπs]))
      rw [hspec, sub_add_cancel]
    map_add' := fun a b => by
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      abel }
  exact ⟨e.symm⟩
