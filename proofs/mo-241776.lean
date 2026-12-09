import OMAStatements.S_mo_241776
import Mathlib

/-!
# Proof for MathOverflow 241776: Enumerating constrained group actions up to block symmetries

We prove `OMA.S_mo_241776.main`: for any finite group `G`, finite set `X`, block labeling
`color : X → I`, constraint `allowed : G → I → I → Prop`, and generating family `gens : J → G`
with words `words : G → List J` satisfying `wordValue gens (words g) = g`:

1. Every table `t ∈ out` satisfies `edgeTest gens t`, hence extends along `words` to a group
   homomorphism `ρ : G →* Equiv.Perm X`, and satisfies `permitted color allowed t`.
2. `profile color a = profile color b ↔ same color a b` for group actions `a, b : G →* Equiv.Perm X`
   (by gluing orbitwise equivariant color-preserving bijections across a multiset-matched bijection
   of `parts a ≃ parts b`).
3. Combining (2) with the invariants of `select` shows `out` is pairwise inequivalent under
   `same color`, and represents every permitted `ρ : G →* Equiv.Perm X` (whose restriction to
   `gens` rebuilds `⇑ρ` via `build words`).
-/

namespace OMA.P_mo_241776

open OMA.S_mo_241776

private lemma edgeTest_mul_wordValue {G X J : Type} [Group G]
    (gens : J → G) (t : Table G X) (ht : edgeTest gens t) (g : G) (w : List J) :
    t (g * wordValue gens w) = t g * wordValue (fun j => t (gens j)) w := by
  induction w using List.reverseRecOn generalizing g with
  | nil => simp [wordValue]
  | append_singleton w j ih =>
      simp only [wordValue, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton]
      rw [← mul_assoc, ht.2]
      exact congrArg (· * t (gens j)) (ih g)

private lemma hom_of_edgeTest {G X J : Type} [Group G]
    (gens : J → G) (words : G → List J) (hw : ∀ g, wordValue gens (words g) = g)
    (t : Table G X) (ht : edgeTest gens t) :
    ∃ ρ : G →* Equiv.Perm X, (⇑ρ : Table G X) = t := by
  refine ⟨⟨⟨t, ht.1⟩, fun g h => ?_⟩, rfl⟩
  have h1 := edgeTest_mul_wordValue gens t ht 1 (words h)
  rw [one_mul, hw h, ht.1, one_mul] at h1
  have h2 := edgeTest_mul_wordValue gens t ht g (words h)
  rw [hw h, ← h1] at h2
  exact h2

private lemma build_hom {G X J : Type} [Group G]
    (gens : J → G) (words : G → List J) (hw : ∀ g, wordValue gens (words g) = g)
    (ρ : G →* Equiv.Perm X) :
    build words (fun j => ρ (gens j)) = (⇑ρ : Table G X) := by
  have hword : ∀ w : List J, wordValue (fun j => ρ (gens j)) w = ρ (wordValue gens w) := by
    intro w
    induction w with
    | nil => simp [wordValue]
    | cons j w ih =>
        simp only [wordValue, List.map_cons, List.prod_cons, map_mul]
        change (ρ (gens j)) * wordValue (fun j => ρ (gens j)) w = ρ (gens j) * ρ (wordValue gens w)
        rw [ih]
  funext g
  dsimp [build]
  rw [hword (words g), hw g]

private lemma mem_select_subset {G X : Type} (rel : Table G X → Table G X → Prop)
    [DecidableRel rel] (l : List (Table G X)) {t : Table G X} (ht : t ∈ select rel l) :
    t ∈ l := by
  induction l with
  | nil => simp [select] at ht
  | cons a as ih =>
      dsimp only [select] at ht
      split_ifs at ht
      · exact List.mem_cons_of_mem _ (ih ht)
      · rcases List.mem_cons.mp ht with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih h)

private lemma pairwise_select {G X : Type} (rel : Table G X → Table G X → Prop)
    [DecidableRel rel] (l : List (Table G X)) :
    (select rel l).Pairwise (fun a b => ¬ rel a b) := by
  induction l with
  | nil => simp [select]
  | cons a as ih =>
      dsimp only [select]
      split_ifs with h
      · exact ih
      · refine List.pairwise_cons.mpr ⟨fun u hu hrel => h ?_, ih⟩
        exact List.any_eq_true.mpr ⟨u, hu, decide_eq_true hrel⟩

private lemma mem_select_of_mem {G X : Type} (rel : Table G X → Table G X → Prop)
    [DecidableRel rel] (hrefl : ∀ t, rel t t) (l : List (Table G X))
    {t : Table G X} (ht : t ∈ l) :
    ∃ u ∈ select rel l, rel t u := by
  induction l with
  | nil => simp at ht
  | cons a as ih =>
      dsimp only [select]
      rcases List.mem_cons.mp ht with rfl | has
      · split_ifs with h
        · obtain ⟨u, hu, hrel⟩ := List.any_eq_true.mp h
          exact ⟨u, hu, decide_eq_true_iff.mp hrel⟩
        · exact ⟨t, List.mem_cons_self, hrefl t⟩
      · split_ifs
        · exact ih has
        · obtain ⟨u, hu, hrel⟩ := ih has
          exact ⟨u, List.mem_cons_of_mem _ hu, hrel⟩

private lemma same_imp_profile_eq {G X I : Type} [Group G] [Fintype X]
    (color : X → I) {a b : Table G X} (hsame : same color a b) :
    profile color a = profile color b := by
  classical
  obtain ⟨π, hcol, hequiv⟩ := hsame
  have himg_orbit : ∀ x : X, π '' Set.range (fun g => a g x) = Set.range (fun g => b g (π x)) := by
    intro x
    ext y
    constructor
    · rintro ⟨w, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, (hequiv g x).symm⟩
    · rintro ⟨g, rfl⟩
      exact ⟨a g x, ⟨g, rfl⟩, hequiv g x⟩
  have hparts : parts b = (parts a).image (Set.image π) := by
    ext O
    simp only [parts, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨Set.range (fun g => a g (π.symm y)), ⟨π.symm y, rfl⟩, ?_⟩
      rw [himg_orbit (π.symm y), π.apply_symm_apply]
    · rintro ⟨O', ⟨x, rfl⟩, rfl⟩
      exact ⟨π x, (himg_orbit x).symm⟩
  have hpartName : ∀ O : Set X, partName color b (π '' O) = partName color a O := by
    intro O
    ext z
    constructor
    · rintro ⟨y, ⟨x, hxO, rfl⟩, rfl⟩
      refine ⟨x, hxO, Prod.ext (Set.ext fun g => ?_) (funext fun g => ?_)⟩
      · change a g x = x ↔ b g (π x) = π x
        rw [← π.injective.eq_iff, hequiv g x]
      · change color (a g x) = color (b g (π x))
        rw [← hequiv g x, hcol]
    · rintro ⟨x, hxO, rfl⟩
      refine ⟨π x, ⟨x, hxO, rfl⟩, Prod.ext (Set.ext fun g => ?_) (funext fun g => ?_)⟩
      · change b g (π x) = π x ↔ a g x = x
        rw [← hequiv g x, π.injective.eq_iff]
      · change color (b g (π x)) = color (a g x)
        rw [← hequiv g x, hcol]
  have hinj : Function.Injective (Set.image π) := Set.image_injective.mpr π.injective
  have hval : (parts b).val = (parts a).val.map (Set.image π) := by
    rw [hparts]
    exact Finset.image_val_of_injOn (fun O₁ _ O₂ _ h => hinj h)
  symm
  dsimp [profile]
  rw [hval, Multiset.map_map]
  refine Multiset.map_congr rfl fun O _ => ?_
  exact hpartName O

private lemma multiset_count_map_eq {α γ : Type*} [DecidableEq γ]
    (m : Multiset α) (fn : α → γ) (z : γ) :
    (m.map fn).count z = Multiset.card (m.filter (fun x => fn x = z)) := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
      rw [Multiset.map_cons, Multiset.filter_cons]
      by_cases h : fn x = z
      · simp [h, ih]
      · simp [Multiset.count_cons_of_ne (Ne.symm h), h, ih]

private lemma card_subtype_eq_count {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (s : Finset α) (fn : α → γ) (z : γ) :
    Fintype.card {O : {x // x ∈ s} // fn O.1 = z} = (s.val.map fn).count z := by
  rw [multiset_count_map_eq, Fintype.card_subtype]
  change (Finset.univ.filter (fun O : {x // x ∈ s} => fn O.1 = z)).card =
    (s.filter (fun x => fn x = z)).card
  refine Finset.card_bij (fun O _ => O.1) (fun O hO => ?_) (fun O₁ _ O₂ _ h => Subtype.ext h)
    (fun x hx => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hO ⊢
    exact ⟨O.2, hO⟩
  · simp only [Finset.mem_filter] at hx
    exact ⟨⟨x, hx.1⟩, by simp [hx.2], rfl⟩

private def homOrbit {G X : Type} [Group G] (ρ : G →* Equiv.Perm X) (x : X) : Set X :=
  Set.range (fun g => ρ g x)

private lemma mem_homOrbit_self {G X : Type} [Group G] (ρ : G →* Equiv.Perm X) (x : X) :
    x ∈ homOrbit ρ x :=
  ⟨1, by simp⟩

private lemma homOrbit_mem_parts {G X : Type} [Group G] [Fintype X]
    (ρ : G →* Equiv.Perm X) (x : X) :
    homOrbit ρ x ∈ parts (⇑ρ) :=
  Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩

private lemma homOrbit_eq_of_mem {G X : Type} [Group G] (ρ : G →* Equiv.Perm X)
    {x y : X} (hy : y ∈ homOrbit ρ x) :
    homOrbit ρ y = homOrbit ρ x := by
  obtain ⟨g₀, rfl⟩ := hy
  ext z
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g * g₀, by simp⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g * g₀⁻¹, by simp⟩

private lemma homOrbit_smul_mem {G X : Type} [Group G] [Fintype X] (ρ : G →* Equiv.Perm X)
    (g : G) {x : X} {O : Set X} (hO : O ∈ parts (⇑ρ)) (hx : x ∈ O) :
    ρ g x ∈ O := by
  classical
  obtain ⟨x₀, -, rfl⟩ := Finset.mem_image.mp hO
  obtain ⟨h, rfl⟩ := hx
  exact ⟨g * h, by simp⟩

private lemma exists_orbitEquiv {G X I : Type} [Group G]
    (color : X → I) (ρ₁ ρ₂ : G →* Equiv.Perm X)
    (O₁ O₂ : Set X) (hO₁ : ∃ x₀, O₁ = homOrbit ρ₁ x₀) (hO₂ : ∃ y₀, O₂ = homOrbit ρ₂ y₀)
    (hp : partName color (⇑ρ₁) O₁ = partName color (⇑ρ₂) O₂) :
    ∃ e : {x : X // x ∈ O₁} ≃ {y : X // y ∈ O₂},
      (∀ x : {x : X // x ∈ O₁}, color (e x).1 = color x.1) ∧
      (∀ (g : G) (x : {x : X // x ∈ O₁}) (hx' : ρ₁ g x.1 ∈ O₁),
        (e ⟨ρ₁ g x.1, hx'⟩).1 = ρ₂ g (e x).1) := by
  classical
  let x₀ := Classical.choose hO₁
  have hx₀_eq : O₁ = homOrbit ρ₁ x₀ := Classical.choose_spec hO₁
  have hx₀ : x₀ ∈ O₁ := hx₀_eq ▸ mem_homOrbit_self ρ₁ x₀
  have hmem : (({g | ρ₁ g x₀ = x₀} : Set G), fun g => color (ρ₁ g x₀)) ∈
      partName color (⇑ρ₂) O₂ := by
    rw [← hp]
    exact ⟨x₀, hx₀, rfl⟩
  let y₀ := Classical.choose hmem
  have hy₀_spec := Classical.choose_spec hmem
  have hy₀ : y₀ ∈ O₂ := hy₀_spec.1
  have hy₀_eq_pair := hy₀_spec.2
  have hstab : {g | ρ₂ g y₀ = y₀} = {g | ρ₁ g x₀ = x₀} :=
    congrArg Prod.fst hy₀_eq_pair
  have hcol_orb : ∀ g : G, color (ρ₂ g y₀) = color (ρ₁ g x₀) :=
    congrFun (congrArg Prod.snd hy₀_eq_pair)
  have hO₂_eq : O₂ = homOrbit ρ₂ y₀ := by
    obtain ⟨z₀, hz₀⟩ := hO₂
    rw [hz₀]
    exact (homOrbit_eq_of_mem ρ₂ (hz₀ ▸ hy₀)).symm
  have hwd₁ : ∀ g₁ g₂ : G, ρ₁ g₁ x₀ = ρ₁ g₂ x₀ → ρ₂ g₁ y₀ = ρ₂ g₂ y₀ := by
    intro g₁ g₂ heq
    have hmem₁ : g₂⁻¹ * g₁ ∈ {g | ρ₁ g x₀ = x₀} := by
      show ρ₁ (g₂⁻¹ * g₁) x₀ = x₀
      rw [map_mul, Equiv.Perm.mul_apply, heq, ← Equiv.Perm.mul_apply, ← map_mul,
        inv_mul_cancel, map_one, Equiv.Perm.one_apply]
    rw [← hstab] at hmem₁
    have hmem₂ : ρ₂ (g₂⁻¹ * g₁) y₀ = y₀ := hmem₁
    calc
      ρ₂ g₁ y₀ = ρ₂ g₂ (ρ₂ (g₂⁻¹ * g₁) y₀) := by
        rw [← Equiv.Perm.mul_apply, ← map_mul]
        simp
      _ = ρ₂ g₂ y₀ := by rw [hmem₂]
  have hwd₂ : ∀ g₁ g₂ : G, ρ₂ g₁ y₀ = ρ₂ g₂ y₀ → ρ₁ g₁ x₀ = ρ₁ g₂ x₀ := by
    intro g₁ g₂ heq
    have hmem₂ : g₂⁻¹ * g₁ ∈ {g | ρ₂ g y₀ = y₀} := by
      show ρ₂ (g₂⁻¹ * g₁) y₀ = y₀
      rw [map_mul, Equiv.Perm.mul_apply, heq, ← Equiv.Perm.mul_apply, ← map_mul,
        inv_mul_cancel, map_one, Equiv.Perm.one_apply]
    rw [hstab] at hmem₂
    have hmem₁ : ρ₁ (g₂⁻¹ * g₁) x₀ = x₀ := hmem₂
    calc
      ρ₁ g₁ x₀ = ρ₁ g₂ (ρ₁ (g₂⁻¹ * g₁) x₀) := by
        rw [← Equiv.Perm.mul_apply, ← map_mul]
        simp
      _ = ρ₁ g₂ x₀ := by rw [hmem₁]
  let toF : {x : X // x ∈ O₁} → {y : X // y ∈ O₂} := fun ⟨x, hx⟩ =>
    have h : ∃ g : G, ρ₁ g x₀ = x := by rw [hx₀_eq] at hx; exact hx
    ⟨ρ₂ (Classical.choose h) y₀, by rw [hO₂_eq]; exact ⟨Classical.choose h, rfl⟩⟩
  let invF : {y : X // y ∈ O₂} → {x : X // x ∈ O₁} := fun ⟨y, hy⟩ =>
    have h : ∃ g : G, ρ₂ g y₀ = y := by rw [hO₂_eq] at hy; exact hy
    ⟨ρ₁ (Classical.choose h) x₀, by rw [hx₀_eq]; exact ⟨Classical.choose h, rfl⟩⟩
  refine ⟨⟨toF, invF, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    apply Subtype.ext
    have h₁ : ∃ g : G, ρ₁ g x₀ = x := by rw [hx₀_eq] at hx; exact hx
    let g₁ := Classical.choose h₁
    have hg₁ : ρ₁ g₁ x₀ = x := Classical.choose_spec h₁
    have h₂ : ∃ g : G, ρ₂ g y₀ = ρ₂ g₁ y₀ := ⟨g₁, rfl⟩
    have hg₂ := Classical.choose_spec h₂
    exact (hwd₂ _ g₁ hg₂).trans hg₁
  · rintro ⟨y, hy⟩
    apply Subtype.ext
    have h₁ : ∃ g : G, ρ₂ g y₀ = y := by rw [hO₂_eq] at hy; exact hy
    let g₁ := Classical.choose h₁
    have hg₁ : ρ₂ g₁ y₀ = y := Classical.choose_spec h₁
    have h₂ : ∃ g : G, ρ₁ g x₀ = ρ₁ g₁ x₀ := ⟨g₁, rfl⟩
    have hg₂ := Classical.choose_spec h₂
    exact (hwd₁ _ g₁ hg₂).trans hg₁
  · rintro ⟨x, hx⟩
    change color (toF ⟨x, hx⟩).1 = color x
    dsimp only [toF]
    have h : ∃ g : G, ρ₁ g x₀ = x := by rw [hx₀_eq] at hx; exact hx
    rw [hcol_orb (Classical.choose h), Classical.choose_spec h]
  · rintro g ⟨x, hx⟩ hx'
    change (toF ⟨ρ₁ g x, hx'⟩).1 = ρ₂ g (toF ⟨x, hx⟩).1
    dsimp only [toF]
    have hx_ex : ∃ g₁ : G, ρ₁ g₁ x₀ = x := by rw [hx₀_eq] at hx; exact hx
    have hmem_orb : ρ₁ g x ∈ O₁ := hx'
    have hgx_ex : ∃ g₂ : G, ρ₁ g₂ x₀ = ρ₁ g x := by rw [hx₀_eq] at hmem_orb; exact hmem_orb
    let g₁ := Classical.choose hx_ex
    let g₂ := Classical.choose hgx_ex
    have heq : ρ₁ g₂ x₀ = ρ₁ (g * g₁) x₀ := by
      rw [Classical.choose_spec hgx_ex, map_mul, Equiv.Perm.mul_apply, Classical.choose_spec hx_ex]
    calc
      ρ₂ g₂ y₀ = ρ₂ (g * g₁) y₀ := hwd₁ g₂ (g * g₁) heq
      _ = ρ₂ g (ρ₂ g₁ y₀) := by rw [map_mul, Equiv.Perm.mul_apply]

private lemma same_of_profile_eq {G X I : Type} [Group G] [Fintype X]
    (color : X → I) (ρ₁ ρ₂ : G →* Equiv.Perm X)
    (hprof : profile color (⇑ρ₁) = profile color (⇑ρ₂)) :
    same color (⇑ρ₁) (⇑ρ₂) := by
  classical
  let A := {O : Set X // O ∈ parts (⇑ρ₁)}
  let B := {O' : Set X // O' ∈ parts (⇑ρ₂)}
  let f : A → Set (Set G × (G → I)) := fun O => partName color (⇑ρ₁) O.1
  let g : B → Set (Set G × (G → I)) := fun O' => partName color (⇑ρ₂) O'.1
  have hcount : ∀ z, Fintype.card {O : A // f O = z} = Fintype.card {O' : B // g O' = z} := by
    intro z
    rw [card_subtype_eq_count (parts (⇑ρ₁)) (partName color (⇑ρ₁)) z,
      card_subtype_eq_count (parts (⇑ρ₂)) (partName color (⇑ρ₂)) z]
    exact congrArg (Multiset.count z) hprof
  let ez : ∀ z, {O : A // f O = z} ≃ {O' : B // g O' = z} :=
    fun z => Fintype.equivOfCardEq (hcount z)
  let φ : A ≃ B :=
    (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight ez).trans (Equiv.sigmaFiberEquiv g))
  have hφ_prop : ∀ O : A, partName color (⇑ρ₁) O.1 = partName color (⇑ρ₂) (φ O).1 := by
    intro O
    change f O = g (φ O)
    exact ((ez (f O) ⟨O, rfl⟩).2).symm
  have hO₁ : ∀ O : A, ∃ x₀, O.1 = homOrbit ρ₁ x₀ := by
    intro O
    obtain ⟨x₀, -, hx₀⟩ := Finset.mem_image.mp O.2
    exact ⟨x₀, hx₀.symm⟩
  have hO₂ : ∀ O' : B, ∃ y₀, O'.1 = homOrbit ρ₂ y₀ := by
    intro O'
    obtain ⟨y₀, -, hy₀⟩ := Finset.mem_image.mp O'.2
    exact ⟨y₀, hy₀.symm⟩
  let hex_orb : ∀ O : A, ∃ e : {x : X // x ∈ O.1} ≃ {y : X // y ∈ (φ O).1},
      (∀ x : {x : X // x ∈ O.1}, color (e x).1 = color x.1) ∧
      (∀ (g : G) (x : {x : X // x ∈ O.1}) (hx' : ρ₁ g x.1 ∈ O.1),
        (e ⟨ρ₁ g x.1, hx'⟩).1 = ρ₂ g (e x).1) :=
    fun O => exists_orbitEquiv color ρ₁ ρ₂ O.1 (φ O).1 (hO₁ O) (hO₂ (φ O)) (hφ_prop O)
  let e_orb : ∀ O : A, {x : X // x ∈ O.1} ≃ {y : X // y ∈ (φ O).1} :=
    fun O => Classical.choose (hex_orb O)
  have he_orb_spec : ∀ O : A,
      (∀ x : {x : X // x ∈ O.1}, color (e_orb O x).1 = color x.1) ∧
      (∀ (g : G) (x : {x : X // x ∈ O.1}) (hx' : ρ₁ g x.1 ∈ O.1),
        (e_orb O ⟨ρ₁ g x.1, hx'⟩).1 = ρ₂ g (e_orb O x).1) :=
    fun O => Classical.choose_spec (hex_orb O)
  let splitA : X ≃ Σ O : A, {x : X // x ∈ O.1} :=
    { toFun := fun x => ⟨⟨homOrbit ρ₁ x, homOrbit_mem_parts ρ₁ x⟩, x, mem_homOrbit_self ρ₁ x⟩
      invFun := fun s => s.2.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨O, ⟨x, hx⟩⟩
        obtain ⟨x₀, hx₀⟩ := hO₁ O
        have heqO : (⟨homOrbit ρ₁ x, homOrbit_mem_parts ρ₁ x⟩ : A) = O := by
          apply Subtype.ext
          rw [hx₀]
          exact homOrbit_eq_of_mem ρ₁ (hx₀ ▸ hx)
        refine Sigma.ext heqO ?_
        exact (Subtype.heq_iff_coe_eq (fun y => iff_of_eq (congrArg (fun S : A => y ∈ S.1) heqO))).mpr rfl }
  let splitB : X ≃ Σ O' : B, {y : X // y ∈ O'.1} :=
    { toFun := fun y => ⟨⟨homOrbit ρ₂ y, homOrbit_mem_parts ρ₂ y⟩, y, mem_homOrbit_self ρ₂ y⟩
      invFun := fun s => s.2.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨O', ⟨y, hy⟩⟩
        obtain ⟨y₀, hy₀⟩ := hO₂ O'
        have heqO' : (⟨homOrbit ρ₂ y, homOrbit_mem_parts ρ₂ y⟩ : B) = O' := by
          apply Subtype.ext
          rw [hy₀]
          exact homOrbit_eq_of_mem ρ₂ (hy₀ ▸ hy)
        refine Sigma.ext heqO' ?_
        exact (Subtype.heq_iff_coe_eq (fun z => iff_of_eq (congrArg (fun S : B => z ∈ S.1) heqO'))).mpr rfl }
  let π : Equiv.Perm X := splitA.trans ((Equiv.sigmaCongr φ e_orb).trans splitB.symm)
  refine ⟨π, fun x => ?_, fun g x => ?_⟩
  · change color (e_orb ⟨homOrbit ρ₁ x, homOrbit_mem_parts ρ₁ x⟩
      ⟨x, mem_homOrbit_self ρ₁ x⟩).1 = color x
    exact (he_orb_spec _).1 _
  · let O : A := ⟨homOrbit ρ₁ x, homOrbit_mem_parts ρ₁ x⟩
    have hx' : ρ₁ g x ∈ O.1 := homOrbit_smul_mem ρ₁ g O.2 (mem_homOrbit_self ρ₁ x)
    have hO_eq : (⟨homOrbit ρ₁ (ρ₁ g x), homOrbit_mem_parts ρ₁ (ρ₁ g x)⟩ : A) = O := by
      apply Subtype.ext
      exact homOrbit_eq_of_mem ρ₁ hx'
    have hsig :
        splitA (ρ₁ g x) = ⟨O, ⟨ρ₁ g x, hx'⟩⟩ := by
      dsimp [splitA]
      refine Sigma.ext hO_eq ?_
      exact (Subtype.heq_iff_coe_eq (fun y => iff_of_eq (congrArg (fun S : A => y ∈ S.1) hO_eq))).mpr rfl
    have hπ₁ : π (ρ₁ g x) = (e_orb O ⟨ρ₁ g x, hx'⟩).1 := by
      change (splitB.symm (Equiv.sigmaCongr φ e_orb (splitA (ρ₁ g x)))) = _
      rw [hsig]
      rfl
    have hπ₂ : π x = (e_orb O ⟨x, mem_homOrbit_self ρ₁ x⟩).1 := rfl
    rw [hπ₁, hπ₂]
    exact (he_orb_spec O).2 g ⟨x, mem_homOrbit_self ρ₁ x⟩ hx'

private lemma main_body : ∀ (G X I J : Type) [Group G] [Fintype G] [Fintype X] [Fintype J]
    [DecidableEq J] [DecidableEq X]
    (gens : J → G) (words : G → List J), (∀ g, wordValue gens (words g) = g) →
    ∀ (color : X → I) (allowed : G → I → I → Prop),
    let out := representatives gens words color allowed
    (∀ t ∈ out, ∃ ρ : G →* Equiv.Perm X, (⇑ρ : Table G X) = t ∧ permitted color allowed t) ∧
    out.Pairwise (fun t u => ¬ same color t u) ∧
    ∀ ρ : G →* Equiv.Perm X, permitted color allowed ρ →
      ∃ t ∈ out, same color ρ t := by
  intro G X I J _ _ _ _ _ _ gens words hw color allowed
  classical
  dsimp only [representatives]
  set candidates := (Finset.univ : Finset (J → Equiv.Perm X)).toList.map (build words)
  set filtered := candidates.filter fun t => decide (edgeTest gens t ∧ permitted color allowed t)
  set out := select (fun a b => profile color a = profile color b) filtered
  have hout_filt : ∀ t ∈ out, t ∈ filtered := fun t ht => mem_select_subset _ filtered ht
  have hpart1 : ∀ t ∈ out, ∃ ρ : G →* Equiv.Perm X,
      (⇑ρ : Table G X) = t ∧ permitted color allowed t := by
    intro t ht
    have hf := List.mem_filter.mp (hout_filt t ht)
    have hdec : edgeTest gens t ∧ permitted color allowed t := decide_eq_true_eq.mp hf.2
    obtain ⟨ρ, hρ⟩ := hom_of_edgeTest gens words hw t hdec.1
    exact ⟨ρ, hρ, hdec.2⟩
  refine ⟨hpart1, ?_, ?_⟩
  · have hpw := pairwise_select (fun a b => profile color a = profile color b) filtered
    refine List.Pairwise.imp_of_mem ?_ hpw
    intro t u ht hu hne hsame
    exact hne (same_imp_profile_eq color hsame)
  · intro ρ hperm
    have hmem_cand : (⇑ρ : Table G X) ∈ candidates := by
      refine List.mem_map.mpr ⟨fun j => ρ (gens j), Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
      exact build_hom gens words hw ρ
    have hedge : edgeTest gens (⇑ρ : Table G X) := ⟨ρ.map_one, fun g j => ρ.map_mul g (gens j)⟩
    have hmem_filt : (⇑ρ : Table G X) ∈ filtered :=
      List.mem_filter.mpr ⟨hmem_cand, decide_eq_true ⟨hedge, hperm⟩⟩
    obtain ⟨t, ht_out, hprof⟩ :=
      mem_select_of_mem (fun a b => profile color a = profile color b) (fun _ => rfl)
        filtered hmem_filt
    obtain ⟨ρ_t, hρ_t, _⟩ := hpart1 t ht_out
    refine ⟨t, ht_out, ?_⟩
    rw [← hρ_t] at hprof ⊢
    exact same_of_profile_eq color ρ ρ_t hprof

end OMA.P_mo_241776

theorem OMA.solution : type_of% @OMA.S_mo_241776.main :=
  OMA.P_mo_241776.main_body
