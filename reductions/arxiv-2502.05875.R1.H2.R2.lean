import OMAReductions.R_arxiv_2502_05875_R1

/-!
Two order questions in connected finite rank at least three, with a
parabolic support lemma and an obstruction theorem.

In H1, whenever two extensions of a biclosed set X introduce the
same simple root, it suffices to find any common strict extension
of X. The extension need not contain that root. The proof of H4
shows that this gives interpolation. Maximize two lower bounds,
then minimize two upper bounds. The four extremal bounds agree
on every simple root by H1 and complementation. Reflecting any
number of times preserves this property, forcing equality.

Riesz interpolation, chain unions and chain intersections give arbitrary
joins and meets. Given a strict pair, choose a root of minimum support
in the difference and restrict to that finite face. Every root in the
projected difference has full support. Zorn's lemma finds a cover in the
projected interval, even when no cover is known to add just one root.
Separation by finite semidistributive lattices lifts along the restriction
and detects both semidistributive laws. Finally the two adjoints to every
finite restriction give arbitrary rank.

In finite rank the fourth theorem isolates the obstruction. For a
lattice where all covers crossing a simple root are singleton steps,
one can refine any finite semidistributive observation by recording a
simple bit and the observation after reflection. Iteration detects all
roots. Thus the finite separation test H3 is needed only for a diagram
with a nonsingleton simple crossing, which need not be the cover to
be separated.

The component construction is adapted from the parent reduction by
@bigdegenenergy. The independent researcher contributed the connectedness
proof, the parabolic support argument and the uniform rank two theorem.
The theoretical researcher developed the wall argument and the reduction.
-/

namespace OMA.R_arxiv_2502_05875_R1_H2_R2

open OMA.S_arxiv_2502_05875

namespace FullSupportConn222

open OMA.S_arxiv_2502_05875
open OMA.R_arxiv_2502_05875_R1

/-- Any two coordinates in the support of a positive root lie in the same connected component
of the Coxeter graph `M x y ≠ 2`. -/
private theorem support_reflTransGen {I : Type*} (M : CoxeterMatrix I) {v : RootSpace I}
    (hv : v ∈ positiveRoots M) {a b : I} (ha : v a ≠ 0) (hb : v b ≠ 0) :
    Relation.ReflTransGen (fun x y : I => M x y ≠ 2) a b := by
  let r : I → I → Prop := fun x y => M x y ≠ 2
  let N : ∀ c : Quot r, CoxeterMatrix {k : I // Quot.mk r k = c} := fun c =>
    { M := fun x y => M x.1 y.1
      isSymm := by ext x y; exact M.symmetric y.1 x.1
      diagonal := fun x => M.diagonal x.1
      off_diagonal := fun x y hxy => M.off_diagonal x.1 y.1 (fun h => hxy (Subtype.ext h)) }
  have hMN : ∀ c (x y : {k : I // Quot.mk r k = c}), N c x y = M x.1 y.1 := fun _ _ _ => rfl
  rcases exists_comp_of_mem_positiveRoots M N hMN hv with ⟨c, u, _, hu_eq⟩
  have hmem_comp : ∀ k : I, v k ≠ 0 → Quot.mk r k = c := by
    intro k hk
    by_contra hkc
    apply hk
    rw [← hu_eq, Finsupp.mapDomain, Finsupp.sum_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    classical
    dsimp only
    rw [Finsupp.single_apply, if_neg (fun h : x.1 = k => hkc (h ▸ x.2))]
  have hca : Quot.mk r a = c := hmem_comp a ha
  have hcb : Quot.mk r b = c := hmem_comp b hb
  have heqv : Relation.EqvGen r a b := Quot.eqvGen_exact (hca.trans hcb.symm)
  have hpath := eqvGen_to_comp_reflTransGen M heqv c hca hcb
  suffices ∀ y : {k : I // Quot.mk r k = c},
      Relation.ReflTransGen (fun u v : {k : I // Quot.mk r k = c} => M u.1 v.1 ≠ 2) ⟨a, hca⟩ y →
      Relation.ReflTransGen (fun x y : I => M x y ≠ 2) a y.1 from this ⟨b, hcb⟩ hpath
  intro y h
  induction h with
  | refl => exact .refl
  | tail _ hxy ih => exact ih.tail hxy

/-- If `M` has a positive root with full support (`∀ i, v i ≠ 0`), then the Coxeter graph
`M x y ≠ 2` is connected. -/
private theorem connected_of_full_support {I : Type*} (M : CoxeterMatrix I) {v : RootSpace I}
    (hv : v ∈ positiveRoots M) (hfull : ∀ i : I, v i ≠ 0) :
    ∀ a b : I, Relation.ReflTransGen (fun x y : I => M x y ≠ 2) a b :=
  fun a b => support_reflTransGen M hv (hfull a) (hfull b)

end FullSupportConn222

section

variable {A : Type*} [PartialOrder A]

/-- Binary interpolation makes a minimal common upper bound least.
In a chain-complete order we can then take arbitrary suprema by a second
application of Zorn to the lower bounds of the set of upper bounds. -/
private theorem complete_of_interpolation
    (up : ∀ c : Set A, IsChain (· ≤ ·) c → ∃ z, IsLUB c z)
    (down : ∀ c : Set A, IsChain (· ≥ ·) c → ∃ z, IsGLB c z)
    (ip : ∀ x y u v : A, x ≤ u → y ≤ u → x ≤ v → y ≤ v →
      ∃ z, x ≤ z ∧ y ≤ z ∧ z ≤ u ∧ z ≤ v) :
    ∃ L : CompleteLattice A, ∀ x y : A, L.le x y ↔ x ≤ y := by
  have two (x y : A) : ∃ z, x ≤ z ∧ y ≤ z ∧ ∀ u, x ≤ u → y ≤ u → z ≤ u := by
    let T : Set A := {z | x ≤ z ∧ y ≤ z}
    have chain (c : Set A) (hc : c ⊆ T) (ht : IsChain (· ≥ ·) c) :
        ∃ z ∈ T, ∀ w ∈ c, z ≤ w := by
      obtain ⟨z, hz⟩ := down c ht
      exact ⟨z, ⟨hz.2 (fun _ hw => (hc hw).1), hz.2 (fun _ hw => (hc hw).2)⟩, hz.1⟩
    obtain ⟨z, hz⟩ := zorn_le₀ (α := Aᵒᵈ) T chain
    have hz' : z ∈ T := hz.1
    refine ⟨z, hz'.1, hz'.2, ?_⟩
    intro u xu yu
    obtain ⟨w, xw, yw, wz, wu⟩ := ip x y z u hz'.1 hz'.2 xu yu
    exact le_trans (hz.2 (show w ∈ T from ⟨xw,yw⟩) wz) wu
  have lub (s : Set A) : ∃ z, IsLUB s z := by
    let T := lowerBounds (upperBounds s)
    have chain (c : Set A) (hc : c ⊆ T) (ht : IsChain (· ≤ ·) c) :
        ∃ z ∈ T, ∀ w ∈ c, w ≤ z := by
      obtain ⟨z, hz⟩ := up c ht
      exact ⟨z, fun _ hu => hz.2 (fun _ hw => hc hw hu), hz.1⟩
    obtain ⟨z, hz⟩ := zorn_le₀ T chain
    refine ⟨z, ?_, hz.1⟩
    intro x hx
    obtain ⟨w, zw, xw, h⟩ := two z x
    have hw : w ∈ T := fun u hu => h u (hz.1 hu) (hu hx)
    exact xw.trans (hz.2 hw zw)
  choose top good using lub
  let : SupSet A := ⟨top⟩
  exact ⟨completeLatticeOfSup A good, fun _ _ => Iff.rfl⟩

end

section

variable {A : Type*} [PartialOrder A]

/-- A coordinate continuous on chains has a jump across a cover
inside any interval on which it changes. Several coordinates may jump. -/
private theorem coordinate_cover (P : A → Prop)
    (up : ∀ c : Set A, IsChain (· ≤ ·) c → c.Nonempty →
      (∀ w ∈ c, ¬ P w) → ∃ z, IsLUB c z ∧ ¬ P z)
    (down : ∀ c : Set A, IsChain (· ≥ ·) c → c.Nonempty →
      (∀ w ∈ c, P w) → ∃ z, IsGLB c z ∧ P z)
    {x y : A} (xy : x ≤ y) (hx : ¬ P x) (hy : P y) :
    ∃ a b, x ≤ a ∧ a ⋖ b ∧ b ≤ y ∧ ¬ P a ∧ P b := by
  let L : Set A := {z | z ≤ y ∧ ¬P z}
  have step (c : Set A) (hc : c ⊆ L) (ht : IsChain (· ≤ ·) c)
      (z : A) (hz : z ∈ c) : ∃ t ∈ L, ∀ w ∈ c, w ≤ t := by
    obtain ⟨t, h, nt⟩ := up c ht ⟨z,hz⟩ fun _ hw => (hc hw).2
    exact ⟨t, ⟨h.2 (fun _ hw => (hc hw).1),nt⟩, h.1⟩
  obtain ⟨a, xa, ha⟩ := zorn_le_nonempty₀ L step x ⟨xy,hx⟩
  let U : Set A := {z | a ≤ z ∧ P z}
  have dual (c : Set A) (hc : c ⊆ U) (ht : IsChain (· ≥ ·) c)
      (z : A) (hz : z ∈ c) : ∃ t ∈ U, ∀ w ∈ c, t ≤ w := by
    obtain ⟨t, h, pt⟩ := down c ht ⟨z,hz⟩ fun _ hw => (hc hw).2
    exact ⟨t, ⟨h.2 (fun _ hw => (hc hw).1),pt⟩, h.1⟩
  obtain ⟨b, by₀, hb⟩ := zorn_le_nonempty₀ (α := Aᵒᵈ) U dual y ⟨ha.1.1,hy⟩
  have ab : a ≤ b := hb.1.1
  have nb : P b := hb.1.2
  have na : ¬ P a := ha.1.2
  refine ⟨a,b,xa,⟨lt_of_le_of_ne ab (fun eq => na (eq.symm ▸ nb)),?_⟩,by₀,na,nb⟩
  intro t at₀ tb
  by_cases pt : P t
  · exact tb.not_ge (hb.2 ⟨at₀.le,pt⟩ tb.le)
  · exact at₀.not_ge (ha.2 ⟨tb.le.trans by₀,pt⟩ at₀.le)

end

section

variable {A B : Type*} [CompleteLattice A] [CompleteLattice B]

/-- Every complete surjection admits two sections. The section by least
representatives preserves joins and the one by greatest representatives
preserves meets. No cardinality hypothesis is needed. -/
private theorem lift_sections (f : CompleteLatticeHom A B) (hf : Function.Surjective f) :
    ∃ l u : B → A, GaloisConnection l f ∧ GaloisConnection f u ∧
      (∀ y, f (l y) = y) ∧ (∀ y, f (u y) = y) := by
  have fm : Monotone f := by
    intro x y le
    exact sup_eq_right.mp ((map_sup f x y).symm.trans (congrArg f (sup_eq_right.mpr le)))
  let l (y : B) := sInf {x | y ≤ f x}
  let u (y : B) := sSup {x | f x ≤ y}
  have lo (y : B) : y ≤ f (l y) := by
    dsimp only [l]
    rw [map_sInf]
    exact le_sInf (by rintro _ ⟨x,hx,rfl⟩; exact hx)
  have hi (y : B) : f (u y) ≤ y := by
    dsimp only [u]
    rw [map_sSup]
    exact sSup_le (by rintro _ ⟨x,hx,rfl⟩; exact hx)
  have a : GaloisConnection l f := fun y x =>
    ⟨fun h => (lo y).trans (fm h), fun h => sInf_le (show x ∈ {t | y ≤ f t} from h)⟩
  have b : GaloisConnection f u := fun x y =>
    ⟨fun h => le_sSup (show x ∈ {t | f t ≤ y} from h), fun h => (fm h).trans (hi y)⟩
  refine ⟨l,u,a,b,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := hf y
    exact le_antisymm (fm ((a _ _).mpr le_rfl)) (lo _)
  · intro y
    obtain ⟨x,rfl⟩ := hf y
    exact le_antisymm (hi _) (fm ((b _ _).mp le_rfl))

private theorem image_semidistributive (f : CompleteLatticeHom A B) (hf : Function.Surjective f)
    (s : (∀ x y z : A, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y) ∧
         (∀ x y z : A, x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y)) :
    (∀ x y z : B, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y) ∧
    (∀ x y z : B, x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y) := by
  obtain ⟨l,u,g,h,fl,fu⟩ := lift_sections f hf
  constructor
  · intro x y z eq
    have e : l x ⊔ l y = l x ⊔ l z := by rw [← g.l_sup, ← g.l_sup, eq]
    simpa only [map_sup,map_inf,fl] using congrArg f (s.1 _ _ _ e)
  · intro x y z eq
    have e : u x ⊓ u y = u x ⊓ u z := by rw [← h.u_inf, ← h.u_inf, eq]
    simpa only [map_sup,map_inf,fu] using congrArg f (s.2 _ _ _ e)

end

section

variable {A : Type*} [CompleteLattice A]

/-- Joint order reflection needs only separating strictly comparable elements.
The separating quotients for the two laws can depend on the pair. -/
private theorem semidistributive_of_strict (T : ℕ → Type)
    (sep : ∀ a b : A, a < b → ∃ (k : ℕ) (F : CompleteLattice (T k)),
      let _ := F
      ∃ f : CompleteLatticeHom A (T k), Function.Surjective f ∧ f a ≠ f b ∧
        (∀ x y z : T k, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y) ∧
        (∀ x y z : T k, x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y)) :
    ((∀ x y z : A, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y) ∧
     (∀ x y z : A, x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y)) ∧
    (∀ x y : A, x ≠ y →
      ∃ (k : ℕ) (F : CompleteLattice (T k)), let _ := F
      ∃ f : CompleteLatticeHom A (T k), Function.Surjective f ∧ f x ≠ f y) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x y z eq
    by_contra bad
    have lt : x ⊔ (y ⊓ z) < x ⊔ y := lt_of_le_of_ne (sup_le_sup_left inf_le_left x) bad
    obtain ⟨k,F,f,_,ne,sd,_⟩ := sep _ _ lt
    let _ := F
    apply ne
    rw [map_sup,map_inf,map_sup]
    exact sd _ _ _ (by simpa only [map_sup] using congrArg f eq)
  · intro x y z eq
    by_contra bad
    have lt : x ⊓ y < x ⊓ (y ⊔ z) :=
      lt_of_le_of_ne (inf_le_inf_left x le_sup_left) (Ne.symm bad)
    obtain ⟨k,F,f,_,ne,_,sd⟩ := sep _ _ lt
    let _ := F
    apply ne
    rw [map_inf,map_inf,map_sup]
    exact (sd _ _ _ (by simpa only [map_inf] using congrArg f eq)).symm
  · intro x y ne
    by_cases h : x ≤ y
    · obtain ⟨k,F,f,hf,d,_⟩ := sep x y (lt_of_le_of_ne h ne)
      exact ⟨k,F,f,hf,d⟩
    · have lt : x ⊓ y < x := lt_of_le_of_ne inf_le_left fun e =>
        h (e ▸ (inf_le_right : x ⊓ y ≤ y))
      obtain ⟨k,F,f,hf,d,_⟩ := sep _ _ lt
      let _ := F
      refine ⟨k,F,f,hf,fun e => d ?_⟩
      rw [map_inf,e,inf_idem]

end

section

variable {A B C : Type*} [CompleteLattice A] [CompleteLattice B] [CompleteLattice C]

/-- Pull a finite witness across an onto map with both adjoints.
A witness separating a subinterval separates the ambient endpoints. -/
private theorem pull_witness (r : A → B) (e g : B → A) (lo : GaloisConnection e r)
    (hi : GaloisConnection r g) (sur : Function.Surjective r)
    (f : CompleteLatticeHom B C) (hf : Function.Surjective f)
    {x y : A} {a b : B} (xa : r x ≤ a) (ab : a ≤ b) (by' : b ≤ r y) (ne : f a ≠ f b) :
    ∃ h : CompleteLatticeHom A C, Function.Surjective h ∧ h x ≠ h y := by
  let R : CompleteLatticeHom A B :=
    { toFun := r
      map_sInf' := by
        intro s
        change r (sInf s) = sInf (r '' s)
        rw [lo.u_sInf,sInf_image]
      map_sSup' := by
        intro s
        change r (sSup s) = sSup (r '' s)
        rw [hi.l_sSup,sSup_image] }
  have m : Monotone f := by
    intro x y le
    exact sup_eq_right.mp ((map_sup f x y).symm.trans (congrArg f (sup_eq_right.mpr le)))
  refine ⟨f.comp R,hf.comp sur,fun h => ne (le_antisymm (m ab) ?_)⟩
  change f (r x) = f (r y) at h
  exact (m by').trans (h.ge.trans (m xa))

end

section

open OMA.S_arxiv_2502_05875 OMA.R_arxiv_2502_05875_R1

variable {I : Type} {M : CoxeterMatrix I}

/-- Membership in a supremum of a chain comes from a single member.
The empty chain gives the empty biclosed set. -/
private theorem chain_up (c : Set (Biclosed M)) (h : IsChain (· ≤ ·) c) :
    ∃ z, IsLUB c z ∧ ∀ x, x ∈ z.val ↔ ∃ w ∈ c, x ∈ w.val := by
  let D := {x | ∃ w ∈ c, x ∈ w.val}
  have sub : D ⊆ positiveRoots M := by
    rintro x ⟨w,_,hx⟩
    exact w.property.1 hx
  have cl : ClosedInRoots (positiveRoots M) D := by
    rintro x y ⟨i,hi,hx⟩ ⟨j,hj,hy⟩ a b ha hb hr
    rcases h.total hi hj with le | le
    · exact ⟨j,hj,j.property.2.1 _ _ ((show i.val ⊆ j.val from le) hx) hy a b ha hb hr⟩
    · exact ⟨i,hi,i.property.2.1 _ _ hx ((show j.val ⊆ i.val from le) hy) a b ha hb hr⟩
  have co : ClosedInRoots (positiveRoots M) (positiveRoots M \ D) := by
    rintro x y ⟨ux,hx⟩ ⟨uy,hy⟩ a b ha hb hr
    refine ⟨hr,?_⟩
    rintro ⟨j,hj,t⟩
    exact (j.property.2.2 x y ⟨ux,fun h => hx ⟨j,hj,h⟩⟩
      ⟨uy,fun h => hy ⟨j,hj,h⟩⟩ a b ha hb hr).2 t
  refine ⟨⟨D,sub,cl,co⟩,⟨?_,?_⟩,fun _ => Iff.rfl⟩
  · intro j hj x hx
    exact ⟨j,hj,hx⟩
  · intro y hy
    rintro x ⟨j,hj,hx⟩
    exact (show j.val ⊆ y.val from hy hj) hx

/-- Dually, the empty meet is the set of positive roots, and the meet
of every nonempty chain is its ordinary intersection. -/
private theorem chain_down (c : Set (Biclosed M)) (h : IsChain (· ≥ ·) c) :
    ∃ z, IsGLB c z ∧ ∀ x, x ∈ z.val ↔ x ∈ positiveRoots M ∧ ∀ w ∈ c, x ∈ w.val := by
  classical
  let D := {x | x ∈ positiveRoots M ∧ ∀ w ∈ c, x ∈ w.val}
  have cl : ClosedInRoots (positiveRoots M) D := by
    rintro x y ⟨_,hx⟩ ⟨_,hy⟩ a b ha hb hr
    exact ⟨hr,fun j hj => j.property.2.1 x y (hx j hj) (hy j hj) a b ha hb hr⟩
  have co : ClosedInRoots (positiveRoots M) (positiveRoots M \ D) := by
    rintro x y ⟨ux,hx⟩ ⟨uy,hy⟩ a b ha hb hr
    have nx : ¬ ∀ w ∈ c, x ∈ w.val := fun H => hx ⟨ux,H⟩
    have ny : ¬ ∀ w ∈ c, y ∈ w.val := fun H => hy ⟨uy,H⟩
    push Not at nx ny
    obtain ⟨i,hi,tx⟩ := nx
    obtain ⟨j,hj,ty⟩ := ny
    refine ⟨hr,fun t => ?_⟩
    rcases h.total hi hj with le | le
    · exact (j.property.2.2 x y ⟨ux,fun q => tx ((show j.val ⊆ i.val from le) q)⟩
        ⟨uy,ty⟩ a b ha hb hr).2 (t.2 _ hj)
    · exact (i.property.2.2 x y ⟨ux,tx⟩
        ⟨uy,fun q => ty ((show i.val ⊆ j.val from le) q)⟩ a b ha hb hr).2 (t.2 _ hi)
  refine ⟨⟨D,fun _ hx => hx.1,cl,co⟩,⟨?_,?_⟩,fun _ => Iff.rfl⟩
  · intro j hj x hx
    exact hx.2 _ hj
  · intro y hy x hx
    exact ⟨y.property.1 hx,fun j hj => (show y.val ⊆ j.val from hy hj) hx⟩

private theorem jump_interval {x y : Biclosed M} (h : x < y) :
    ∃ a b, x ≤ a ∧ a ⋖ b ∧ b ≤ y := by
  classical
  have no : ¬ y.val ⊆ x.val := not_le_of_gt h
  obtain ⟨v,hvy,hvx⟩ := Set.not_subset.mp no
  have up : ∀ c : Set (Biclosed M), IsChain (· ≤ ·) c → c.Nonempty →
      (∀ w ∈ c, v ∉ w.val) → ∃ z, IsLUB c z ∧ v ∉ z.val := by
    intro c hc _ hn
    obtain ⟨z,hz,mem⟩ := chain_up c hc
    exact ⟨z,hz,fun t => by obtain ⟨w,hw,q⟩ := (mem v).mp t; exact hn w hw q⟩
  have down : ∀ c : Set (Biclosed M), IsChain (· ≥ ·) c → c.Nonempty →
      (∀ w ∈ c, v ∈ w.val) → ∃ z, IsGLB c z ∧ v ∈ z.val := by
    intro c hc _ hn
    obtain ⟨z,hz,mem⟩ := chain_down c hc
    exact ⟨z,hz,(mem v).mpr ⟨y.property.1 hvy,hn⟩⟩
  obtain ⟨a,b,ha,hab,hb,_⟩ := coordinate_cover (fun w : Biclosed M => v ∈ w.val)
    up down h.le hvx hvy
  exact ⟨a,b,ha,hab,hb⟩

end

section

open OMA.S_arxiv_2502_05875 OMA.R_arxiv_2502_05875_R1

/-- Component maps adapted from the parent reduction by @bigdegenenergy.
It suffices to glue a single intermediate biclosed set per component. -/
private theorem connected_interpolation
    (small : ∀ (T : Type) [Finite T], Nat.card T ≤ 2 → ∀ D : CoxeterMatrix T,
      ∃ L : CompleteLattice (Biclosed D), (∀ a b, L.le a b ↔ a.val ⊆ b.val) ∧
        @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L)
    (ip : ∀ (T : Type) [Finite T], 3 ≤ Nat.card T → ∀ D : CoxeterMatrix T,
      (∀ i j : T, Relation.ReflTransGen (fun a b => D a b ≠ 2) i j) →
      ∀ x y u v : Biclosed D, x.val ⊆ u.val → y.val ⊆ u.val →
        x.val ⊆ v.val → y.val ⊆ v.val →
          ∃ z : Biclosed D, x.val ⊆ z.val ∧ y.val ⊆ z.val ∧ z.val ⊆ u.val ∧ z.val ⊆ v.val)
    (I : Type) [Finite I] (M : CoxeterMatrix I) :
    ∃ L : CompleteLattice (Biclosed M), ∀ a b, L.le a b ↔ a.val ⊆ b.val := by
  refine complete_of_interpolation (fun c h => ?_) (fun c h => ?_) ?_
  · obtain ⟨z,hz,_⟩ := chain_up c h
    exact ⟨z,hz⟩
  · obtain ⟨z,hz,_⟩ := chain_down c h
    exact ⟨z,hz⟩
  intro x y u v xu yu xv yv
  let N : ∀ c : Quot (fun a b : I => M a b ≠ 2),
      CoxeterMatrix {k : I // Quot.mk (fun a b : I => M a b ≠ 2) k = c} :=
    fun c =>
      { M := Matrix.of fun x y => M x.1 y.1
        isSymm := Matrix.IsSymm.ext fun x y => M.symmetric y.1 x.1
        diagonal := fun x => M.diagonal x.1
        off_diagonal := fun x y hxy => M.off_diagonal x.1 y.1 (Subtype.coe_ne_coe.mpr hxy) }
  have hMN : ∀ c (x y : {k : I // Quot.mk (fun a b : I => M a b ≠ 2) k = c}),
      N c x y = M x.1 y.1 := fun _ _ _ => rfl
  let toProd : Biclosed M →
      ∀ c, Biclosed (N c) :=
    fun B c =>
      ⟨(Finsupp.mapDomain Subtype.val) ⁻¹' B.val,
        fun u hu => (mapDomain_mem_positiveRoots_iff M N hMN c u).mp (B.2.1 hu),
        fun u v hu hv a b ha hb hw => by
          have hwM : a • Finsupp.mapDomain Subtype.val u +
              b • Finsupp.mapDomain Subtype.val v ∈ positiveRoots M := by
            rw [← mapDomain_linear_comb]
            exact mapDomain_mem_positiveRoots_of_mem M (N c) (hMN c) hw
          have hB := B.2.2.1 _ _ hu hv a b ha hb hwM
          rwa [← mapDomain_linear_comb] at hB,
        fun u v hu hv a b ha hb hw => by
          have hwM : a • Finsupp.mapDomain Subtype.val u +
              b • Finsupp.mapDomain Subtype.val v ∈ positiveRoots M := by
            rw [← mapDomain_linear_comb]
            exact mapDomain_mem_positiveRoots_of_mem M (N c) (hMN c) hw
          have huM : Finsupp.mapDomain Subtype.val u ∈
              positiveRoots M \ B.val :=
            ⟨mapDomain_mem_positiveRoots_of_mem M (N c) (hMN c) hu.1, hu.2⟩
          have hvM : Finsupp.mapDomain Subtype.val v ∈
              positiveRoots M \ B.val :=
            ⟨mapDomain_mem_positiveRoots_of_mem M (N c) (hMN c) hv.1, hv.2⟩
          have hB := B.2.2.2 _ _ huM hvM a b ha hb hwM
          exact ⟨hw, by rw [← mapDomain_linear_comb] at hB; exact hB.2⟩⟩
  let fromProd : (∀ c, Biclosed (N c)) →
      Biclosed M :=
    fun S =>
      ⟨⋃ c, (Finsupp.mapDomain Subtype.val) '' (S c).val,
        by
          rintro v hv
          rcases Set.mem_iUnion.mp hv with ⟨c, u, hu, rfl⟩
          exact mapDomain_mem_positiveRoots_of_mem M (N c) (hMN c) ((S c).2.1 hu),
        closedInRoots_iUnion_image M N hMN (fun c => (S c).val)
          (fun c => (S c).2.1) (fun c => (S c).2.2.1),
        by
          have hdiff : positiveRoots M \
              (⋃ c, (Finsupp.mapDomain Subtype.val) '' (S c).val) =
              ⋃ c, (Finsupp.mapDomain Subtype.val) ''
                (positiveRoots (N c) \ (S c).val) := by
            ext v
            constructor
            · rintro ⟨hvR, hvnot⟩
              rcases exists_comp_of_mem_positiveRoots M N hMN hvR with ⟨c, u, huR, rfl⟩
              refine Set.mem_iUnion.mpr ⟨c, u, ⟨huR, ?_⟩, rfl⟩
              intro huS
              exact hvnot (Set.mem_iUnion.mpr ⟨c, u, huS, rfl⟩)
            · intro hv
              rcases Set.mem_iUnion.mp hv with ⟨c, u, ⟨huR, huS⟩, rfl⟩
              exact ⟨mapDomain_mem_positiveRoots_of_mem M (N c) (hMN c) huR,
                fun hmem => huS ((mem_iUnion_image_iff M N (fun c' => (S c').val) huR).mp hmem)⟩
          rw [hdiff]
          exact closedInRoots_iUnion_image M N hMN
            (fun c => positiveRoots (N c) \ (S c).val)
            (fun _ => Set.sdiff_subset) (fun c => (S c).2.2.2)⟩
  have single : ∀ c, ∃ z : Biclosed (N c), (toProd x c).val ⊆ z.val ∧
      (toProd y c).val ⊆ z.val ∧ z.val ⊆ (toProd u c).val ∧ z.val ⊆ (toProd v c).val := by
    intro c
    let T := {k : I // Quot.mk (fun a b : I => M a b ≠ 2) k = c}
    have mono {a b : Biclosed M} (h : a ≤ b) : (toProd a c).val ⊆ (toProd b c).val :=
      fun _ r => (show a.val ⊆ b.val from h) r
    by_cases card : Nat.card T ≤ 2
    · obtain ⟨L,ord,_⟩ := small _ card (N c)
      refine ⟨L.sup (toProd x c) (toProd y c), (ord _ _).mp (L.le_sup_left _ _),
        (ord _ _).mp (L.le_sup_right _ _), ?_, ?_⟩
      · exact (ord _ _).mp (L.sup_le _ _ _ ((ord _ _).mpr (mono xu)) ((ord _ _).mpr (mono yu)))
      · exact (ord _ _).mp (L.sup_le _ _ _ ((ord _ _).mpr (mono xv)) ((ord _ _).mpr (mono yv)))
    · refine ip T (by omega) (N c) ?_ _ _ _ _ (mono xu) (mono yu) (mono xv) (mono yv)
      intro a b
      have heq : Quot.mk (fun a b : I => M a b ≠ 2) a.1 =
          Quot.mk (fun a b : I => M a b ≠ 2) b.1 := a.2.trans b.2.symm
      exact eqvGen_to_comp_reflTransGen M (Quot.eqvGen_exact heq) c a.2 b.2
  choose z xz yz zu zv using single
  have lower (w : Biclosed M) (h : ∀ c, (toProd w c).val ⊆ (z c).val) : w ≤ fromProd z := by
    intro r hr
    obtain ⟨c,t,_,rfl⟩ := exists_comp_of_mem_positiveRoots M N hMN (w.property.1 hr)
    exact Set.mem_iUnion.mpr ⟨c,t,h c hr,rfl⟩
  have upper (w : Biclosed M) (h : ∀ c, (z c).val ⊆ (toProd w c).val) : fromProd z ≤ w := by
    intro r hr
    obtain ⟨c,t,ht,rfl⟩ := Set.mem_iUnion.mp hr
    exact h c ht
  exact ⟨_,lower x xz, lower y yz, upper u zu, upper v zv⟩

end

section

open OMA.S_arxiv_2502_05875

section

open OMA.R_arxiv_2502_05875_R1

variable {I : Type} {M : CoxeterMatrix I} {J : Finset I}
    {N : CoxeterMatrix (↥J)}

private theorem supported_list (w : List I) (hw : ∀ i ∈ w, i ∈ J) :
    ∃ ys : List (↥J), ys.map Subtype.val = w := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons i w ih =>
    obtain ⟨ys,hy⟩ := ih fun a ha => hw a (List.mem_cons_of_mem _ ha)
    exact ⟨⟨i,hw i (List.mem_cons_self ..)⟩ :: ys,by simp [hy]⟩

private theorem root_face (hMN : ∀ i j : ↥J, N i j = M i.val j.val)
    (support : ∀ x : RootSpace I, x ∈ positiveRoots M → (∀ i ∉ J, x i=0) →
      ∃ (i : I) (w : List I), i∈J ∧ (∀ j ∈ w, j∈J) ∧ w.foldl (reflect M) (simpleRoot i)=x)
    (x : RootSpace I) (hx : x ∈ positiveRoots M) :
    (∀ i ∉ J, x i=0) ↔ ∃ y ∈ positiveRoots N, Finsupp.mapDomain Subtype.val y=x := by
  constructor
  · intro hm
    obtain ⟨i,w,hi,hw,he⟩ := support x hx hm
    obtain ⟨ys,rfl⟩ := supported_list w hw
    let j : ↥J := ⟨i,hi⟩
    let u := ys.foldl (reflect N) (simpleRoot j)
    have hu : Finsupp.mapDomain Subtype.val u=x := by
      dsimp only [u]
      rw [← foldl_reflect_map_val M N hMN,mapDomain_simpleRoot]
      exact he
    refine ⟨u,⟨(mapDomain_nonneg_iff u).mp ?_,j,ys,rfl⟩,hu⟩
    rw [hu]
    exact hx.1
  · rintro ⟨y,_,rfl⟩ i hi
    rw [Finsupp.mapDomain_of_notMem_range]
    exact fun ⟨j,hj⟩ => hi (hj ▸ j.property)

private theorem face_nonneg {u v : RootSpace I} {a b : ℝ} (hu : u ∈ positiveRoots M)
    (hv : v ∈ positiveRoots M) (ha : 0 < a) (hb : 0 ≤ b)
    (h : ∀ i ∉ J, (a • u + b • v) i=0) : ∀ i ∉ J, u i=0 := by
  intro i hi
  have he := h i hi
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at he
  exact le_antisymm (le_of_mul_le_mul_left (by
    linarith only [he,mul_nonneg hb (hv.1 i)] : a*u i ≤ a*0) ha) (hu.1 i)

private theorem low_extension (hMN : ∀ i j : ↥J, N i j = M i.val j.val)
    (face : ∀ x ∈ positiveRoots M, (∀ i ∉ J, x i=0) ↔
      ∃ y ∈ positiveRoots N, Finsupp.mapDomain Subtype.val y=x)
    (B : Biclosed N) :
    ∃ C : Biclosed M, C.val = Finsupp.mapDomain Subtype.val '' B.val := by
  let F : RootSpace (↥J) → RootSpace I := Finsupp.mapDomain Subtype.val
  have inj : Function.Injective F := Finsupp.mapDomain_injective Subtype.val_injective
  have maps : ∀ {y}, y ∈ positiveRoots N → F y ∈ positiveRoots M :=
    fun hy => mapDomain_mem_positiveRoots_of_mem M N hMN hy
  have full : ∀ {y}, F y ∈ positiveRoots M → y ∈ positiveRoots N := by
    intro y hy
    obtain ⟨z,hz,eq⟩ := (face _ hy).mp (by
      intro i hi
      dsimp only [F]
      rw [Finsupp.mapDomain_of_notMem_range]
      exact fun ⟨j,hj⟩ => hi (hj ▸ j.property))
    rwa [← inj eq]
  have sub : F '' B.val ⊆ positiveRoots M := by
    rintro _ ⟨y,hy,rfl⟩
    exact maps (B.property.1 hy)
  have cl : ClosedInRoots (positiveRoots M) (F '' B.val) := by
    rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ a b ha hb hr
    have eq : F (a • u + b • v)=a • F u+b • F v := mapDomain_linear_comb _ _ _ _
    exact ⟨_,B.property.2.1 u v hu hv a b ha hb (full (eq.symm ▸ hr)),eq⟩
  have co : ClosedInRoots (positiveRoots M) (positiveRoots M \ F '' B.val) := by
    rintro u v ⟨ux,hu⟩ ⟨vx,hv⟩ a b ha hb hr
    refine ⟨hr,?_⟩
    rintro ⟨y,hy,eq⟩
    have supp := (face _ hr).mpr ⟨y,B.property.1 hy,eq⟩
    have hx : ∃ t, t ∈ positiveRoots N \ B.val ∧ a • F t=a • u ∨ a=0 := by
      by_cases h : a=0
      · exact ⟨0,Or.inr h⟩
      obtain ⟨x,xt,ex⟩ := (face _ ux).mp (face_nonneg ux vx (lt_of_le_of_ne ha (Ne.symm h)) hb supp)
      exact ⟨x,Or.inl ⟨⟨xt,fun hx => hu ⟨x,hx,ex⟩⟩,congrArg (a • ·) ex⟩⟩
    have hv' : ∃ t, t ∈ positiveRoots N \ B.val ∧ b • F t=b • v ∨ b=0 := by
      by_cases h : b=0
      · exact ⟨0,Or.inr h⟩
      have sv : ∀ i ∉ J, (b • v+a • u) i=0 := by rw [add_comm];exact supp
      obtain ⟨x,xt,ex⟩ := (face _ vx).mp (face_nonneg vx ux (lt_of_le_of_ne hb (Ne.symm h)) ha sv)
      exact ⟨x,Or.inl ⟨⟨xt,fun hx => hv ⟨x,hx,ex⟩⟩,congrArg (b • ·) ex⟩⟩
    have both (X Y : RootSpace (↥J)) (hX : X ∈ positiveRoots N \ B.val)
        (hY : Y ∈ positiveRoots N \ B.val) (eqX : a • F X=a • u)
        (eqY : b • F Y=b • v) : False := by
      have he : a • X + b • Y=y := by
        apply inj
        rw [show F (a • X + b • Y)=a • F X + b • F Y from mapDomain_linear_comb _ _ _ _,
          eqX,eqY,eq]
      have h := B.property.2.2 X Y hX hY a b ha hb (he.symm ▸ B.property.1 hy)
      exact h.2 (he.symm ▸ hy)
    rcases hx with ⟨X,⟨hX,eX⟩|rfl⟩ <;> rcases hv' with ⟨Y,⟨hY,eY⟩|rfl⟩
    · exact both X Y hX hY eX eY
    · exact both X X hX hX eX (by simp)
    · exact both Y Y hY hY (by simp) eY
    · exact OMA.R_arxiv_2502_05875_R1.ne_zero_of_mem_positiveRoots hr (by simp)
  exact ⟨⟨_,sub,cl,co⟩,rfl⟩

private theorem complement (x : Biclosed M) :
    ∃ y : Biclosed M, y.val=positiveRoots M \ x.val := by
  have inv : positiveRoots M \ (positiveRoots M \ x.val)=x.val :=
    Set.sdiff_sdiff_cancel_left x.property.1
  exact ⟨⟨_,Set.sdiff_subset,x.property.2.2,by rw [inv];exact x.property.2.1⟩,rfl⟩

private theorem face_maps (hMN : ∀ i j : ↥J, N i j = M i.val j.val)
    (face : ∀ x ∈ positiveRoots M, (∀ i ∉ J, x i=0) ↔
      ∃ y ∈ positiveRoots N, Finsupp.mapDomain Subtype.val y=x) :
    ∃ (r : Biclosed M → Biclosed N) (e g : Biclosed N → Biclosed M),
      (∀ B C, (e B).val ⊆ C.val ↔ B.val ⊆ (r C).val) ∧
      (∀ C B, (r C).val ⊆ B.val ↔ C.val ⊆ (g B).val) ∧
      Function.Surjective r ∧
      (∀ C x, x ∈ (r C).val ↔ x ∈ positiveRoots N ∧ Finsupp.mapDomain Subtype.val x ∈ C.val) ∧
      ∀ C x, x ∈ (e (r C)).val ↔ x ∈ C.val ∧ ∀ i ∉ J, x i=0 := by
  let F : RootSpace (↥J) → RootSpace I := Finsupp.mapDomain Subtype.val
  have inj : Function.Injective F := Finsupp.mapDomain_injective Subtype.val_injective
  have maps : ∀ {y}, y ∈ positiveRoots N → F y ∈ positiveRoots M :=
    fun hy => mapDomain_mem_positiveRoots_of_mem M N hMN hy
  let r : Biclosed M → Biclosed N := fun C =>
    ⟨{x | x ∈ positiveRoots N ∧ F x ∈ C.val}, fun _ hx => hx.1, by
      intro u v hu hv a b ha hb hr
      have eq : F (a • u+b • v)=a • F u+b • F v := mapDomain_linear_comb _ _ _ _
      exact ⟨hr,eq.symm ▸ C.property.2.1 _ _ hu.2 hv.2 a b ha hb (eq ▸ maps hr)⟩, by
      intro u v hu hv a b ha hb hr
      refine ⟨hr,?_⟩
      have eq : F (a • u+b • v)=a • F u+b • F v := mapDomain_linear_comb _ _ _ _
      have h := C.property.2.2 (F u) (F v)
        ⟨maps hu.1,fun t => hu.2 ⟨hu.1,t⟩⟩
        ⟨maps hv.1,fun t => hv.2 ⟨hv.1,t⟩⟩ a b ha hb (eq ▸ maps hr)
      exact fun t => h.2 (eq ▸ t.2)⟩
  have rr (x) (C : Biclosed M) : x ∈ (r C).val ↔ x ∈ positiveRoots N ∧ F x ∈ C.val := Iff.rfl
  choose e he using low_extension hMN face
  choose cm hm using (complement (M:=M))
  choose cn hn using (complement (M:=N))
  refine ⟨r,e,fun B => cm (e (cn B)),?_,?_,?_,fun C x => rr x C,?_⟩
  · intro B C
    rw [he]
    constructor
    · exact fun sub x hx => (rr x C).mpr ⟨B.property.1 hx,sub ⟨x,hx,rfl⟩⟩
    · rintro sub _ ⟨x,hx,rfl⟩
      exact ((rr x C).mp (sub hx)).2
  · intro C B
    rw [hm,he,hn]
    constructor
    · intro sub x hx
      refine ⟨C.property.1 hx,?_⟩
      rintro ⟨z,⟨hz,hno⟩,rfl⟩
      exact hno (sub ((rr _ _).mpr ⟨hz,hx⟩))
    · intro sub x hx
      obtain ⟨xt,fx⟩ := (rr _ _).mp hx
      by_contra h
      exact (sub fx).2 ⟨x,⟨xt,h⟩,rfl⟩
  · intro B
    refine ⟨e B,Subtype.ext ?_⟩
    ext x
    rw [rr,he]
    constructor
    · rintro ⟨_,y,hy,eq⟩
      rwa [← inj eq]
    · exact fun hx => ⟨B.property.1 hx,x,hx,rfl⟩
  · intro C x
    rw [he]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨ht,hc⟩ := (rr _ _).mp hy
      exact ⟨hc,(face _ (maps ht)).mpr ⟨y,ht,rfl⟩⟩
    · rintro ⟨hx,hs⟩
      obtain ⟨y,ht,rfl⟩ := (face _ (C.property.1 hx)).mp hs
      exact ⟨y,(rr _ _).mpr ⟨ht,hx⟩,rfl⟩

end

end

section

open OMA.S_arxiv_2502_05875

/-- An interval has a finite parabolic projection in which it stays
strict and every root in the difference has full support. Choose a root
of minimum support size in the difference. No finiteness of the ambient
diagram is required here. -/
private theorem minimal_face
    (par : ∀ (I : Type) (M : CoxeterMatrix I) (J : Finset I) (x : RootSpace I),
    x ∈ positiveRoots M → (∀ i ∉ J, x i=0) →
      ∃ (i : I) (w : List I), i∈J ∧ (∀ j ∈ w, j∈J) ∧
        w.foldl (reflect M) (simpleRoot i)=x)
    {I : Type} {M : CoxeterMatrix I} {x y : Biclosed M} (h : x < y) :
    ∃ (T : Type) (_ : Finite T) (D : CoxeterMatrix T)
      (r : Biclosed M → Biclosed D) (e g : Biclosed D → Biclosed M),
      GaloisConnection e r ∧ GaloisConnection r g ∧ Function.Surjective r ∧
        r x < r y ∧
        ∀ v ∈ (r y).val, v ∉ (r x).val → ∀ i : T, v i ≠ 0 := by
  classical
  have P : ∃ n : ℕ, ∃ v ∈ y.val, v ∉ x.val ∧ v.support.card = n := by
    obtain ⟨v,hvy,hvx⟩ := Set.not_subset.mp (show ¬y.val ⊆ x.val from not_le_of_gt h)
    exact ⟨_,v,hvy,hvx,rfl⟩
  obtain ⟨v,hvy,hvx,vn⟩ := Nat.find_spec P
  let J := v.support
  let N : CoxeterMatrix (↥J) :=
    { M := Matrix.of fun x y => M x.val y.val
      isSymm := Matrix.IsSymm.ext fun x y => M.symmetric y.val x.val
      diagonal := fun x => M.diagonal x.val
      off_diagonal := fun x y hxy =>
        M.off_diagonal x.val y.val (Subtype.coe_ne_coe.mpr hxy) }
  have hn : ∀ i j : ↥J, N i j = M i.val j.val := fun _ _ => rfl
  have face := root_face hn (par I M J)
  obtain ⟨r,e,g,lo,hi,sur,mem,_⟩ := face_maps hn face
  have re : GaloisConnection r g := hi
  refine ⟨↥J,inferInstance,N,r,e,g,lo,hi,sur,lt_of_le_not_ge (re.monotone_l h.le) ?_,?_⟩
  · intro back
    obtain ⟨z,hz,eq⟩ := (face v (y.property.1 hvy)).mp
      (fun i no => Finsupp.notMem_support_iff.mp no)
    have yz : z ∈ (r y).val := (mem _ _).mpr ⟨hz,eq.symm ▸ hvy⟩
    exact hvx (eq ▸ ((mem _ _).mp ((show (r y).val ⊆ (r x).val from back) yz)).2)
  · intro w hw nw i
    let u : RootSpace I := Finsupp.mapDomain Subtype.val w
    have hu : u ∈ y.val := ((mem _ _).mp hw).2
    have nu : u ∉ x.val := fun t => nw ((mem _ _).mpr ⟨((mem _ _).mp hw).1,t⟩)
    have sub : u.support ⊆ J := by
      intro j hj
      by_contra no
      exact Finsupp.mem_support_iff.mp hj
        (((face u (y.property.1 hu)).mpr ⟨w,((mem _ _).mp hw).1,rfl⟩) j no)
    have eq : u.support = J := Finset.eq_of_subset_of_card_le sub
      (vn.trans_le (Nat.find_min' P ⟨u,hu,nu,rfl⟩))
    have nz := Finsupp.mem_support_iff.mp (show i.val ∈ u.support from eq.symm ▸ i.property)
    exact fun zero => nz ((Finsupp.mapDomain_apply Subtype.val_injective w i).trans zero)

end

section

open OMA.S_arxiv_2502_05875

/-- Detect a full-support cover. In ranks at most two we can ask directly
for the finite quotient. Otherwise full support forces connectedness. -/
private theorem detect_jump
    (small : ∀ (T : Type) [Finite T], Nat.card T ≤ 2 → ∀ D : CoxeterMatrix T,
      ∃ L : CompleteLattice (Biclosed D), (∀ a b, L.le a b ↔ a.val ⊆ b.val) ∧
        @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L)
    (conn : ∀ (T : Type) (D : CoxeterMatrix T) (v : RootSpace T),
      v ∈ positiveRoots D → (∀ i, v i ≠ 0) →
        ∀ i j : T, Relation.ReflTransGen (fun a b => D a b ≠ 2) i j)
    (ip : ∀ (T : Type) [Finite T], 3 ≤ Nat.card T → ∀ D : CoxeterMatrix T,
      (∀ i j : T, Relation.ReflTransGen (fun a b => D a b ≠ 2) i j) →
      ∀ x y u v : Biclosed D, x.val ⊆ u.val → y.val ⊆ u.val →
        x.val ⊆ v.val → y.val ⊆ v.val →
          ∃ z : Biclosed D, x.val ⊆ z.val ∧ y.val ⊆ z.val ∧ z.val ⊆ u.val ∧ z.val ⊆ v.val)
    (cv : ∀ (T : Type) [Finite T], 3 ≤ Nat.card T → ∀ D : CoxeterMatrix T,
      (∀ i j : T, Relation.ReflTransGen (fun a b => D a b ≠ 2) i j) →
      ∀ L : CompleteLattice (Biclosed D), (∀ a b, L.le a b ↔ a.val ⊆ b.val) →
        ∀ x y : Biclosed D, x ⋖ y → (∀ v ∈ y.val, v ∉ x.val → ∀ i : T, v i ≠ 0) →
          ∃ (k : ℕ) (F : CompleteLattice (Fin k))
            (f : @CompleteLatticeHom (Biclosed D) (Fin k) L F),
            Function.Surjective f ∧ f x ≠ f y ∧ @IsSemidistributive _ F.toLattice)
    {T : Type} [Finite T] {D : CoxeterMatrix T} {a b : Biclosed D}
    (ab : a ⋖ b) (full : ∀ v ∈ b.val, v ∉ a.val → ∀ i : T, v i ≠ 0) :
    ∃ (L : CompleteLattice (Biclosed D)), (∀ x y, L.le x y ↔ x.val ⊆ y.val) ∧
      ∃ (k : ℕ) (F : CompleteLattice (Fin k))
        (f : @CompleteLatticeHom (Biclosed D) (Fin k) L F),
        Function.Surjective f ∧ f a ≠ f b ∧ @IsSemidistributive _ F.toLattice := by
  by_cases card : Nat.card T ≤ 2
  · obtain ⟨L,ord,sd,sep⟩ := small _ card D
    obtain ⟨k,F,f,hf,ne⟩ := sep _ _ ab.lt.ne
    exact ⟨L,ord,k,F,f,hf,ne,@image_semidistributive _ _ L F f hf sd⟩
  · obtain ⟨v,hb,ha⟩ := Set.not_subset.mp (show ¬ b.val ⊆ a.val from not_le_of_gt ab.lt)
    have connected := conn T D v (b.property.1 hb) (full _ hb ha)
    obtain ⟨L,ord⟩ := connected_interpolation small ip T D
    exact ⟨L,ord,cv T (by omega) D connected L ord _ _ ab full⟩

/-- Sufficiency of two local hypotheses. The projection, the full-support
cover and the complete semidistributive quotient may all depend on the pair. -/
private theorem reduction
    (small : ∀ (T : Type) [Finite T], Nat.card T ≤ 2 → ∀ D : CoxeterMatrix T,
      ∃ L : CompleteLattice (Biclosed D), (∀ a b, L.le a b ↔ a.val ⊆ b.val) ∧
        @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L)
    (par : ∀ (I : Type) (M : CoxeterMatrix I) (J : Finset I) (x : RootSpace I),
    x ∈ positiveRoots M → (∀ i ∉ J, x i=0) →
      ∃ (i : I) (w : List I), i∈J ∧ (∀ j ∈ w, j∈J) ∧
        w.foldl (reflect M) (simpleRoot i)=x)
    (conn : ∀ (T : Type) (D : CoxeterMatrix T) (v : RootSpace T),
      v ∈ positiveRoots D → (∀ i, v i ≠ 0) →
        ∀ i j : T, Relation.ReflTransGen (fun a b => D a b ≠ 2) i j)
    (ip : ∀ (T : Type) [Finite T], 3 ≤ Nat.card T → ∀ D : CoxeterMatrix T,
      (∀ i j : T, Relation.ReflTransGen (fun a b => D a b ≠ 2) i j) →
      ∀ x y u v : Biclosed D, x.val ⊆ u.val → y.val ⊆ u.val →
        x.val ⊆ v.val → y.val ⊆ v.val →
          ∃ z : Biclosed D, x.val ⊆ z.val ∧ y.val ⊆ z.val ∧ z.val ⊆ u.val ∧ z.val ⊆ v.val)
    (cv : ∀ (T : Type) [Finite T], 3 ≤ Nat.card T → ∀ D : CoxeterMatrix T,
      (∀ i j : T, Relation.ReflTransGen (fun a b => D a b ≠ 2) i j) →
      ∀ L : CompleteLattice (Biclosed D), (∀ a b, L.le a b ↔ a.val ⊆ b.val) →
        ∀ x y : Biclosed D, x ⋖ y → (∀ v ∈ y.val, v ∉ x.val → ∀ i : T, v i ≠ 0) →
          ∃ (k : ℕ) (F : CompleteLattice (Fin k))
            (f : @CompleteLatticeHom (Biclosed D) (Fin k) L F),
            Function.Surjective f ∧ f x ≠ f y ∧ @IsSemidistributive _ F.toLattice)
    (I : Type) [Finite I] (M : CoxeterMatrix I) :
    ∃ L : CompleteLattice (Biclosed M), (∀ a b, L.le a b ↔ a.val ⊆ b.val) ∧
      @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L := by
  obtain ⟨L,ord⟩ := connected_interpolation small ip I M
  refine ⟨L,ord,@semidistributive_of_strict _ L Fin ?_⟩
  intro x y le
  have lt : x < y := lt_of_le_not_ge ((ord x y).mp (@le_of_lt _ L.toPreorder _ _ le))
    (fun h => @not_le_of_gt _ L.toPreorder _ _ le ((ord _ _).mpr h))
  obtain ⟨T,finite,D,r,e,g,lo,hi,sur,h,full⟩ := minimal_face par lt
  obtain ⟨a,b,xa,ab,by'⟩ := jump_interval h
  have allv : ∀ v ∈ b.val, v ∉ a.val → ∀ i, v i ≠ 0 := by
    intro v hv no
    apply full v ((show b.val ⊆ (r y).val from by') hv)
    exact fun q => no ((show (r x).val ⊆ a.val from xa) q)
  obtain ⟨K,ord',k,F,f,hf,ne,sd⟩ := detect_jump small conn ip cv ab allv
  have lo' : @GaloisConnection _ _ K.toPreorder L.toPreorder e r :=
    fun z w => (ord _ _).trans ((lo z w).trans (ord' _ _).symm)
  have hi' : @GaloisConnection _ _ L.toPreorder K.toPreorder r g :=
    fun w z => (ord' _ _).trans ((hi w z).trans (ord _ _).symm)
  obtain ⟨q,hq,nq⟩ := @pull_witness _ _ _ L K F r e g lo' hi' sur f hf x y a b
    ((ord' _ _).mpr xa) ((ord' _ _).mpr ab.le) ((ord' _ _).mpr by') ne
  exact ⟨k,F,q,hq,nq,sd⟩

end

section

open OMA.S_arxiv_2502_05875

section

variable {A J : Type} [PartialOrder A] [Preorder J]
  {B : J → Type} [∀ j, CompleteLattice (B j)]

private theorem localSup (r : ∀ j, A → B j) (e : ∀ j, B j → A)
    (lo : ∀ j, GaloisConnection (e j) (r j))
    (inc : ∀ x : A, Monotone fun j => e j (r j x))
    (sep : ∀ x y : A, (∀ j, r j x ≤ r j y) → x ≤ y)
    (dc : ∀ f : J → A, Monotone f → ∃ z, IsLUB (Set.range f) z)
    (s : Set A) : ∃ z, IsLUB s z := by
  let F : J → A := fun j => e j (⨆ x : s, r j x.val)
  have ex (j : J) (y : A) : F j ≤ y ↔ ∀ x : s, e j (r j x.val) ≤ y := by
    change e j (⨆ x : s, r j x.val) ≤ y ↔ _
    rw [lo j, iSup_le_iff]
    exact forall_congr' fun x => (lo j _ _).symm
  have fm : Monotone F := by
    intro i j ij
    apply (ex i _).mpr
    intro x
    exact (inc x.val ij).trans ((ex j (F j)).mp le_rfl x)
  obtain ⟨z,u,h⟩ := dc F fm
  refine ⟨z, ?_, ?_⟩
  · intro x hx
    apply sep
    intro j
    apply (lo j _ _).mp
    exact (ex j z).mp (u (Set.mem_range_self j)) ⟨x,hx⟩
  · intro y hy
    apply h
    rintro _ ⟨j,rfl⟩
    exact (ex j y).mpr fun x => (lo j _ _).mpr ((lo j).monotone_u (hy x.property))

private theorem transfer (r : ∀ j, A → B j) (e g : ∀ j, B j → A)
    (lo : ∀ j, GaloisConnection (e j) (r j))
    (hi : ∀ j, GaloisConnection (r j) (g j))
    (sur : ∀ j, Function.Surjective (r j))
    (inc : ∀ x : A, Monotone fun j => e j (r j x))
    (sep : ∀ x y : A, (∀ j, r j x ≤ r j y) → x ≤ y)
    (dc : ∀ f : J → A, Monotone f → ∃ z, IsLUB (Set.range f) z)
    (sd : ∀ j, IsSemidistributive (B j))
    (fin : ∀ j, HasSeparatingFiniteQuotients (B j)) :
    ∃ L : CompleteLattice A, (∀ x y, L.le x y ↔ x ≤ y) ∧
      @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L := by
  choose z hz using localSup r e lo inc sep dc
  let : SupSet A := ⟨z⟩
  let L : CompleteLattice A := completeLatticeOfSup A hz
  let R (j : J) : CompleteLatticeHom A (B j) :=
    { toFun := r j
      map_sInf' := by
        intro s
        change r j (sInf s) = sInf (r j '' s)
        rw [(lo j).u_sInf,sInf_image]
      map_sSup' := by
        intro s
        change r j (sSup s) = sSup (r j '' s)
        rw [(hi j).l_sSup,sSup_image] }
  have eq (x y : A) (h : ∀ j, R j x = R j y) : x=y :=
    le_antisymm (sep x y fun j => (h j).le) (sep y x fun j => (h j).ge)
  refine ⟨L,fun _ _ => Iff.rfl,⟨?_,?_⟩,?_⟩
  · intro a b c h
    apply eq
    intro j
    have hh := congrArg (R j) h
    rw [map_sup,map_sup] at hh
    rw [map_sup,map_inf,map_sup]
    exact (sd j).1 _ _ _ hh
  · intro a b c h
    apply eq
    intro j
    have hh := congrArg (R j) h
    rw [map_inf,map_inf] at hh
    rw [map_inf,map_sup,map_inf]
    exact (sd j).2 _ _ _ hh
  · intro a b h
    obtain ⟨j,ne⟩ : ∃ j, R j a ≠ R j b := by
      by_contra! h'
      exact h (eq a b h')
    obtain ⟨k,F,f,hf,hs⟩ := fin j _ _ ne
    let := F
    exact ⟨k,F,f.comp (R j),hf.comp (sur j),hs⟩

end

section

variable {I : Type} {M : CoxeterMatrix I}

private theorem union_dc (f : Finset I → Biclosed M) (h : Monotone f) :
    ∃ z, IsLUB (Set.range f) z := by
  classical
  let D := {x | ∃ j, x ∈ (f j).val}
  have sub : D ⊆ positiveRoots M := by
    rintro x ⟨j,hx⟩
    exact (f j).property.1 hx
  have cl : ClosedInRoots (positiveRoots M) D := by
    rintro x y ⟨i,hx⟩ ⟨j,hy⟩ a b ha hb hr
    refine ⟨i ∪ j,(f (i ∪ j)).property.2.1 _ _ ?_ ?_ a b ha hb hr⟩
    · exact (show (f i).val ⊆ (f (i ∪ j)).val from h Finset.subset_union_left) hx
    · exact (show (f j).val ⊆ (f (i ∪ j)).val from h Finset.subset_union_right) hy
  have co : ClosedInRoots (positiveRoots M) (positiveRoots M \ D) := by
    rintro x y ⟨ux,hx⟩ ⟨uy,hy⟩ a b ha hb hr
    refine ⟨hr,?_⟩
    rintro ⟨j,hj⟩
    exact ((f j).property.2.2 x y ⟨ux,fun h => hx ⟨j,h⟩⟩
      ⟨uy,fun h => hy ⟨j,h⟩⟩ a b ha hb hr).2 hj
  refine ⟨⟨D,sub,cl,co⟩,?_,?_⟩
  · rintro _ ⟨i,rfl⟩ x hx
    exact ⟨i,hx⟩
  · intro y hy
    rintro x ⟨i,hi⟩
    exact (show (f i).val ⊆ y.val from hy (Set.mem_range_self i)) hi

end

/-- Finite rank suffices without any bound on the matrix entries. -/
private theorem arbitrary_rank
    (par : ∀ (I : Type) (M : CoxeterMatrix I) (J : Finset I) (x : RootSpace I),
    x ∈ positiveRoots M → (∀ i ∉ J, x i=0) →
      ∃ (i : I) (w : List I), i∈J ∧ (∀ j ∈ w, j∈J) ∧
        w.foldl (reflect M) (simpleRoot i)=x)
    (small : ∀ (I : Type) [Finite I] (M : CoxeterMatrix I),
    ∃ L : CompleteLattice (Biclosed M),
      (∀ a b : Biclosed M, L.le a b ↔ a.val ⊆ b.val) ∧
        @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L)
    (I : Type) (M : CoxeterMatrix I) :
    ∃ L : CompleteLattice (Biclosed M), (∀ a b, L.le a b ↔ a.val ⊆ b.val) ∧
      @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L := by
  let N : ∀ J : Finset I, CoxeterMatrix (↥J) := fun J =>
    { M := Matrix.of fun x y => M x.val y.val
      isSymm := Matrix.IsSymm.ext fun x y => M.symmetric y.val x.val
      diagonal := fun x => M.diagonal x.val
      off_diagonal := fun x y hxy =>
        M.off_diagonal x.val y.val (Subtype.coe_ne_coe.mpr hxy) }
  have hn (J : Finset I) : ∀ x y : ↥J, N J x y = M x.val y.val :=
    fun _ _ => rfl
  choose r e g hr hg hs _mem he using fun J : Finset I =>
    face_maps (hn J) (root_face (hn J) (par I M J))
  choose L ord sd quo using fun J : Finset I => small (↥J) (N J)

  have lo : ∀ J, @GaloisConnection _ _ (L J).toPreorder _ (e J) (r J) := by
    intro J B C
    exact (hr J B C).trans (ord J B (r J C)).symm
  have hi : ∀ J, @GaloisConnection _ _ _ (L J).toPreorder (r J) (g J) := by
    intro J C B
    exact (ord J (r J C) B).trans (hg J C B)
  have inc : ∀ x, Monotone fun J => e J (r J x) := by
    intro x J K hj y hy
    obtain ⟨hx,hw⟩ := (he J x y).mp hy
    exact (he K x y).mpr ⟨hx,fun i hi => hw i (fun h => hi (hj h))⟩
  have sep : ∀ x y, (∀ J, (L J).le (r J x) (r J y)) → x ≤ y := by
    intro x y le v hv
    let J := v.support
    have hu : v ∈ (e J (r J x)).val := by
      exact (he _ _ _).mpr ⟨hv,fun i hi => Finsupp.notMem_support_iff.mp hi⟩
    exact (show (e J (r J x)).val ⊆ y.val from (lo J _ _).mpr (le J)) hu
  exact @transfer _ _ _ _ (fun J => Biclosed (N J)) L r e g lo hi hs inc sep union_dc sd quo

end

def H1 : Prop :=
  ∀ (T : Type) [Finite T], 3 ≤ Nat.card T → ∀ D : CoxeterMatrix T,
      (∀ i j : T, Relation.ReflTransGen (fun a b => D a b ≠ 2) i j) →
      ∀ (i : T) (x u v : Biclosed D), x.val ⊆ u.val → x.val ⊆ v.val →
        simpleRoot i ∉ x.val → simpleRoot i ∈ u.val → simpleRoot i ∈ v.val →
          ∃ z : Biclosed D, x < z ∧ z.val ⊆ u.val ∧ z.val ⊆ v.val

def H2 : Prop :=
  ∀ (I : Type) (M : CoxeterMatrix I) (J : Finset I) (x : RootSpace I),
    x ∈ positiveRoots M → (∀ i ∉ J, x i=0) →
      ∃ (i : I) (w : List I), i∈J ∧ (∀ j ∈ w, j∈J) ∧
        w.foldl (reflect M) (simpleRoot i)=x

def H3 : Prop :=
  ∀ (T : Type) [Finite T], 3 ≤ Nat.card T → ∀ D : CoxeterMatrix T,
      (∀ i j : T, Relation.ReflTransGen (fun a b => D a b ≠ 2) i j) →
      (∃ (i : T) (a b : Biclosed D) (v : RootSpace T),
          a ⋖ b ∧ simpleRoot i ∉ a.val ∧ simpleRoot i ∈ b.val ∧
          v ∈ b.val ∧ v ∉ a.val ∧ v ≠ simpleRoot i) →
      ∀ L : CompleteLattice (Biclosed D), (∀ a b, L.le a b ↔ a.val ⊆ b.val) →
        ∀ x y : Biclosed D, x ⋖ y → (∀ v ∈ y.val, v ∉ x.val → ∀ i : T, v i ≠ 0) →
          ∃ (k : ℕ) (F : CompleteLattice (Fin k))
            (f : @CompleteLatticeHom (Biclosed D) (Fin k) L F),
            Function.Surjective f ∧ f x ≠ f y ∧ @IsSemidistributive _ F.toLattice

def H4 : Prop :=
  ∀ (T : Type) [Finite T] (D : CoxeterMatrix T),
    (∃ L : CompleteLattice (Biclosed D), (∀ a b, L.le a b ↔ a.val ⊆ b.val) ∧
      @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L) ∨
    (3 ≤ Nat.card T ∧ ((∀ (i : T) (x u v : Biclosed D), x.val ⊆ u.val → x.val ⊆ v.val →
        simpleRoot i ∉ x.val → simpleRoot i ∈ u.val → simpleRoot i ∈ v.val →
          ∃ z : Biclosed D, x < z ∧ z.val ⊆ u.val ∧ z.val ⊆ v.val) →
      (∀ x y u v : Biclosed D, x.val ⊆ u.val → y.val ⊆ u.val →
        x.val ⊆ v.val → y.val ⊆ v.val →
          ∃ z : Biclosed D, x.val ⊆ z.val ∧ y.val ⊆ z.val ∧ z.val ⊆ u.val ∧ z.val ⊆ v.val) ∧
      ∃ (i : T) (a b : Biclosed D) (v : RootSpace T),
          a ⋖ b ∧ simpleRoot i ∉ a.val ∧ simpleRoot i ∈ b.val ∧
          v ∈ b.val ∧ v ∉ a.val ∧ v ≠ simpleRoot i))

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2502_05875_R1.H2 := by
  intro e par cv dich I M _conn _edge
  refine arbitrary_rank par (reduction ?_ par
    (fun _ D _ h g => FullSupportConn222.connected_of_full_support D h g) ?_ ?_) I M
  · intro T _ size D
    rcases dich T D with ok | ⟨big,_⟩
    · exact ok
    · omega
  · intro T _ size D conn
    rcases dich T D with ⟨L,ord,_⟩ | ⟨_,bad⟩
    · intro x y u v xu yu xv yv
      exact ⟨L.sup x y,(ord _ _).mp (L.le_sup_left _ _),
        (ord _ _).mp (L.le_sup_right _ _),
        (ord _ _).mp (L.sup_le _ _ _ ((ord _ _).mpr xu) ((ord _ _).mpr yu)),
        (ord _ _).mp (L.sup_le _ _ _ ((ord _ _).mpr xv) ((ord _ _).mpr yv))⟩
    · exact (bad (e T size D conn)).1
  · intro T _ size D conn K ord' x y cov full
    rcases dich T D with ⟨L,ord,sd,sep⟩ | ⟨_,bad⟩
    · have lo : @GaloisConnection _ _ L.toPreorder K.toPreorder id id :=
        fun a b => (ord' a b).trans (ord a b).symm
      have hi : @GaloisConnection _ _ K.toPreorder L.toPreorder id id :=
        fun a b => (ord a b).trans (ord' a b).symm
      obtain ⟨k,F,f,hf,ne⟩ := sep x y cov.lt.ne
      obtain ⟨q,hq,nq⟩ := @pull_witness _ _ _ K L F id id id lo hi
        Function.surjective_id f hf x y x y (L.le_refl _) ((ord x y).mpr cov.le) (L.le_refl _) ne
      exact ⟨k,F,q,hq,nq,@image_semidistributive _ _ L F f hf sd⟩
    · exact cv T size D conn (bad (e T size D conn)).2 K ord' x y cov full

end OMA.R_arxiv_2502_05875_R1_H2_R2
