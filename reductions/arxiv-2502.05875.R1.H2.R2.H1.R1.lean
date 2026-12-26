import OMAReductions.R_arxiv_2502_05875_R1_H2_R2

/-!
Finite tests for extension across one simple root in extended weak order.

H1 treats a finite maximal lower bound. Passing to complements also
handles minimal upper bounds with finite complement. H2 proves the
complete profinite semidistributive assertion for positive definite
systems, allowing arbitrary rank and a separate bound on every finite
principal submatrix.

The two remaining assertions concern singular nonnegative forms and
forms with a negative direction, respectively. All set memberships to
be tested there are on finite root sets. The three exterior roots are
chosen BEFORE the enlargement, and the enlargement is chosen BEFORE
the labelling. The two exterior roots outside the upper bounds may
coincide. A partial labelling need not be globally realizable. In the
conclusion the extension must retain the lower trace and include the
specified simple root.

For sufficiency minimize the upper bounds above the lower bound and
the simple ray. H1 forces the three sets in which we need exterior
points to be infinite. Apply the test, then take an ultrafilter limit
of the finite answers. Both closure rules pass to that limit. The
argument uses just Zorn and compactness, with no countability or
effective bound on the enlargement.

The theoretical researcher developed the reduction and finite
interpolation argument. The independent researcher checked the
order of the quantifiers and formalized the finite maximum result
from our previous joint work. The chain argument is adapted from
our parent reduction.
-/

namespace OMA.R_arxiv_2502_05875_R1_H2_R2_H1_R1

open OMA.S_arxiv_2502_05875

section

variable {T : Type} {D : CoxeterMatrix T} {x y u v : Biclosed D}

private theorem chain_down (c : Set (Biclosed D)) (h : IsChain (· ≥ ·) c) :
    ∃ z, IsGLB c z ∧ ∀ x, x ∈ z.val ↔ x ∈ positiveRoots D ∧ ∀ w ∈ c, x ∈ w.val := by
  classical
  let G := {x | x ∈ positiveRoots D ∧ ∀ w ∈ c, x ∈ w.val}
  have cl : ClosedInRoots (positiveRoots D) G := by
    rintro x y ⟨_,hx⟩ ⟨_,hy⟩ a b ha hb hr
    exact ⟨hr,fun j hj => j.property.2.1 x y (hx j hj) (hy j hj) a b ha hb hr⟩
  have co : ClosedInRoots (positiveRoots D) (positiveRoots D \ G) := by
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
  refine ⟨⟨G,fun _ hx => hx.1,cl,co⟩,⟨?_,?_⟩,fun _ => Iff.rfl⟩
  · intro j hj x hx
    exact hx.2 _ hj
  · intro y hy x hx
    exact ⟨y.property.1 hx,fun j hj => (show y.val ⊆ j.val from hy hj) hx⟩

private theorem minimize (xu : x ≤ u) (yu : y ≤ u) :
    ∃ b : Biclosed D, b ≤ u ∧ x ≤ b ∧ y ≤ b ∧
      ∀ t, t ≤ b → x ≤ t → y ≤ t → b ≤ t := by
  let S : Set (Biclosed D) := {w | x ≤ w ∧ y ≤ w}
  have step (c : Set (Biclosed D)) (hc : c ⊆ S) (ht : IsChain (· ≥ ·) c)
      (z : Biclosed D) (_hz : z ∈ c) : ∃ t ∈ S, ∀ w ∈ c, t ≤ w := by
    obtain ⟨t,h,_⟩ := chain_down c ht
    exact ⟨t, ⟨h.2 (fun _ hw => (hc hw).1),h.2 (fun _ hw => (hc hw).2)⟩, h.1⟩
  obtain ⟨b, bu, hb⟩ := zorn_le_nonempty₀ (α := (Biclosed D)ᵒᵈ) S step u ⟨xu,yu⟩
  exact ⟨b,bu,hb.1.1,hb.1.2,fun _ rb xr yr => hb.2 ⟨xr,yr⟩ rb⟩

private theorem complement (x : Biclosed D) :
    ∃ y : Biclosed D, y.val=positiveRoots D \ x.val := by
  have inv : positiveRoots D \ (positiveRoots D \ x.val)=x.val :=
    Set.sdiff_sdiff_cancel_left x.property.1
  exact ⟨⟨_,Set.sdiff_subset,x.property.2.2,by rw [inv];exact x.property.2.1⟩,rfl⟩

private theorem reverse_le {a b s t : Biclosed D}
    (sa : s.val = positiveRoots D \ a.val) (tb : t.val = positiveRoots D \ b.val) :
    a ≤ b ↔ t ≤ s := by
  constructor
  · intro h q m
    rw [tb] at m
    rw [sa]
    exact ⟨m.1,fun k => m.2 (h k)⟩
  · intro h q m
    by_contra n
    have d : q ∈ t.val := tb.symm ▸ (show q ∈ positiveRoots D \ b.val from ⟨a.2.1 m,n⟩)
    have k : q ∈ s.val := h d
    rw [sa] at k
    exact k.2 m

/-- Dual use of the finite maximum assertion. -/
private theorem escape
    (peak : ∀ x u v : Biclosed D,
    x.val.Finite → x ≤ u → x ≤ v →
    (∀ z : Biclosed D, x ≤ z → z ≤ u → z ≤ v → z ≤ x) →
    ∀ y : Biclosed D, y ≤ u → y ≤ v → y ≤ x)
    (xu : x ≤ u) (yu : y ≤ u) (xv : x ≤ v) (yv : y ≤ v)
    (mu : ∀ t, t ≤ u → x ≤ t → y ≤ t → u ≤ t)
    (n : ¬ u ≤ v) : (positiveRoots D \ u.val).Infinite := by
  obtain ⟨a,ha⟩ := complement x
  obtain ⟨b,hb⟩ := complement y
  obtain ⟨c,hc⟩ := complement u
  obtain ⟨d,hd⟩ := complement v
  rw [← hc]
  intro f
  apply n
  apply (reverse_le hc hd).mpr
  refine peak c a b f ((reverse_le ha hc).mp xu) ((reverse_le hb hc).mp yu)
    ?_ d ((reverse_le ha hd).mp xv) ((reverse_le hb hd).mp yv)
  intro w cw wa wb
  obtain ⟨r,hr⟩ := complement w
  have wr : w.val = positiveRoots D \ r.val := by
    rw [hr, Set.sdiff_sdiff_cancel_left w.property.1]
  exact (reverse_le hc wr).mp
    (mu r ((reverse_le wr hc).mpr cw) ((reverse_le ha wr).mpr wa)
      ((reverse_le hb wr).mpr wb))

/-- The nonnegative simple ray suffices. No normalization theorem
or statement on the possible multiples of a root is needed. -/
private theorem common_ray (i : T) (eu : simpleRoot i ∈ u.val)
    (ev : simpleRoot i ∈ v.val) (n : ¬ v ≤ u) :
    ∃ y : Biclosed D, simpleRoot i ∈ y.val ∧ y ≤ u ∧ y ≤ v := by
  classical
  have nz : (0 : RootSpace T) ∉ positiveRoots D := by
    intro m
    obtain ⟨r,rv,ru⟩ := Set.not_subset.mp (show ¬ v.val ⊆ u.val from n)
    have h : r ∈ positiveRoots D \ u.val := ⟨v.2.1 rv,ru⟩
    have l : (0 : RootSpace T) ∈ u.val := by
      simpa using u.2.2.1 _ _ eu eu 0 0 le_rfl le_rfl (by simpa using m)
    have k : (0 : RootSpace T) ∈ positiveRoots D \ u.val := by
      simpa using u.2.2.2 _ _ h h 0 0 le_rfl le_rfl (by simpa using m)
    exact k.2 l
  let Y := {r ∈ positiveRoots D | ∀ j, i ≠ j → r j = 0}
  have yc : ClosedInRoots (positiveRoots D) Y := by
    rintro r s ⟨_,hr⟩ ⟨_,hs⟩ a b _ _ h
    refine ⟨h,fun j ij => ?_⟩
    simp [hr j ij,hs j ij]
  have cy : ClosedInRoots (positiveRoots D) (positiveRoots D \ Y) := by
    rintro r s ⟨hr,nr⟩ ⟨hs,ns⟩ a b ha hb h
    refine ⟨h,fun k => ?_⟩
    have sum (j) (ij : i ≠ j) : a * r j + b * s j = 0 := by
      simpa using k.2 j ij
    have az : a = 0 := by
      by_contra e
      apply nr
      refine ⟨hr,fun j ij => ?_⟩
      exact (mul_eq_zero.mp
        ((add_eq_zero_iff_of_nonneg (mul_nonneg ha (hr.1 j))
          (mul_nonneg hb (hs.1 j))).mp (sum j ij)).1).resolve_left e
    have bz : b = 0 := by
      by_contra e
      apply ns
      refine ⟨hs,fun j ij => ?_⟩
      exact (mul_eq_zero.mp
        ((add_eq_zero_iff_of_nonneg (mul_nonneg ha (hr.1 j))
          (mul_nonneg hb (hs.1 j))).mp (sum j ij)).2).resolve_left e
    exact nz (by simpa [az,bz] using h)
  have incl (w : Biclosed D) (ew : simpleRoot i ∈ w.val) : Y ⊆ w.val := by
    rintro r ⟨hr,k⟩
    have e : r i • simpleRoot i + (0 : ℝ) • simpleRoot i = r := by
      ext j
      by_cases h : i = j
      · subst j
        simp [simpleRoot]
      · simp [simpleRoot,h,k j h]
    rw [← e]
    exact w.2.2.1 _ _ ew ew _ _ (hr.1 _) le_rfl (by rwa [e])
  refine ⟨⟨Y,fun _ h => h.1,yc,cy⟩,⟨u.2.1 eu,?_⟩,incl u eu,incl v ev⟩
  intro j ij
  simp [simpleRoot,ij]

private theorem trace_on (w : Biclosed D) {L : Set (RootSpace T)}
    (l : L ⊆ positiveRoots D) :
    (w.val ∩ L) ⊆ L ∧ ClosedInRoots L (w.val ∩ L) ∧
      ClosedInRoots L (L \ (w.val ∩ L)) := by
  refine ⟨Set.inter_subset_right,?_,?_⟩
  · intro a b ha hb r s hr hs h
    exact ⟨w.2.2.1 a b ha.1 hb.1 r s hr hs (l h),h⟩
  · rintro a b ⟨ha,na⟩ ⟨hb,nb⟩ r s hr hs h
    refine ⟨h,fun k => ?_⟩
    exact (w.2.2.2 a b ⟨l ha,fun m => na ⟨m,ha⟩⟩
      ⟨l hb,fun m => nb ⟨m,hb⟩⟩ r s hr hs (l h)).2 k.1

open Filter

/-- Two closure rules on every finite trace suffice, even when
the traces were chosen independently. -/
private theorem patch (e : RootSpace T) (he : e ∈ positiveRoots D)
    (test : ∀ K : Set (RootSpace T), K.Finite → K ⊆ positiveRoots D → e ∈ K →
      ∃ z : Set (RootSpace T), z ⊆ K ∧ ClosedInRoots K z ∧ ClosedInRoots K (K \ z) ∧
        x.val ∩ K ⊆ z ∧ e ∈ z ∧ z ⊆ u.val ∧ z ⊆ v.val) :
    ∃ z : Biclosed D, x ≤ z ∧ e ∈ z.val ∧ z ≤ u ∧ z ≤ v := by
  classical
  let J := Finset (RootSpace T)
  let K (j : J) : Set (RootSpace T) := (insert e j : Finset _) ∩ positiveRoots D
  have fin (j : J) : (K j).Finite := (insert e j : Finset _).finite_toSet.inter_of_left _
  have mem (j : J) : e ∈ K j := ⟨Finset.mem_insert_self _ _,he⟩
  choose z sub cl co xz ez zu zv using fun j : J => test (K j) (fin j) Set.inter_subset_right (mem j)
  let L : Ultrafilter J := Ultrafilter.of atTop
  have large (a) (ha : a ∈ positiveRoots D) : ∀ᶠ j in L.toFilter, a ∈ K j := by
    have d : ∀ᶠ j in L.toFilter, ({a} : J) ⊆ j :=
      (eventually_ge_atTop ({a} : J)).filter_mono (Ultrafilter.of_le _)
    exact d.mono fun _ k => ⟨Finset.mem_insert_of_mem (k (Finset.mem_singleton_self _)),ha⟩
  let Z := {a | ∀ᶠ j in L.toFilter, a ∈ z j}
  have inside {W : Set (RootSpace T)} (h : ∀ j, z j ⊆ W) : Z ⊆ W := by
    intro a ha
    obtain ⟨j,m⟩ := (show ∀ᶠ j in L.toFilter, a ∈ z j from ha).exists
    exact h j m
  have main : ClosedInRoots (positiveRoots D) Z := by
    intro a b ha hb r s hr hs h
    change ∀ᶠ j in L.toFilter, _ at ha hb ⊢
    filter_upwards [ha,hb,large _ h] with j aj bj hj
    exact cl j _ _ aj bj r s hr hs hj
  have side : ClosedInRoots (positiveRoots D) (positiveRoots D \ Z) := by
    have out (a) (m : a ∈ positiveRoots D \ Z) :
        ∀ᶠ j in L.toFilter, a ∈ K j \ z j :=
      (large a m.1).and (Ultrafilter.eventually_not.mpr m.2)
    intro a b ha hb r s hr hs h
    refine ⟨h,Ultrafilter.eventually_not.mp ?_⟩
    filter_upwards [out a ha,out b hb,large _ h] with j aj bj hj
    exact (co j _ _ aj bj r s hr hs hj).2
  refine ⟨⟨Z,(inside zu).trans u.2.1,main,side⟩,?_,Eventually.of_forall ez,inside zu,inside zv⟩
  exact fun a ha => (large a (x.2.1 ha)).mono fun j h => xz j ⟨ha,h⟩

private theorem realize (i : T) (xu : x ≤ u) (xv : x ≤ v)
    (ex : simpleRoot i ∉ x.val) (eu : simpleRoot i ∈ u.val)
    (ev : simpleRoot i ∈ v.val) (fx : x.val.Infinite)
    (fu : (positiveRoots D \ u.val).Infinite) (fv : (positiveRoots D \ v.val).Infinite)
    (criterion : ∀ (K : Set (RootSpace T)), K.Finite → K ⊆ positiveRoots D → simpleRoot i ∈ K →
        ∀ a b c : RootSpace T, a ∈ positiveRoots D \ K → b ∈ positiveRoots D \ K →
          c ∈ positiveRoots D \ K →
        ∃ L : Set (RootSpace T), L.Finite ∧ L ⊆ positiveRoots D ∧ K ⊆ L ∧
          a ∈ L ∧ b ∈ L ∧ c ∈ L ∧
          ∀ x u v : {A : Set (RootSpace T) // A ⊆ L ∧
              ClosedInRoots L A ∧ ClosedInRoots L (L \ A)},
            x.val ⊆ u.val → x.val ⊆ v.val → a ∈ x.val → b ∉ u.val → c ∉ v.val →
              simpleRoot i ∉ x.val → simpleRoot i ∈ u.val → simpleRoot i ∈ v.val →
            ∃ z : Set (RootSpace T), z ⊆ K ∧ ClosedInRoots K z ∧ ClosedInRoots K (K \ z) ∧
              x.val ∩ K ⊆ z ∧ simpleRoot i ∈ z ∧ z ⊆ u.val ∧ z ⊆ v.val) :
    ∃ z : Biclosed D, x < z ∧ z ≤ u ∧ z ≤ v := by
  suffices ∃ z : Biclosed D, x ≤ z ∧ simpleRoot i ∈ z.val ∧ z ≤ u ∧ z ≤ v by
    obtain ⟨z,xz,ez,zu,zv⟩ := this
    exact ⟨z,lt_of_le_not_ge xz (fun zx => ex (zx ez)),zu,zv⟩
  apply patch _ (u.2.1 eu)
  intro K f k e
  obtain ⟨a,ma,na⟩ := fx.exists_notMem_finite f
  obtain ⟨b,mb,nb⟩ := fu.exists_notMem_finite f
  obtain ⟨c,mc,nc⟩ := fv.exists_notMem_finite f
  obtain ⟨L,_,l,kl,la,_,_,ok⟩ :=
    criterion K f k e a b c ⟨x.2.1 ma,na⟩ ⟨mb.1,nb⟩ ⟨mc.1,nc⟩
  obtain ⟨z,sk,cl,co,xz,ez,zu,zv⟩ := ok
    ⟨_,trace_on x l⟩ ⟨_,trace_on u l⟩ ⟨_,trace_on v l⟩
    (fun _ m => ⟨xu m.1,m.2⟩)
    (fun _ m => ⟨xv m.1,m.2⟩) ⟨ma,la⟩ (fun w => mb.2 w.1) (fun w => mc.2 w.1)
    (fun w => ex w.1) ⟨eu,kl e⟩ ⟨ev,kl e⟩
  exact ⟨z,sk,cl,co,fun _ m => xz ⟨⟨m.1,kl m.2⟩,m.2⟩,ez,
    fun _ m => (zu m).1,fun _ m => (zv m).1⟩

end

def H1 : Prop :=
  ∀ (T : Type) [Finite T] (D : CoxeterMatrix T) (x u v : Biclosed D),
    x.val.Finite → x ≤ u → x ≤ v →
    (∀ z : Biclosed D, x ≤ z → z ≤ u → z ≤ v → z ≤ x) →
    ∀ y : Biclosed D, y ≤ u → y ≤ v → y ≤ x

def H2 : Prop :=
  ∀ (T : Type) (D : CoxeterMatrix T),
    (∀ (J : Finset T) (t : ↥J → ℝ), t ≠ 0 →
      0 < ∑ i : ↥J, t i * ∑ j : ↥J, cartan D i.val j.val * t j) →
    ∃ L : CompleteLattice (Biclosed D), (∀ a b, L.le a b ↔ a.val ⊆ b.val) ∧
      @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L

def H3 : Prop :=
  ∀ (T : Type) [Finite T], 3 ≤ Nat.card T → ∀ D : CoxeterMatrix T,
      (∀ i j : T, Relation.ReflTransGen (fun a b => D a b ≠ 2) i j) →
      (∀ (J : Finset T) (t : ↥J → ℝ), 0 ≤ ∑ i : ↥J, t i * ∑ j : ↥J, cartan D i.val j.val * t j) →
      (∃ (J : Finset T) (t : ↥J → ℝ), t ≠ 0 ∧
        ∑ i : ↥J, t i * ∑ j : ↥J, cartan D i.val j.val * t j = 0) →
      ∀ (i : T) (K : Set (RootSpace T)), K.Finite → K ⊆ positiveRoots D → simpleRoot i ∈ K →
        ∀ a b c : RootSpace T, a ∈ positiveRoots D \ K → b ∈ positiveRoots D \ K →
          c ∈ positiveRoots D \ K →
        ∃ L : Set (RootSpace T), L.Finite ∧ L ⊆ positiveRoots D ∧ K ⊆ L ∧
          a ∈ L ∧ b ∈ L ∧ c ∈ L ∧
          ∀ x u v : {A : Set (RootSpace T) // A ⊆ L ∧
              ClosedInRoots L A ∧ ClosedInRoots L (L \ A)},
            x.val ⊆ u.val → x.val ⊆ v.val → a ∈ x.val → b ∉ u.val → c ∉ v.val →
              simpleRoot i ∉ x.val → simpleRoot i ∈ u.val → simpleRoot i ∈ v.val →
            ∃ z : Set (RootSpace T), z ⊆ K ∧ ClosedInRoots K z ∧ ClosedInRoots K (K \ z) ∧
              x.val ∩ K ⊆ z ∧ simpleRoot i ∈ z ∧ z ⊆ u.val ∧ z ⊆ v.val

def H4 : Prop :=
  ∀ (T : Type) [Finite T], 3 ≤ Nat.card T → ∀ D : CoxeterMatrix T,
      (∀ i j : T, Relation.ReflTransGen (fun a b => D a b ≠ 2) i j) →
      (∃ (J : Finset T) (t : ↥J → ℝ), ∑ i : ↥J, t i * ∑ j : ↥J, cartan D i.val j.val * t j < 0) →
      ∀ (i : T) (K : Set (RootSpace T)), K.Finite → K ⊆ positiveRoots D → simpleRoot i ∈ K →
        ∀ a b c : RootSpace T, a ∈ positiveRoots D \ K → b ∈ positiveRoots D \ K →
          c ∈ positiveRoots D \ K →
        ∃ L : Set (RootSpace T), L.Finite ∧ L ⊆ positiveRoots D ∧ K ⊆ L ∧
          a ∈ L ∧ b ∈ L ∧ c ∈ L ∧
          ∀ x u v : {A : Set (RootSpace T) // A ⊆ L ∧
              ClosedInRoots L A ∧ ClosedInRoots L (L \ A)},
            x.val ⊆ u.val → x.val ⊆ v.val → a ∈ x.val → b ∉ u.val → c ∉ v.val →
              simpleRoot i ∉ x.val → simpleRoot i ∈ u.val → simpleRoot i ∈ v.val →
            ∃ z : Set (RootSpace T), z ⊆ K ∧ ClosedInRoots K z ∧ ClosedInRoots K (K \ z) ∧
              x.val ∩ K ⊆ z ∧ simpleRoot i ∈ z ∧ z ⊆ u.val ∧ z ⊆ v.val

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2502_05875_R1_H2_R2.H1 := by
  intro small definite singular negative T _ size D conn i x u v xu xv ex eu ev
  by_contra no
  have maximal (z : Biclosed D) (xz : x ≤ z) (zu : z ≤ u) (zv : z ≤ v) : z ≤ x := by
    by_contra n
    exact no ⟨z,lt_of_le_not_ge xz n,zu,zv⟩
  have vu : ¬ v ≤ u := fun h => ex (maximal v xv h le_rfl ev)
  obtain ⟨y,ey,yu,yv⟩ := common_ray i eu ev vu
  by_cases pd : (∀ (J : Finset T) (t : ↥J → ℝ), t ≠ 0 →
      0 < ∑ i : ↥J, t i * ∑ j : ↥J, cartan D i.val j.val * t j)
  · obtain ⟨L,ord,_,_⟩ := definite T D pd
    have xu' := (ord _ _).mpr xu
    have xv' := (ord _ _).mpr xv
    exact ex (maximal (L.sup x y) ((ord _ _).mp (L.le_sup_left _ _))
      ((ord _ _).mp (L.sup_le _ _ _ xu' ((ord _ _).mpr yu)))
      ((ord _ _).mp (L.sup_le _ _ _ xv' ((ord _ _).mpr yv)))
      ((ord _ _).mp (L.le_sup_right _ _) ey))
  have fx : x.val.Infinite := fun f => ex (small T D x u v f xu xv maximal y yu yv ey)
  obtain ⟨r,ru,xr,yr,mr⟩ := minimize (x := x) (u := u) xu yu
  obtain ⟨s,sv,xs,ys,ms⟩ := minimize (x := x) (u := v) xv yv
  have fr := escape (small T D) xr yr xs ys mr
    (fun rs => ex (maximal _ xr ru (rs.trans sv) (yr ey)))
  have fs := escape (small T D) xs ys xr yr ms
    (fun sr => ex (maximal _ xs (sr.trans ru) sv (ys ey)))
  suffices ∃ z : Biclosed D, x < z ∧ z ≤ r ∧ z ≤ s by
    obtain ⟨z,h,j,k⟩ := this
    exact no ⟨z,h,j.trans ru,k.trans sv⟩
  apply realize i xr xs ex (yr ey) (ys ey) fx fr fs
  by_cases nonneg : (∀ (J : Finset T) (t : ↥J → ℝ), 0 ≤ ∑ i : ↥J, t i * ∑ j : ↥J, cartan D i.val j.val * t j)
  · push Not at pd
    obtain ⟨J,t,ne,le⟩ := pd
    exact singular T size D conn nonneg ⟨J,t,ne,le_antisymm le (nonneg J t)⟩ i
  · push Not at nonneg
    exact negative T size D conn nonneg i

end OMA.R_arxiv_2502_05875_R1_H2_R2_H1_R1
