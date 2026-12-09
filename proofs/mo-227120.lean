import OMAStatements.S_mo_227120
import Mathlib

theorem OMA.mem_rect {A B : Type*} [DecidableEq A] [DecidableEq B]
    (points : Finset (A × B)) (r : Finset (A × B)) (hr : r.Nonempty) (hsub : r ⊆ points)
    (a : Finset A) (b : Finset B) (hab : r = a ×ˢ b) :
    r ∈ OMA.S_mo_227120.rectangles points := by
  subst hab
  unfold OMA.S_mo_227120.rectangles
  rw [Finset.mem_filter, Finset.mem_image]
  refine ⟨⟨(a, b), ?_, rfl⟩, hr, hsub⟩
  obtain ⟨ha, hb⟩ := Finset.nonempty_product.mp hr
  rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
  constructor
  · intro x hx
    obtain ⟨y, hy⟩ := hb
    exact Finset.mem_image.mpr ⟨(x, y), hsub (Finset.mem_product.mpr ⟨hx, hy⟩), rfl⟩
  · intro y hy
    obtain ⟨x, hx⟩ := ha
    exact Finset.mem_image.mpr ⟨(x, y), hsub (Finset.mem_product.mpr ⟨hx, hy⟩), rfl⟩

theorem OMA.card_mem_sizes {A B : Type*} [DecidableEq A] [DecidableEq B]
    (points : Finset (A × B)) (partition : Bool) (family : Finset (Finset (A × B)))
    (hsub : family ⊆ OMA.S_mo_227120.rectangles points)
    (hf : OMA.S_mo_227120.feasible points partition family) :
    family.card ∈ OMA.S_mo_227120.sizes points partition :=
  Finset.mem_image.mpr ⟨family, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hf⟩, rfl⟩

theorem OMA.singletons_ok {A B : Type*} [DecidableEq A] [DecidableEq B]
    (points : Finset (A × B)) (partition : Bool) :
    points.image (fun q => ({q} : Finset (A × B))) ⊆ OMA.S_mo_227120.rectangles points ∧
    OMA.S_mo_227120.feasible points partition (points.image (fun q => ({q} : Finset (A × B)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    exact OMA.mem_rect points {q} (Finset.singleton_nonempty q)
      (Finset.singleton_subset_iff.mpr hq) {q.1} {q.2}
      (by rw [Finset.singleton_product_singleton])
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, id]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, hx⟩
      rw [Finset.mem_singleton.mp hx]
      exact hq
    · intro h
      exact ⟨{x}, ⟨x, h, rfl⟩, Finset.mem_singleton_self x⟩
  · intro _ r hr s hs hne
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hs
    refine Finset.disjoint_singleton.mpr ?_
    intro h
    exact hne (by rw [h])

theorem OMA.solution : type_of% @OMA.S_mo_227120.main := by
  intro A B _ _ points partition
  have F : (OMA.S_mo_227120.sizes points partition).Nonempty :=
    ⟨_, OMA.card_mem_sizes points partition _ (OMA.singletons_ok points partition).1
      (OMA.singletons_ok points partition).2⟩
  refine ⟨?_, ?_⟩
  · have hm := Finset.min'_mem _ F
    obtain ⟨fam, hfam, hcard⟩ := Finset.mem_image.mp hm
    obtain ⟨hp, hf⟩ := Finset.mem_filter.mp hfam
    refine ⟨fam, Finset.mem_powerset.mp hp, hf, ?_⟩
    rw [OMA.S_mo_227120.minimum, dif_pos F]
    exact hcard
  · intro family hfam hf
    have hsub : family ⊆ OMA.S_mo_227120.rectangles points := by
      intro r hr
      obtain ⟨hne, a, b, hab⟩ := hfam r hr
      have h1 : r ⊆ points := by
        rw [← hf.1]
        exact Finset.subset_biUnion_of_mem id hr
      exact OMA.mem_rect points r hne h1 a b hab
    have hc := OMA.card_mem_sizes points partition family hsub hf
    rw [OMA.S_mo_227120.minimum, dif_pos F]
    exact Finset.min'_le _ _ hc
