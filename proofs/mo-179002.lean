import OMAStatements.S_mo_179002
import Mathlib

open Filter Topology TopologicalSpace Set Function

namespace OMA.E12d

universe u

section piece
variable {X : Type u} [TopologicalSpace X]

open Classical in
noncomputable def piece (S : Set X) (x : X) : S ⊕ Unit :=
  if h : x ∈ S then Sum.inl ⟨x, h⟩ else Sum.inr ()

lemma piece_of_mem {S : Set X} {x : X} (h : x ∈ S) : piece S x = Sum.inl ⟨x, h⟩ := by
  unfold piece; rw [dif_pos h]

lemma piece_of_not_mem {S : Set X} {x : X} (h : x ∉ S) : piece S x = Sum.inr () := by
  unfold piece; rw [dif_neg h]

lemma piece_pre (S : Set X) (T : Set S) : piece S ⁻¹' (Sum.inl '' T) = Subtype.val '' T := by
  ext x
  by_cases h : x ∈ S
  · rw [mem_preimage, piece_of_mem h]
    constructor
    · rintro ⟨t, ht, hte⟩
      rw [Sum.inl.injEq] at hte
      exact ⟨t, ht, by rw [hte]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, rfl⟩
  · rw [mem_preimage, piece_of_not_mem h]
    constructor
    · rintro ⟨t, -, ht⟩
      exact absurd ht Sum.inl_ne_inr
    · rintro ⟨t, -, rfl⟩
      exact absurd t.2 h

lemma piece_inr (S : Set X) : piece S ⁻¹' {Sum.inr ()} = Sᶜ := by
  ext x
  by_cases h : x ∈ S
  · simp [piece_of_mem h, h]
  · simp [piece_of_not_mem h, h]

lemma piece_cont (S : Set X) (hS : IsClopen S) : Continuous (piece S) := by
  rw [continuous_def]
  intro U hU
  have hU' : U = Sum.inl '' (Sum.inl ⁻¹' U) ∪ Sum.inr '' (Sum.inr ⁻¹' U) := by
    ext z; rcases z with a | b
    · simp
    · simp only [mem_union, mem_image, mem_preimage]
      constructor
      · intro h; exact Or.inr ⟨b, h, by first | rfl | trivial⟩
      · rintro (⟨a, -, ha⟩ | ⟨c, hc, hcb⟩)
        · exact absurd ha Sum.inl_ne_inr
        · rwa [Subsingleton.elim b c]
  rw [hU', preimage_union, piece_pre]
  refine IsOpen.union (hS.isOpen.isOpenMap_subtype_val _ (hU.preimage continuous_inl)) ?_
  by_cases h : () ∈ (Sum.inr ⁻¹' U : Set Unit)
  · have : Sum.inr '' (Sum.inr ⁻¹' U) = ({Sum.inr ()} : Set (S ⊕ Unit)) := by
      ext z; constructor
      · rintro ⟨⟨⟩, -, rfl⟩; rfl
      · rintro rfl; exact ⟨(), h, rfl⟩
    rw [this, piece_inr]; exact hS.isClosed.isOpen_compl
  · have : Sum.inr '' (Sum.inr ⁻¹' U) = (∅ : Set (S ⊕ Unit)) := by
      ext z; constructor
      · rintro ⟨⟨⟩, hu, rfl⟩; exact absurd hu h
      · intro h; exact h.elim
    rw [this, preimage_empty]; exact isOpen_empty

end piece

lemma inl_clopen {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {T : Set α}
    (hT : IsClopen T) : IsClopen (Sum.inl '' T : Set (α ⊕ β)) :=
  ⟨IsClosedEmbedding.inl.isClosedMap _ hT.isClosed, isOpenMap_inl _ hT.isOpen⟩

lemma inr_clopen {α : Type*} [TopologicalSpace α] :
    IsClopen ({Sum.inr ()} : Set (α ⊕ Unit)) := by
  have : ({Sum.inr ()} : Set (α ⊕ Unit)) = range Sum.inr := by
    ext z; constructor
    · rintro rfl; exact ⟨(), rfl⟩
    · rintro ⟨⟨⟩, rfl⟩; rfl
  rw [this]; exact ⟨isClosed_range_inr, isOpen_range_inr⟩

lemma sum_metrizable (α β : Type*) [TopologicalSpace α] [TopologicalSpace β]
    [MetrizableSpace α] [MetrizableSpace β] : MetrizableSpace (α ⊕ β) := by
  letI := metrizableSpaceMetric α
  letI := metrizableSpaceMetric β
  letI : MetricSpace (α ⊕ β) := Metric.metricSpaceSum
  infer_instance


theorem glue {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X] [MetrizableSpace X]
    (hB : IsTopologicalBasis {s : Set X | IsClopen s})
    (O : ℕ → Set X) (hOc : ∀ n, IsClopen (O n)) (hOk : ∀ n, IsCompact (O n))
    (hOd : Pairwise (Disjoint on O)) (hOl : LocallyFinite O) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (e : X → Y) (p : Y),
      IsEmbedding e ∧ (range e)ᶜ = {p} ∧ LocallyCompactSpace Y ∧ MetrizableSpace Y ∧
      IsTopologicalBasis {s : Set Y | IsClopen s} ∧
      ∀ U ∈ 𝓝 p, ∃ N : ℕ, ∀ m, N ≤ m → e '' O m ⊆ U := by
  classical
  have hW : IsClopen (⋃ n, O n) :=
    ⟨hOl.isClosed_iUnion (fun n => (hOc n).isClosed), isOpen_iUnion (fun n => (hOc n).isOpen)⟩
  set W := ⋃ n, O n with hWdef
  have hWc : IsClopen Wᶜ := hW.compl
  haveI : ∀ n, CompactSpace (O n) := fun n => isCompact_iff_compactSpace.mp (hOk n)
  haveI : MetrizableSpace (↥Wᶜ ⊕ Unit) := sum_metrizable _ _
  haveI : ∀ n, MetrizableSpace (↥(O n) ⊕ Unit) := fun n => sum_metrizable _ _
  let E : X → (↥Wᶜ ⊕ Unit) × ((n : ℕ) → (↥(O n) ⊕ Unit)) :=
    fun x => (piece Wᶜ x, fun n => piece (O n) x)
  let p₀ : (↥Wᶜ ⊕ Unit) × ((n : ℕ) → (↥(O n) ⊕ Unit)) := (Sum.inr (), fun _ => Sum.inr ())
  have hEc : Continuous E :=
    (piece_cont _ hWc).prodMk (continuous_pi fun n => piece_cont _ (hOc n))
  have hmemW : ∀ x, x ∈ W ↔ ∃ n, x ∈ O n := fun x => mem_iUnion
  have hOW : ∀ n x, x ∈ O n → x ∈ W := fun n x hx => (hmemW x).2 ⟨n, hx⟩
  -- ψ m x for x ∈ O n, m ≠ n
  have hψ : ∀ n m x, x ∈ O n → m ≠ n → piece (O m) x = Sum.inr () := by
    intro n m x hx hmn
    exact piece_of_not_mem (fun hm => (hOd hmn).le_bot ⟨hm, hx⟩)
  have hθW : ∀ x, x ∈ W → piece Wᶜ x = Sum.inr () := fun x hx =>
    piece_of_not_mem (fun h => h hx)
  have hEp : ∀ x, E x ≠ p₀ := by
    intro x h
    have h1 : piece Wᶜ x = Sum.inr () := congrArg Prod.fst h
    have hxW : x ∈ W := by
      by_contra hx
      rw [piece_of_mem (show x ∈ Wᶜ from hx)] at h1
      exact Sum.inl_ne_inr h1
    obtain ⟨n, hn⟩ := (hmemW x).1 hxW
    have h2 : piece (O n) x = Sum.inr () := congrFun (congrArg Prod.snd h) n
    rw [piece_of_mem hn] at h2
    exact Sum.inl_ne_inr h2
  have hEinj : Injective E := by
    intro x y h
    by_cases hx : x ∈ W
    · obtain ⟨n, hn⟩ := (hmemW x).1 hx
      have h2 : piece (O n) x = piece (O n) y := congrFun (congrArg Prod.snd h) n
      rw [piece_of_mem hn] at h2
      by_cases hy : y ∈ O n
      · rw [piece_of_mem hy, Sum.inl.injEq] at h2
        exact congrArg Subtype.val h2
      · rw [piece_of_not_mem hy] at h2; exact absurd h2 Sum.inl_ne_inr
    · have h2 : piece Wᶜ x = piece Wᶜ y := congrArg Prod.fst h
      rw [piece_of_mem (show x ∈ Wᶜ from hx)] at h2
      by_cases hy : y ∈ Wᶜ
      · rw [piece_of_mem hy, Sum.inl.injEq] at h2
        exact congrArg Subtype.val h2
      · rw [piece_of_not_mem hy] at h2; exact absurd h2 Sum.inl_ne_inr
  -- local sets around E x
  have hloc : ∀ x, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ V : Set ((↥Wᶜ ⊕ Unit) × ((n : ℕ) → (↥(O n) ⊕ Unit))),
        IsClopen V ∧ E x ∈ V ∧ E ⁻¹' V ⊆ U ∧ p₀ ∉ V := by
    intro x U hU hxU
    by_cases hx : x ∈ W
    · obtain ⟨n, hn⟩ := (hmemW x).1 hx
      obtain ⟨C, hC, hxC, hCU⟩ := hB.isOpen_iff.mp (hU.inter (hOc n).isOpen) x ⟨hxU, hn⟩
      refine ⟨(fun z => z.2 n) ⁻¹' (Sum.inl '' (Subtype.val ⁻¹' C : Set ↥(O n))), ?_, ?_, ?_, ?_⟩
      · exact (inl_clopen (hC.preimage continuous_subtype_val)).preimage
          ((continuous_apply n).comp continuous_snd)
      · change piece (O n) x ∈ (Sum.inl '' (Subtype.val ⁻¹' C : Set ↥(O n)) : Set (↥(O n) ⊕ Unit))
        rw [piece_of_mem hn]; exact ⟨⟨x, hn⟩, hxC, rfl⟩
      · intro y hy
        have : y ∈ piece (O n) ⁻¹' (Sum.inl '' (Subtype.val ⁻¹' C : Set ↥(O n))) := hy
        rw [piece_pre] at this
        obtain ⟨t, ht, rfl⟩ := this
        exact (hCU ht).1
      · rintro ⟨t, -, ht⟩
        exact Sum.inl_ne_inr ht
    · obtain ⟨C, hC, hxC, hCU⟩ := hB.isOpen_iff.mp (hU.inter hWc.isOpen) x ⟨hxU, hx⟩
      refine ⟨(fun z => z.1) ⁻¹' (Sum.inl '' (Subtype.val ⁻¹' C : Set ↥Wᶜ)), ?_, ?_, ?_, ?_⟩
      · exact (inl_clopen (hC.preimage continuous_subtype_val)).preimage continuous_fst
      · change piece Wᶜ x ∈ (Sum.inl '' (Subtype.val ⁻¹' C : Set ↥Wᶜ) : Set (↥Wᶜ ⊕ Unit))
        rw [piece_of_mem (show x ∈ Wᶜ from hx)]; exact ⟨⟨x, hx⟩, hxC, rfl⟩
      · intro y hy
        have : y ∈ piece Wᶜ ⁻¹' (Sum.inl '' (Subtype.val ⁻¹' C : Set ↥Wᶜ)) := hy
        rw [piece_pre] at this
        obtain ⟨t, ht, rfl⟩ := this
        exact (hCU ht).1
      · rintro ⟨t, -, ht⟩
        exact Sum.inl_ne_inr ht
  have hEemb : IsEmbedding E := by
    refine ⟨?_, hEinj⟩
    rw [isInducing_iff_nhds]
    intro x
    refine le_antisymm (hEc.tendsto x).le_comap ?_
    intro U hU
    obtain ⟨U', hU'U, hU'o, hxU'⟩ := mem_nhds_iff.mp hU
    obtain ⟨V, hV, hxV, hVU, -⟩ := hloc x U' hU'o hxU'
    exact ⟨V, hV.isOpen.mem_nhds hxV, hVU.trans hU'U⟩
  -- neighbourhoods of p₀
  have hnp : ∀ U ∈ 𝓝 p₀, ∃ N : ℕ, ∀ z : (↥Wᶜ ⊕ Unit) × ((n : ℕ) → (↥(O n) ⊕ Unit)),
      z.1 = Sum.inr () → (∀ m < N, z.2 m = Sum.inr ()) → z ∈ U := by
    intro U hU
    rw [nhds_prod_eq] at hU
    obtain ⟨u, hu, v, hv, huv⟩ := mem_prod_iff.mp hU
    rw [nhds_pi, Filter.mem_pi] at hv
    obtain ⟨I, hI, t, ht, hItv⟩ := hv
    obtain ⟨N, hN⟩ := hI.bddAbove
    refine ⟨N + 1, fun z hz1 hz2 => huv ⟨?_, hItv ?_⟩⟩
    · rw [hz1]; exact mem_of_mem_nhds hu
    · intro i hi
      have : i < N + 1 := Nat.lt_succ_of_le (hN hi)
      rw [hz2 i this]; exact mem_of_mem_nhds (ht i)
  let Ys : Set ((↥Wᶜ ⊕ Unit) × ((n : ℕ) → (↥(O n) ⊕ Unit))) := insert p₀ (range E)
  let e : X → Ys := fun x => ⟨E x, Or.inr ⟨x, rfl⟩⟩
  let p : Ys := ⟨p₀, Or.inl rfl⟩
  have heemb : IsEmbedding e := hEemb.codRestrict Ys (fun x => Or.inr ⟨x, rfl⟩)
  have hrem : (range e)ᶜ = {p} := by
    ext ⟨z, hz⟩
    simp only [mem_compl_iff, mem_range, mem_singleton_iff, not_exists]
    constructor
    · intro h
      rcases hz with hz | ⟨x, rfl⟩
      · exact Subtype.ext hz
      · exact absurd rfl (h x)
    · intro h x hx
      have : E x = p₀ := congrArg Subtype.val (hx.trans h)
      exact hEp x this
  have hpY : ∀ y : Ys, y = p ∨ ∃ x, y = e x := by
    rintro ⟨z, hz⟩
    rcases hz with hz | ⟨x, rfl⟩
    · exact Or.inl (Subtype.ext hz)
    · exact Or.inr ⟨x, rfl⟩
  refine ⟨Ys, inferInstance, e, p, heemb, hrem, ?_, inferInstance, ?_, ?_⟩
  · -- locally compact
    haveI : WeaklyLocallyCompactSpace Ys := by
      haveI : CompactSpace ((n : ℕ) → (↥(O n) ⊕ Unit)) := inferInstance
      let K : Set Ys := {y : Ys | y.1.1 = Sum.inr ()}
      have hKo : IsOpen K := inr_clopen.isOpen.preimage (continuous_fst.comp continuous_subtype_val)
      let Q : Set ((↥Wᶜ ⊕ Unit) × ((n : ℕ) → (↥(O n) ⊕ Unit))) :=
        {z | z.1 = Sum.inr ()} ∩ ⋂ m, ⋂ n, {z | m = n ∨ z.2 m = Sum.inr () ∨ z.2 n = Sum.inr ()}
      have hQc : IsClosed Q := by
        refine (inr_clopen.isClosed.preimage continuous_fst).inter
          (isClosed_iInter fun m => isClosed_iInter fun n => ?_)
        have hcm : Continuous (fun z : (↥Wᶜ ⊕ Unit) × ((n : ℕ) → (↥(O n) ⊕ Unit)) => z.2 m) :=
          (continuous_apply m).comp continuous_snd
        have h1 : IsClosed {z : (↥Wᶜ ⊕ Unit) × ((n : ℕ) → (↥(O n) ⊕ Unit)) | z.2 m = Sum.inr ()} :=
          inr_clopen.isClosed.preimage hcm
        have hcn : Continuous (fun z : (↥Wᶜ ⊕ Unit) × ((n : ℕ) → (↥(O n) ⊕ Unit)) => z.2 n) :=
          (continuous_apply n).comp continuous_snd
        have h2 : IsClosed {z : (↥Wᶜ ⊕ Unit) × ((n : ℕ) → (↥(O n) ⊕ Unit)) | z.2 n = Sum.inr ()} :=
          inr_clopen.isClosed.preimage hcn
        exact isClosed_const.union (h1.union h2)
      have hQk : IsCompact Q :=
        (isCompact_singleton.prod isCompact_univ).of_isClosed_subset hQc
          (fun z hz => ⟨hz.1, trivial⟩)
      have hKQ : Subtype.val '' K = Q := by
        ext z
        constructor
        · rintro ⟨⟨z, hz⟩, hzK, rfl⟩
          refine ⟨hzK, ?_⟩
          simp only [mem_iInter]
          intro m n
          rcases hz with rfl | ⟨x, rfl⟩
          · exact Or.inr (Or.inl rfl)
          · have hxW : x ∈ W := by
              by_contra hxW
              have : piece Wᶜ x = Sum.inr () := hzK
              rw [piece_of_mem (show x ∈ Wᶜ from hxW)] at this
              exact Sum.inl_ne_inr this
            obtain ⟨k, hk⟩ := (hmemW x).1 hxW
            by_cases hmn : m = n
            · exact Or.inl hmn
            · right
              by_cases hmk : m = k
              · subst hmk
                exact Or.inr (hψ m n x hk (Ne.symm hmn))
              · exact Or.inl (hψ k m x hk hmk)
        · rintro ⟨hz1, hz2⟩
          simp only [mem_iInter] at hz2
          by_cases hall : ∀ n, z.2 n = Sum.inr ()
          · refine ⟨p, rfl, ?_⟩
            show p₀ = z
            exact Prod.ext hz1.symm (funext fun n => (hall n).symm)
          · push Not at hall
            obtain ⟨n, hn⟩ := hall
            obtain ⟨w, hw⟩ : ∃ w, z.2 n = Sum.inl w := by
              rcases h : z.2 n with w | ⟨⟩
              · exact ⟨w, rfl⟩
              · exact absurd h hn
            have hEw : E w.1 = z := by
              refine Prod.ext ?_ (funext fun m => ?_)
              · rw [hz1]; exact hθW w.1 (hOW n w.1 w.2)
              · by_cases hmn : m = n
                · subst hmn
                  show piece (O m) w.1 = z.2 m
                  rw [hw, piece_of_mem w.2]
                · show piece (O m) w.1 = z.2 m
                  rw [hψ n m w.1 w.2 hmn]
                  rcases hz2 m n with h | h | h
                  · exact absurd h hmn
                  · exact h.symm
                  · exact absurd h hn
            refine ⟨e w.1, ?_, hEw⟩
            show (E w.1).1 = Sum.inr ()
            rw [hEw]; exact hz1
      refine ⟨fun y => ?_⟩
      by_cases hy : y.1.1 = Sum.inr ()
      · refine ⟨K, ?_, hKo.mem_nhds hy⟩
        rw [Subtype.isCompact_iff, hKQ]; exact hQk
      · rcases hpY y with rfl | ⟨x, rfl⟩
        · exact absurd rfl hy
        · have hx : x ∈ Wᶜ := by
            intro hxW
            exact hy (hθW x hxW)
          obtain ⟨Kx, hKxn, hKxs, hKxc⟩ := local_compact_nhds (hWc.isOpen.mem_nhds hx)
          have hR : {y : Ys | y.1.1 ∈ range Sum.inl} ⊆ range e := by
            intro y hy'
            rcases hpY y with rfl | ⟨x', rfl⟩
            · obtain ⟨a, ha⟩ := hy'
              exact absurd ha Sum.inl_ne_inr
            · exact ⟨x', rfl⟩
          have hRo : IsOpen {y : Ys | y.1.1 ∈ range Sum.inl} :=
            isOpen_range_inl.preimage (continuous_fst.comp continuous_subtype_val)
          have hxR : e x ∈ {y : Ys | y.1.1 ∈ range Sum.inl} := by
            show piece Wᶜ x ∈ range Sum.inl
            rw [piece_of_mem hx]; exact ⟨_, rfl⟩
          have hmap := heemb.map_nhds_of_mem x (mem_of_superset (hRo.mem_nhds hxR) hR)
          refine ⟨e '' Kx, hKxc.image heemb.continuous, ?_⟩
          rw [← hmap]
          exact image_mem_map hKxn
    infer_instance
  · -- clopen basis
    refine isTopologicalBasis_of_isOpen_of_nhds (fun u hu => hu.isOpen) ?_
    intro y U hyU hU
    rcases hpY y with rfl | ⟨x, rfl⟩
    · obtain ⟨U', hU'o, rfl⟩ := isOpen_induced_iff.mp hU
      obtain ⟨N, hN⟩ := hnp U' (hU'o.mem_nhds hyU)
      refine ⟨{y : Ys | y.1.1 = Sum.inr () ∧ ∀ m ∈ Finset.range N, y.1.2 m = Sum.inr ()}, ?_, ?_, ?_⟩
      · show IsClopen _
        have h1 : IsClopen {y : Ys | y.1.1 = Sum.inr ()} :=
          inr_clopen.preimage (continuous_fst.comp continuous_subtype_val)
        have h2 : IsClopen (⋂ m ∈ Finset.range N, {y : Ys | y.1.2 m = Sum.inr ()}) :=
          isClopen_biInter_finset (fun m _ => inr_clopen.preimage
            ((continuous_apply m).comp (continuous_snd.comp continuous_subtype_val)))
        convert h1.inter h2 using 1
        ext y; simp
      · exact ⟨rfl, fun m _ => rfl⟩
      · rintro y ⟨hy1, hy2⟩
        exact hN y.1 hy1 (fun m hm => hy2 m (Finset.mem_range.mpr hm))
    · obtain ⟨V, hV, hxV, hVU, hpV⟩ := hloc x (e ⁻¹' U) (hU.preimage heemb.continuous) hyU
      refine ⟨Subtype.val ⁻¹' V, hV.preimage continuous_subtype_val, hxV, ?_⟩
      intro y hy
      rcases hpY y with rfl | ⟨x', rfl⟩
      · exact absurd hy hpV
      · exact hVU hy
  · -- neighbourhoods of p
    intro U hU
    rw [nhds_subtype, mem_comap] at hU
    obtain ⟨U', hU', hU'U⟩ := hU
    obtain ⟨N, hN⟩ := hnp U' hU'
    refine ⟨N, fun m hm => ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    apply hU'U
    apply hN (E x)
    · exact hθW x (hOW m x hx)
    · intro k hk
      exact hψ m k x hx (by omega)


theorem build_O {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X] [MetrizableSpace X]
    (hB : IsTopologicalBasis {s : Set X | IsClopen s}) (D : Set X)
    (hD : ∀ x, ¬ AccPt x (𝓟 D)) (d : ℕ → X) (hdi : Injective d) (hdr : range d = D) :
    ∃ O : ℕ → Set X, (∀ n, IsClopen (O n)) ∧ (∀ n, IsCompact (O n)) ∧ (∀ n, d n ∈ O n) ∧
      Pairwise (Disjoint on O) ∧ LocallyFinite O := by
  classical
  have hN : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U ∩ D, y = x := by
    intro x
    have := hD x
    rw [accPt_iff_nhds] at this
    push Not at this
    obtain ⟨U, hU, hU2⟩ := this
    obtain ⟨U', hU'U, hU'o, hxU'⟩ := mem_nhds_iff.mp hU
    exact ⟨U', hU'o, hxU', fun y hy => hU2 y ⟨hU'U hy.1, hy.2⟩⟩
  have hDc : IsClosed D := by
    rw [isClosed_iff_clusterPt]
    intro x hx
    by_contra hxD
    apply hD x
    rw [accPt_principal_iff_clusterPt]
    have : D \ {x} = D := by
      ext y; simp only [mem_diff, mem_singleton_iff, and_iff_left_iff_imp]
      rintro hy rfl; exact hxD hy
    rw [this]; exact hx
  choose N hNo hNx hND using hN
  let u : Option ℕ → Set X := fun i => Option.elim i Dᶜ (fun n => N (d n))
  have uo : ∀ i, IsOpen (u i) := by
    intro i; cases i with
    | none => exact hDc.isOpen_compl
    | some n => exact hNo (d n)
  have uc : ⋃ i, u i = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.mpr ?_
    by_cases hx : x ∈ D
    · rw [← hdr] at hx
      obtain ⟨n, rfl⟩ := hx
      exact ⟨some n, hNx (d n)⟩
    · exact ⟨none, hx⟩
  letI := metrizableSpaceMetric X
  obtain ⟨v, hvo, hvc, hvl, hvu⟩ := precise_refinement u uo uc
  have hdD : ∀ n, d n ∈ D := fun n => hdr ▸ mem_range_self n
  have hNd : ∀ m n, d n ∈ N (d m) → n = m := by
    intro m n h
    exact hdi (hND (d m) (d n) ⟨h, hdD n⟩)
  have hdv : ∀ n, d n ∈ v (some n) := by
    intro n
    have : d n ∈ ⋃ i, v i := by rw [hvc]; exact mem_univ _
    obtain ⟨i, hi⟩ := mem_iUnion.mp this
    cases i with
    | none => exact absurd (hdD n) (hvu none hi)
    | some m =>
      have := hNd m n (hvu (some m) hi)
      subst this; exact hi
  have hK : ∀ n, ∃ C : Set X, IsClopen C ∧ IsCompact C ∧ d n ∈ C ∧ C ⊆ v (some n) := by
    intro n
    obtain ⟨K, hKn, hKs, hKc⟩ := local_compact_nhds ((hvo _).mem_nhds (hdv n))
    obtain ⟨C, hC, hdC, hCK⟩ := hB.isOpen_iff.mp isOpen_interior (d n)
      (mem_interior_iff_mem_nhds.mpr hKn)
    exact ⟨C, hC, hKc.of_isClosed_subset hC.isClosed (hCK.trans interior_subset), hdC,
      (hCK.trans interior_subset).trans hKs⟩
  choose C hCc hCk hdC hCv using hK
  have hCN : ∀ n, C n ⊆ N (d n) := fun n => (hCv n).trans (hvu (some n))
  refine ⟨fun n => C n \ ⋃ m ∈ Finset.range n, C m, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (hCc n).diff (isClopen_biUnion_finset fun m _ => hCc m)
  · intro n
    exact (hCk n).of_isClosed_subset
      ((hCc n).diff (isClopen_biUnion_finset fun m _ => hCc m)).isClosed sdiff_subset
  · intro n
    refine ⟨hdC n, ?_⟩
    simp only [mem_iUnion, Finset.mem_range, not_exists]
    intro m hm hdm
    have := hNd m n (hCN m hdm)
    omega
  · intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro x hxm hxn
    rcases lt_or_gt_of_ne hmn with h | h
    · exact hxn.2 (mem_biUnion (Finset.mem_range.mpr h) hxm.1)
    · exact hxm.2 (mem_biUnion (Finset.mem_range.mpr h) hxn.1)
  · have hl : LocallyFinite (fun n => v (some n)) := hvl.comp_injective (Option.some_injective _)
    exact hl.subset (fun n => sdiff_subset.trans (hCv n))

end OMA.E12d

open OMA.E12d in
theorem OMA.solution : type_of% @OMA.S_mo_179002.main := by
  intro X _ _ _ hB A B hAi hAc hBi hBc hA hB'
  classical
  set D := A ∪ B with hDdef
  have hD : ∀ x, ¬ AccPt x (𝓟 D) := by
    intro x hx
    have h1 := hA x
    have h2 := hB' x
    rw [accPt_iff_nhds] at h1 h2 hx
    push Not at h1 h2
    obtain ⟨U1, hU1, hU1'⟩ := h1
    obtain ⟨U2, hU2, hU2'⟩ := h2
    obtain ⟨y, ⟨⟨hy1, hy2⟩, hyD⟩, hyx⟩ := hx (U1 ∩ U2) (inter_mem hU1 hU2)
    rcases hyD with hyA | hyB
    · exact hyx (hU1' y ⟨hy1, hyA⟩)
    · exact hyx (hU2' y ⟨hy2, hyB⟩)
  obtain ⟨hden⟩ := Set.countable_infinite_iff_nonempty_denumerable.mp
    ⟨hAc.union hBc, hAi.mono subset_union_left⟩
  let d : ℕ → X := fun n => ((Denumerable.eqv D).symm n).1
  have hdi : Injective d := Subtype.val_injective.comp (Denumerable.eqv D).symm.injective
  have hdr : range d = D := by
    ext x; constructor
    · rintro ⟨n, rfl⟩; exact ((Denumerable.eqv D).symm n).2
    · intro hx
      refine ⟨Denumerable.eqv D ⟨x, hx⟩, ?_⟩
      simp [d]
  obtain ⟨O, hOc, hOk, hdO, hOd, hOl⟩ := build_O hB D hD d hdi hdr
  obtain ⟨Y, tY, e, p, he, hrem, hLC, hM, hBY, hp⟩ := glue hB O hOc hOk hOd hOl
  haveI := hM
  have hpe : p ∉ range e := by
    have : p ∈ (range e)ᶜ := by rw [hrem]; exact mem_singleton p
    exact this
  have hacc : ∀ S ⊆ D, S.Infinite → AccPt p (𝓟 (e '' S)) := by
    intro S hSD hSi
    rw [accPt_iff_nhds]
    intro U hU
    obtain ⟨N, hN⟩ := hp U hU
    obtain ⟨a, haS, haN⟩ := hSi.exists_notMem_finset ((Finset.range N).image d)
    have haD : a ∈ D := hSD haS
    rw [← hdr] at haD
    obtain ⟨m, rfl⟩ := haD
    have hm : N ≤ m := by
      by_contra hm
      exact haN (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), rfl⟩)
    refine ⟨e (d m), ⟨hN m hm ⟨d m, hdO m, rfl⟩, ⟨d m, haS, rfl⟩⟩, ?_⟩
    intro h
    exact hpe ⟨d m, h⟩
  refine ⟨Y, tY, e, he, ?_, ?_, ?_, hLC, hM, hBY, ?_⟩
  · rw [hrem]; exact countable_singleton p
  · rw [hrem]; exact singleton_nonempty p
  · rw [hrem]
    intro y hy
    rw [accPt_iff_nhds] at hy
    by_cases hyp : y = p
    · obtain ⟨z, ⟨-, hz⟩, hzy⟩ := hy univ univ_mem
      exact hzy (hz.trans hyp.symm)
    · obtain ⟨z, ⟨hz1, hz2⟩, -⟩ := hy {p}ᶜ (isOpen_compl_singleton.mem_nhds hyp)
      exact hz1 hz2
  · rw [hrem]
    intro y hy
    rw [mem_singleton_iff] at hy
    subst hy
    exact ⟨hacc A subset_union_left hAi, hacc B subset_union_right hBi⟩
