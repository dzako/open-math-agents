import OMAStatements.S_mo_334100

open OMA.S_mo_334100 Set Topology Filter Metric

namespace BranchSigns

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {f : X → Y} {s : X → ℤ}

theorem op (h : Balance f s) : IsOpenMap f := by
  intro U hu
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨V, _, _, hv, W, hw, hfx, hb⟩ := h.2 x U (hu.mem_nhds hx)
  refine mem_of_superset (hw.mem_nhds hfx) fun y hy => ?_
  obtain ⟨S, hs, he⟩ := hb y hy
  have hn : S.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at he
    rcases h.1 x with h | h <;> omega
  obtain ⟨a, ha⟩ := hn
  exact ⟨a, hv ((hs a).mp ha).1, ((hs a).mp ha).2⟩

theorem sign (hc : Continuous f) (h : Balance f s) : ContinuousOn s (regular f) := by
  rintro x ⟨U, hu, hi⟩
  obtain ⟨V, hv, hx, vu, W, hw, hfx, hb⟩ := h.2 x U hu
  have he : s =ᶠ[𝓝 x] fun _ => s x := by
    filter_upwards [hv.mem_nhds hx, hc.continuousAt.preimage_mem_nhds (hw.mem_nhds hfx)]
      with a ha hfa
    obtain ⟨S, hs, he⟩ := hb _ hfa
    have eq : S = {a} := by
      ext z
      rw [hs, Finset.mem_singleton]
      exact ⟨fun hz => hi (vu hz.1) (vu ha) hz.2, fun e => e.symm ▸ ⟨ha, rfl⟩⟩
    simpa [eq] using he
  exact (continuousAt_const.congr_of_eventuallyEq he).continuousWithinAt

def doubles (f : X → Y) (V : Set X) (r : ℝ) : Set Y :=
  {y | ∃ a ∈ V, ∃ b ∈ V, f a = y ∧ f b = y ∧ a ≠ b ∧ dist a b < r}

theorem open_doubles (ho : IsOpenMap f) {V : Set X} (hv : IsOpen V) (r : ℝ) :
    IsOpen (doubles f V r) := by
  let S : Set (X × X) := V ×ˢ V ∩ {z | z.1 ≠ z.2} ∩ {z | dist z.1 z.2 < r}
  have hs : IsOpen S := ((hv.prod hv).inter (isOpen_ne_fun continuous_fst continuous_snd)).inter
    (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const)
  have he : doubles f V r = (fun y => (y, y)) ⁻¹' (Prod.map f f '' S) := by
    ext y
    constructor
    · rintro ⟨a, ha, b, hb, ea, eb, ne, lt⟩
      exact ⟨(a, b), ⟨⟨⟨ha, hb⟩, ne⟩, lt⟩, Prod.ext ea eb⟩
    · rintro ⟨⟨a, b⟩, ⟨⟨⟨ha, hb⟩, ne⟩, lt⟩, he⟩
      exact ⟨a, ha, b, hb, congrArg Prod.fst he, congrArg Prod.snd he, ne, lt⟩
  rw [he]
  exact ((ho.prodMap ho) S hs).preimage (continuous_id.prodMk continuous_id)

theorem dense_sep [BaireSpace Y] (ho : IsOpenMap f)
    {V : Set X} {W : Set Y} (hv : IsOpen V) (hw : IsOpen W)
    (hf : ∀ y ∈ W, ∃ S : Finset X, ∀ a, a ∈ V → f a = y → a ∈ S) :
    Dense (⋃ n : ℕ, interior (W ∩ doubles f V (1 / (n + 1 : ℝ)))ᶜ) := by
  refine dense_iUnion_interior_of_closed (fun n =>
    (hw.inter (open_doubles ho hv _)).isClosed_compl) (eq_univ_of_forall fun y => ?_)
  by_cases hy : y ∈ W
  · obtain ⟨S, hs⟩ := hf y hy
    have h : ∀ᶠ n : ℕ in atTop, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 1 / (n + 1 : ℝ) < dist a b := by
      apply (eventually_all_finset _).mpr
      intro a _
      apply (eventually_all_finset _).mpr
      intro b _
      by_cases he : a = b
      · simp [he]
      exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
        (gt_mem_nhds (dist_pos.mpr he))).mono (fun _ hl _ => hl)
    obtain ⟨n, hn⟩ := h.exists
    refine mem_iUnion.mpr ⟨n, ?_⟩
    rintro ⟨_, a, ha, b, hb, ea, eb, ne, lt⟩
    exact (hn a (hs a ha ea) b (hs b hb eb) ne).asymm lt
  · exact mem_iUnion.mpr ⟨0, fun h => hy h.1⟩

theorem separated (hc : Continuous f) {V : Set X} {W : Set Y} (hv : IsOpen V) (hw : IsOpen W)
    {r : ℝ} (hr : 0 < r) {y : Y} (hy : y ∈ W)
    (hi : y ∈ interior (W ∩ doubles f V r)ᶜ) {a : X} (ha : a ∈ V) (ea : f a = y) :
    a ∈ regular f := by
  subst y
  let L := W ∩ interior (W ∩ doubles f V r)ᶜ
  have hl : L ∈ 𝓝 (f a) := by
    exact inter_mem (hw.mem_nhds hy) (isOpen_interior.mem_nhds hi)
  have hp := hc.continuousAt.preimage_mem_nhds hl
  have hb : ball a (r / 2) ∈ 𝓝 a := ball_mem_nhds _ (by positivity)
  refine ⟨_, inter_mem (inter_mem (hv.mem_nhds ha) hp) hb, ?_⟩
  rintro b ⟨⟨hvb, hw, hbi⟩, hba⟩ c ⟨⟨hvc, _⟩, hca⟩ he
  by_contra hn
  apply interior_subset hbi
  refine ⟨hw, b, hvb, c, hvc, rfl, he.symm, hn, ?_⟩
  rw [mem_ball] at hba hca
  linarith [dist_triangle_right b c a]

theorem one [BaireSpace Y] (hc : Continuous f) (h : Balance f s)
    (x : X) (U : Set X) (hu : U ∈ 𝓝 x) (hU : IsPreconnected (U ∩ regular f)) :
    ∃ V ∈ 𝓝 x, IsOpen V ∧ InjOn f V := by
  obtain ⟨V, hv, hx, vu, W, hw, hfx, hb⟩ := h.2 x U hu
  have hd := dense_sep (op h) hv hw (fun y hy => by
    obtain ⟨S, hs, _⟩ := hb y hy
    exact ⟨S, fun a ha ea => (hs a).mpr ⟨ha, ea⟩⟩)
  have hcU := (sign hc h).mono (inter_subset_right (s := U))
  refine ⟨V ∩ f ⁻¹' W, (hv.inter (hw.preimage hc)).mem_nhds ⟨hx, hfx⟩,
    hv.inter (hw.preimage hc), ?_⟩
  rintro a ⟨ha, hfa⟩ b ⟨hbv, _⟩ he
  by_contra hn
  let r := dist a b + 1
  have haW : f a ∈ W ∩ doubles f V r :=
    ⟨hfa, a, ha, b, hbv, rfl, he.symm, hn, by unfold r; linarith⟩
  obtain ⟨y, hsep, ⟨hy, u, hu, v, hvv, eu, ev, hne, _⟩⟩ :=
    hd.exists_mem_open (hw.inter (open_doubles (op h) hv r))
      ⟨f a, haW⟩
  obtain ⟨n, hi⟩ := mem_iUnion.mp hsep
  have hp : 0 < 1 / (n + 1 : ℝ) := by positivity
  obtain ⟨S, hs, heq⟩ := hb y hy
  have hall (z : X) (hz : z ∈ S) : z ∈ U ∩ regular f := by
    obtain ⟨hzv, ez⟩ := (hs z).mp hz
    exact ⟨vu hzv, separated hc hv hw hp hy hi hzv ez⟩
  have hsu := (hs u).mpr ⟨hu, eu⟩
  have hsv := (hs v).mpr ⟨hvv, ev⟩
  have hsums : ∑ z ∈ S, s z = ∑ _z ∈ S, s u :=
    Finset.sum_congr rfl fun z hz => hU.constant hcU (hall z hz) (hall u hsu)
  rw [hsums, Finset.sum_const, nsmul_eq_mul] at heq
  have hcard : S.card ≤ 1 := by
    rcases h.1 u with hu | hu <;> rcases h.1 x with hx | hx <;>
      rw [hu, hx] at heq <;> simp only [mul_one, mul_neg] at heq <;> omega
  exact hne (Finset.card_le_one.mp hcard u hsu v hsv)

end BranchSigns

open BranchSigns

theorem OMA.solution : type_of% @OMA.S_mo_334100.main := by
  intro X Y _ _ _ f s hc h hn
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨U, hu, hU⟩ := hn x
  obtain ⟨V, hv, ho, hi⟩ := one hc h x U hu hU
  refine ⟨V, hv, isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ?_⟩
  exact ⟨hc.comp continuous_subtype_val, Set.injOn_iff_injective.mp hi,
    (op h).comp ho.isOpenMap_subtype_val⟩
