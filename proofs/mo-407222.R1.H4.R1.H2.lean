import OMAReductions.R_mo_407222_R1_H4_R1

-- Finite inclusion-exclusion and coloring counts.
-- Reuses the canonical definitions of Wolfgang's MO407222 problem, PR173312.
-- Parent reduction by WorkBuddy / DeepSeek-V4.1-Flash, PR239339.

namespace TilingFinite

open Finset
open scoped BigOperators

private lemma interval_delta {α : Type*} [DecidableEq α]
    (E A C : Finset α) (hCE : C ⊆ E) :
    (∑ B ∈ E.powerset, if A ⊆ B ∧ B ⊆ C then (-1 : ℚ) ^ (B.card - A.card) else 0) =
      if A = C then 1 else 0 := by
  classical
  by_cases hAC : A ⊆ C
  · have hs : (∑ B ∈ E.powerset.filter (fun B => A ⊆ B ∧ B ⊆ C),
        (-1 : ℚ) ^ (B.card - A.card)) =
        ∑ D ∈ (C \ A).powerset, (-1 : ℚ) ^ D.card := by
      apply Finset.sum_bij (fun B _ => B \ A)
      · intro B hB
        simp only [mem_filter, mem_powerset] at hB ⊢
        intro x hx
        exact mem_sdiff.mpr ⟨hB.2.2 (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
      · intro B hB D hD heq
        simp only [mem_filter, mem_powerset] at hB hD
        have h1 := union_sdiff_of_subset hB.2.1
        have h2 := union_sdiff_of_subset hD.2.1
        rw [← h1, ← h2, heq]
      · intro D hD
        have hd : D ⊆ C \ A := mem_powerset.mp hD
        have hdis : Disjoint A D := by
          rw [disjoint_left]
          intro x hx hxD
          exact (mem_sdiff.mp (hd hxD)).2 hx
        refine ⟨A ∪ D, ?_, union_sdiff_cancel_left hdis⟩
        simp only [mem_filter, mem_powerset]
        have hdC : D ⊆ C := hd.trans sdiff_subset
        exact ⟨union_subset (hAC.trans hCE) (hdC.trans hCE), subset_union_left,
          union_subset hAC hdC⟩
      · intro B hB
        simp only [mem_filter, mem_powerset] at hB
        rw [card_sdiff_of_subset hB.2.1]
    rw [← sum_filter, hs]
    have hsum : (∑ D ∈ (C \ A).powerset, (-1 : ℚ) ^ D.card) =
        if C \ A = ∅ then 1 else 0 := by
      exact_mod_cast (Finset.sum_powerset_neg_one_pow_card (x := C \ A))
    rw [hsum]
    congr 1
    exact propext ⟨fun h => subset_antisymm hAC (sdiff_eq_empty_iff_subset.mp h),
      fun h => by simp [h]⟩
  · have hne : A ≠ C := fun h => hAC (h ▸ subset_refl C)
    rw [if_neg hne]
    apply sum_eq_zero
    intro B _
    exact if_neg (fun h => hAC (h.1.trans h.2))

private lemma finite_inversion {α β : Type*} [DecidableEq α] [Fintype β]
    (E A : Finset α) (f : β → Finset α) (hf : ∀ b, f b ⊆ E) :
    (∑ b : β, if f b = A then (1 : ℚ) else 0) =
    ∑ B ∈ E.powerset, if A ⊆ B then
      (-1 : ℚ) ^ (B.card - A.card) * (∑ b : β, if B ⊆ f b then (1 : ℚ) else 0)
      else 0 := by
  classical
  have hex : ∀ B : Finset α,
      (if A ⊆ B then (-1 : ℚ) ^ (B.card - A.card) *
        (∑ b : β, if B ⊆ f b then (1 : ℚ) else 0) else 0) =
      ∑ b : β, if A ⊆ B ∧ B ⊆ f b then (-1 : ℚ) ^ (B.card - A.card) else 0 := by
    intro B
    by_cases h : A ⊆ B
    · simp only [h, if_pos, true_and, mul_sum, mul_ite, mul_one, mul_zero]
    · simp [h]
  simp_rw [hex]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  have hd := interval_delta E A (f b) (hf b)
  simpa only [eq_comm] using hd.symm

private lemma constant_on_walk {V K : Type*} {G : SimpleGraph V} (c : V → K)
    (hc : ∀ u v, G.Adj u v → c u = c v) {u v : V} (w : G.Walk u v) : c u = c v := by
  induction w with
  | nil => rfl
  | cons h _ ih => exact (hc _ _ h).trans ih

private noncomputable def componentColorEquiv {V K : Type*} (G : SimpleGraph V) :
    {c : V → K // ∀ u v, G.Adj u v → c u = c v} ≃ (G.ConnectedComponent → K) where
  toFun c := Quot.lift c.1 (fun _ _ h => h.elim (constant_on_walk c.1 c.2))
  invFun f := ⟨fun v => f (G.connectedComponentMk v), fun _ _ h =>
    congrArg f (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h)⟩
  left_inv c := by rfl
  right_inv f := by
    funext q
    exact Quot.inductionOn q (fun _ => rfl)

private lemma constant_color_count {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (∑ c : V → Fin k, if ∀ u v, G.Adj u v → c u = c v then (1 : ℚ) else 0) =
      (k : ℚ) ^ Nat.card G.ConnectedComponent := by
  classical
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hc := Fintype.card_congr (componentColorEquiv (K := Fin k) G)
  simp only [Fintype.card_fun, Fintype.card_fin] at hc
  have hs : (∑ c : V → Fin k, if ∀ u v, G.Adj u v → c u = c v then (1 : ℚ) else 0) =
      (Fintype.card {c : V → Fin k // ∀ u v, G.Adj u v → c u = c v} : ℚ) := by
    simp [Fintype.card_subtype, Finset.sum_boole]
  rw [hs, Nat.card_eq_fintype_card]
  exact_mod_cast hc


open OMA.S_mo_407222

private noncomputable def edgeFinset {V : Type} [Fintype V] (G : SimpleGraph V) :
    Finset (Sym2 V) := G.edgeSet.toFinite.toFinset

private lemma mem_edgeFinset {V : Type} [Fintype V] (G : SimpleGraph V) (e : Sym2 V) :
    e ∈ edgeFinset G ↔ e ∈ G.edgeSet := by simp [edgeFinset]

private lemma from_edgeFinset {V : Type} [Fintype V] (G : SimpleGraph V) :
    SimpleGraph.fromEdgeSet (edgeFinset G : Set (Sym2 V)) = G := by
  simp [edgeFinset]

private lemma mono_edges_subset {V : Type} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (c : V → Fin k) : edgeFinset (monoGraph G c) ⊆ edgeFinset G := by
  intro e he
  rw [mem_edgeFinset] at he ⊢
  exact SimpleGraph.edgeSet_mono (show monoGraph G c ≤ G from fun _ _ h => h.1) he

private lemma force_iff {V : Type} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (c : V → Fin k) (B : Finset (Sym2 V)) (hB : B ⊆ edgeFinset G) :
    B ⊆ edgeFinset (monoGraph G c) ↔
      ∀ u v, (SimpleGraph.fromEdgeSet (B : Set (Sym2 V))).Adj u v → c u = c v := by
  constructor
  · intro h u v huv
    have he := h huv.1
    rw [mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    exact he.2
  · intro h e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have hg := hB he
      rw [mem_edgeFinset, SimpleGraph.mem_edgeSet] at hg
      rw [mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact ⟨hg, h u v ⟨he, hg.ne⟩⟩

private lemma force_count {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (B : Finset (Sym2 V)) (hB : B ⊆ edgeFinset G) :
    (∑ c : V → Fin k, if B ⊆ edgeFinset (monoGraph G c) then (1 : ℚ) else 0) =
      (k : ℚ) ^ Nat.card (SimpleGraph.fromEdgeSet (B : Set (Sym2 V))).ConnectedComponent := by
  classical
  simp_rw [force_iff G _ B hB]
  exact constant_color_count _ k

private lemma exact_count {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (A : Finset (Sym2 V)) :
    (exactEdgeCount (edgeFinset G) A k : ℚ) =
      ∑ c : V → Fin k, if edgeFinset (monoGraph G c) = A then (1 : ℚ) else 0 := by
  classical
  rw [finite_inversion (edgeFinset G) A (fun c : V → Fin k => edgeFinset (monoGraph G c))
    (fun c => mono_edges_subset G c)]
  unfold exactEdgeCount
  push_cast
  apply sum_congr rfl
  intro B hB
  rw [force_count G k B (mem_powerset.mp hB)]

private lemma edge_sum {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (stat : SimpleGraph V → ℚ) :
    (∑ A ∈ (edgeFinset G).powerset, (exactEdgeCount (edgeFinset G) A k : ℚ) *
      stat (SimpleGraph.fromEdgeSet (A : Set (Sym2 V)))) =
    ∑ c : V → Fin k, stat (monoGraph G c) := by
  classical
  simp_rw [exact_count G k, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  have hc : edgeFinset (monoGraph G c) ∈ (edgeFinset G).powerset :=
    mem_powerset.mpr (mono_edges_subset G c)
  simp [hc, from_edgeFinset]

end TilingFinite


-- Rooted cluster means via finite windows and monotone convergence.
-- Reuses our finite coloring proof, site receipt75400.

namespace RootMeanProof

open OMA.S_mo_407222 MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

private lemma finite_capture {V : Type} (P : V → ℕ → Prop)
    (hm : ∀ v, Monotone (P v)) (S : Finset V) (hs : ∀ v ∈ S, ∃ n, P v n) :
    ∃ n, ∀ v ∈ S, P v n := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x S hx ih =>
    obtain ⟨a, ha⟩ := hs x (Finset.mem_insert_self _ _)
    obtain ⟨b, hb⟩ := ih (fun v hv => hs v (Finset.mem_insert_of_mem hv))
    refine ⟨max a b, ?_⟩
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hm v (le_max_left _ _) ha
    · exact hm v (le_max_right _ _) (hb v hv)

private lemma window_mono (T : PlaneTiling) : Monotone T.window := by
  intro r s hrs v hv
  simp only [PlaneTiling.window, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hv ⊢
  obtain ⟨p, hp, hpr⟩ := hv
  refine ⟨p, hp, ?_⟩
  have hr : (r : ℝ) ≤ s := by exact_mod_cast hrs
  rcases hpr with ⟨hl, hu⟩
  exact ⟨⟨by linarith [hl.1], by linarith [hl.2]⟩,
    ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩

private lemma window_exhausts (T : PlaneTiling) (v : T.Cell) : ∃ n, v ∈ T.window n := by
  classical
  obtain ⟨e⟩ := (T.tile v).closedDisk
  let z : ↥(windowBox 1) := ⟨(0,0), by simp [windowBox, Prod.le_def]⟩
  let p := (e.symm z).val
  obtain ⟨n, hn⟩ := exists_nat_gt (max |p.1| |p.2|)
  have h1 : |p.1| ≤ (n : ℝ) := le_trans (le_max_left _ _) hn.le
  have h2 : |p.2| ≤ (n : ℝ) := le_trans (le_max_right _ _) hn.le
  refine ⟨n, ?_⟩
  simp only [PlaneTiling.window, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  refine ⟨p, (e.symm z).property, ?_⟩
  exact ⟨⟨(abs_le.mp h1).1, (abs_le.mp h2).1⟩,
    ⟨(abs_le.mp h1).2, (abs_le.mp h2).2⟩⟩

private def patchReach {V : Type} (G : SimpleGraph V) (S : Finset V)
    {k : ℕ} (c : V → Fin k) (v w : V) : Prop :=
  ∃ (hv : v ∈ S) (hw : w ∈ S),
    (monoGraph (G.comap (fun x : S => x.val)) (fun x : S => c x.val)).Reachable
      ⟨v,hv⟩ ⟨w,hw⟩

private lemma patchReach_mono {V : Type} (G : SimpleGraph V) {S U : Finset V}
    (hSU : S ⊆ U) {k : ℕ} (c : V → Fin k) (v w : V) :
    patchReach G S c v w → patchReach G U c v w := by
  rintro ⟨hv, hw, hr⟩
  let f : monoGraph (G.comap (fun x : S => x.val)) (fun x : S => c x.val) →g
      monoGraph (G.comap (fun x : U => x.val)) (fun x : U => c x.val) :=
    ⟨fun x => ⟨x.val, hSU x.property⟩, fun h => h⟩
  exact ⟨hSU hv, hSU hw, hr.map f⟩

private lemma patchReach_full {V : Type} (G : SimpleGraph V) (S : Finset V)
    {k : ℕ} (c : V → Fin k) (v w : V) :
    patchReach G S c v w → (monoGraph G c).Reachable v w := by
  rintro ⟨hv, hw, hr⟩
  exact hr.map ⟨Subtype.val, fun h => h⟩

private lemma reachable_window (T : PlaneTiling) {k : ℕ} (c : T.Cell → Fin k)
    (v w : T.Cell) : (monoGraph T.dual c).Reachable v w ↔
      ∃ n, patchReach T.dual (T.window n) c v w := by
  classical
  constructor
  · rintro ⟨p⟩
    obtain ⟨n, hn⟩ := finite_capture (fun x n => x ∈ T.window n)
      (fun x a b h hx => window_mono T h hx) p.support.toFinset
      (fun x _ => window_exhausts T x)
    have hs : ∀ x ∈ p.support, x ∈ T.window n := by simpa using hn
    refine ⟨n, hs v p.start_mem_support, hs w p.end_mem_support, ?_⟩
    exact (p.induce (T.window n : Set T.Cell) hs).reachable
  · rintro ⟨n, hn⟩
    exact patchReach_full _ _ _ _ _ hn

private noncomputable def patchSize {V : Type} (G : SimpleGraph V) (S : Finset V)
    {k : ℕ} (c : V → Fin k) (v : V) : ℝ≥0∞ := by
  classical
  exact ∑ w ∈ S, if patchReach G S c v w then 1 else 0

private lemma patchSize_mono {V : Type} (G : SimpleGraph V) {S U : Finset V}
    (hSU : S ⊆ U) {k : ℕ} (c : V → Fin k) (v : V) :
    patchSize G S c v ≤ patchSize G U c v := by
  classical
  unfold patchSize
  calc
    _ ≤ ∑ w ∈ S, if patchReach G U c v w then (1 : ℝ≥0∞) else 0 := by
      apply Finset.sum_le_sum
      intro w hw
      split_ifs with h h'
      · exact le_rfl
      · exact False.elim (h' (patchReach_mono G hSU c v w h))
      · exact bot_le
      · exact le_rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hSU (fun _ _ _ => bot_le)

private lemma fullSize_eq_iSup (T : PlaneTiling) {k : ℕ} (c : T.Cell → Fin k)
    (v : T.Cell) : (by
      classical
      exact
      (∑' w : T.Cell, if (monoGraph T.dual c).Reachable v w then (1 : ℝ≥0∞) else 0) =
        ⨆ n, patchSize T.dual (T.window n) c v) := by
  classical
  apply le_antisymm
  · rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro S
    let P (w : T.Cell) (n : ℕ) := w ∈ T.window n ∧
      ((monoGraph T.dual c).Reachable v w → patchReach T.dual (T.window n) c v w)
    have hP : ∀ w, Monotone (P w) := by
      intro w a b hab h
      exact ⟨window_mono T hab h.1,
        fun hr => patchReach_mono _ (window_mono T hab) _ _ _ (h.2 hr)⟩
    have hex : ∀ w ∈ S, ∃ n, P w n := by
      intro w _
      by_cases hr : (monoGraph T.dual c).Reachable v w
      · obtain ⟨n, hn⟩ := (reachable_window T c v w).mp hr
        exact ⟨n, hn.choose_spec.choose, fun _ => hn⟩
      · obtain ⟨n, hn⟩ := window_exhausts T w
        exact ⟨n, hn, fun h => False.elim (hr h)⟩
    obtain ⟨n, hn⟩ := finite_capture P hP S hex
    calc
      _ ≤ ∑ w ∈ S, if patchReach T.dual (T.window n) c v w then (1 : ℝ≥0∞) else 0 := by
        apply Finset.sum_le_sum
        intro w hw
        split_ifs with hr hp
        · exact le_rfl
        · exact False.elim (hp ((hn w hw).2 hr))
        · exact bot_le
        · exact le_rfl
      _ ≤ patchSize T.dual (T.window n) c v := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => (hn w hw).1)
          (fun _ _ _ => bot_le)
      _ ≤ _ := le_iSup (fun n => patchSize T.dual (T.window n) c v) n
  · apply iSup_le
    intro n
    calc
      patchSize T.dual (T.window n) c v ≤
          ∑ w ∈ T.window n, if (monoGraph T.dual c).Reachable v w then (1 : ℝ≥0∞) else 0 := by
        apply Finset.sum_le_sum
        intro w hw
        split_ifs with hp hr
        · exact le_rfl
        · exact False.elim (hr (patchReach_full _ _ _ _ _ hp))
        · exact bot_le
        · exact le_rfl
      _ ≤ _ := ENNReal.sum_le_tsum _

private lemma uniform_pi_average {V : Type} [Fintype V] [DecidableEq V]
    (k : ℕ) [NeZero k] (f : (V → Fin k) → ℕ) :
    (∫⁻ c, (f c : ℝ≥0∞) ∂Measure.pi (fun _ : V => (PMF.uniformOfFintype (Fin k)).toMeasure)) =
      ENNReal.ofReal (((∑ c : V → Fin k, (f c : ℚ)) / (k : ℚ) ^ Fintype.card V : ℚ) : ℝ) := by
  classical
  rw [lintegral_fintype]
  have hm : ∀ c : V → Fin k,
      (Measure.pi (fun _ : V => (PMF.uniformOfFintype (Fin k)).toMeasure)) {c} =
        ((k : ℝ≥0∞) ^ Fintype.card V)⁻¹ := by
    intro c
    simp [Measure.pi_singleton, ENNReal.inv_pow]
  simp_rw [hm]
  rw [← Finset.sum_mul]
  push_cast
  rw [ENNReal.ofReal_div_of_pos (pow_pos (Nat.cast_pos.mpr (NeZero.pos k)) _)]
  simp [ENNReal.ofReal_sum_of_nonneg, div_eq_mul_inv]

private lemma reachable_count {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (∑ w : V, if G.Reachable v w then (1 : ℝ≥0∞) else 0) =
      ((G.connectedComponentMk v).supp.ncard : ℝ≥0∞) := by
  classical
  rw [Set.ncard_eq_toFinset_card]
  have he : (G.connectedComponentMk v).supp.toFinite.toFinset =
      Finset.univ.filter (fun w => G.Reachable v w) := by
    ext w
    simp [SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq, SimpleGraph.reachable_comm]
  rw [he]
  simp

private lemma patchSize_eq_count {V : Type} (G : SimpleGraph V) (S : Finset V)
    {k : ℕ} (c : V → Fin k) (v : V) (hv : v ∈ S) :
    patchSize G S c v =
      (((monoGraph (G.comap (fun x : S => x.val)) (fun x : S => c x.val)).connectedComponentMk
        ⟨v,hv⟩).supp.ncard : ℝ≥0∞) := by
  classical
  rw [← reachable_count]
  unfold patchSize
  rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  exact propext ⟨fun h => by obtain ⟨_,_,h⟩ := h; exact h,
    fun h => ⟨hv,w.property,h⟩⟩

private lemma patchSize_eq_zero {V : Type} (G : SimpleGraph V) (S : Finset V)
    {k : ℕ} (c : V → Fin k) (v : V) (hv : v ∉ S) : patchSize G S c v = 0 := by
  classical
  simp [patchSize, patchReach, hv]

private lemma patchSize_measurable {V : Type} (G : SimpleGraph V) (S : Finset V)
    (k : ℕ) (v : V) : Measurable (fun c : V → Fin k => patchSize G S c v) := by
  classical
  by_cases hv : v ∈ S
  · simp_rw [patchSize_eq_count G S _ v hv]
    exact (measurable_of_countable (fun d : S → Fin k =>
      (((monoGraph (G.comap (fun x : S => x.val)) d).connectedComponentMk ⟨v,hv⟩).supp.ncard :
        ℝ≥0∞))).comp (by fun_prop)
  · simp_rw [patchSize_eq_zero G S _ v hv]
    exact measurable_const

private lemma patchSize_integral {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (k : ℕ) [NeZero k] (v : V) (hv : v ∈ S) :
    (∫⁻ c, patchSize G S c v
      ∂Measure.infinitePi (fun _ : V => (PMF.uniformOfFintype (Fin k)).toMeasure)) =
      ENNReal.ofReal (((∑ d : S → Fin k,
        cellsInCluster (monoGraph (G.comap (fun x : S => x.val)) d) ⟨v,hv⟩) /
          (k : ℚ) ^ Fintype.card S : ℚ) : ℝ) := by
  classical
  simp_rw [patchSize_eq_count G S _ v hv]
  let f (d : S → Fin k) :=
    ((monoGraph (G.comap (fun x : S => x.val)) d).connectedComponentMk ⟨v,hv⟩).supp.ncard
  have hm := lintegral_map (μ := Measure.infinitePi
    (fun _ : V => (PMF.uniformOfFintype (Fin k)).toMeasure))
    (g := S.restrict) (measurable_of_countable (fun d => (f d : ℝ≥0∞))) (by fun_prop)
  rw [Measure.infinitePi_map_restrict] at hm
  exact hm.symm.trans (uniform_pi_average k f)

private lemma rootMean_integrals (T : PlaneTiling) (k : ℕ) [NeZero k] (v : T.Cell) :
    rootMean T k v = ⨆ n, ∫⁻ c, patchSize T.dual (T.window n) c v
      ∂Measure.infinitePi (fun _ : T.Cell => (PMF.uniformOfFintype (Fin k)).toMeasure) := by
  classical
  unfold rootMean
  simp_rw [fullSize_eq_iSup T _ v]
  apply lintegral_iSup (fun n => patchSize_measurable T.dual (T.window n) k v)
  intro a b hab c
  exact patchSize_mono _ (window_mono T hab) c v

end RootMeanProof

theorem OMA.solution : OMA.R_mo_407222_R1_H4_R1.H2 := by
  classical
  intro T k _ v
  rw [RootMeanProof.rootMean_integrals]
  apply iSup_congr
  intro n
  by_cases hv : v ∈ T.window n
  · rw [OMA.S_mo_407222.rootWindowSum, dif_pos hv,
      RootMeanProof.patchSize_integral T.dual (T.window n) k v hv]
    have he := TilingFinite.edge_sum (T.patch n) k
      (fun H => OMA.S_mo_407222.cellsInCluster H ⟨v,hv⟩)
    exact congrArg (fun z : ℚ => ENNReal.ofReal
      ((z / (k : ℚ) ^ Fintype.card (T.window n) : ℚ) : ℝ)) he.symm
  · simp [OMA.S_mo_407222.rootWindowSum, hv,
      RootMeanProof.patchSize_eq_zero T.dual (T.window n) _ v hv]
