import OMAReductions.R_aist_loebl_komlos_sos_conjecture_R1
import Mathlib

namespace LKS_Diam5

open SimpleGraph Finset

/-! ## Section 1: Degree-in-set, edge-counting, and `S`-edge deletion -/

section GraphHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

def degIn (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (v : V) : ℕ :=
  (G.neighborFinset v ∩ X).card

def edgesBetween (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) : ℕ :=
  ∑ v ∈ X, degIn G Y v

lemma degIn_eq_filter (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (v : V) :
    degIn G X v = (X.filter fun w => G.Adj v w).card := by
  unfold degIn
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset, and_comm]

lemma edgesBetween_symm (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    edgesBetween G X Y = edgesBetween G Y X := by
  unfold edgesBetween
  simp_rw [degIn_eq_filter, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h : G.Adj x y
  · simp [h, h.symm]
  · have h' : ¬ G.Adj y x := fun hxy => h hxy.symm
    simp [h, h']

lemma degIn_univ (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    degIn G Finset.univ v = G.degree v := by
  unfold degIn
  rw [Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree]

lemma degIn_union_of_disjoint (G : SimpleGraph V) [DecidableRel G.Adj]
    {X Y : Finset V} (hXY : Disjoint X Y) (v : V) :
    degIn G (X ∪ Y) v = degIn G X v + degIn G Y v := by
  unfold degIn
  rw [Finset.inter_union_distrib_left]
  exact Finset.card_union_of_disjoint (hXY.mono Finset.inter_subset_right Finset.inter_subset_right)

lemma degIn_mono (G : SimpleGraph V) [DecidableRel G.Adj]
    {X Y : Finset V} (hXY : X ⊆ Y) (v : V) :
    degIn G X v ≤ degIn G Y v := by
  unfold degIn
  exact Finset.card_le_card (Finset.inter_subset_inter_left hXY)

lemma edgesBetween_union_left (G : SimpleGraph V) [DecidableRel G.Adj]
    {X₁ X₂ Y : Finset V} (h : Disjoint X₁ X₂) :
    edgesBetween G (X₁ ∪ X₂) Y = edgesBetween G X₁ Y + edgesBetween G X₂ Y :=
  Finset.sum_union h

lemma edgesBetween_union_right (G : SimpleGraph V) [DecidableRel G.Adj]
    {X Y₁ Y₂ : Finset V} (h : Disjoint Y₁ Y₂) :
    edgesBetween G X (Y₁ ∪ Y₂) = edgesBetween G X Y₁ + edgesBetween G X Y₂ := by
  rw [edgesBetween_symm, edgesBetween_union_left G h, edgesBetween_symm G Y₁ X,
      edgesBetween_symm G Y₂ X]

lemma edgesBetween_mono_left (G : SimpleGraph V) [DecidableRel G.Adj]
    {X₁ X₂ Y : Finset V} (h : X₁ ⊆ X₂) :
    edgesBetween G X₁ Y ≤ edgesBetween G X₂ Y :=
  Finset.sum_le_sum_of_subset h

lemma edgesBetween_mono_right (G : SimpleGraph V) [DecidableRel G.Adj]
    {X Y₁ Y₂ : Finset V} (h : Y₁ ⊆ Y₂) :
    edgesBetween G X Y₁ ≤ edgesBetween G X Y₂ := by
  rw [edgesBetween_symm, edgesBetween_symm G X Y₂]
  exact edgesBetween_mono_left G h

/-- Delete all edges with both endpoints outside `L`. -/
def deleteOutside (G : SimpleGraph V) (L : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (u ∈ L ∨ v ∈ L)
  symm := ⟨fun _ _ ⟨h, hL⟩ => ⟨h.symm, hL.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => G.loopless.irrefl _ h⟩

instance deleteOutsideDecidable (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) :
    DecidableRel (deleteOutside G L).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ (u ∈ L ∨ v ∈ L)))

omit [Fintype V] [DecidableEq V] in
lemma deleteOutside_le (G : SimpleGraph V) (L : Finset V) : deleteOutside G L ≤ G :=
  fun _ _ h => h.1

lemma deleteOutside_degree_of_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Finset V) {v : V} (hv : v ∈ L) :
    (deleteOutside G L).degree v = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
  change G.Adj v w ∧ (v ∈ L ∨ w ∈ L) ↔ G.Adj v w
  simp [hv]

lemma deleteOutside_degree_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Finset V) (v : V) :
    (deleteOutside G L).degree v ≤ G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card fun w hw => ?_
  rw [SimpleGraph.mem_neighborFinset] at hw ⊢
  exact hw.1

omit [Fintype V] [DecidableEq V] in
lemma deleteOutside_indep (G : SimpleGraph V) (L : Finset V)
    {u v : V} (hu : u ∉ L) (hv : v ∉ L) : ¬ (deleteOutside G L).Adj u v :=
  fun ⟨_, h⟩ => h.elim hu hv

end GraphHelpers

/-! ## Section 2: Greedy Finset Mapping & Leaf Extension -/

section Greedy

/-- Greedy injective mapping of a finset `A` into per-element target finsets avoiding `avoid`. -/
lemma greedy_map_finset {α β : Type*} [DecidableEq α] [DecidableEq β] [Nonempty β]
    (A : Finset α) (targets : α → Finset β) (avoid : Finset β)
    (hcard : ∀ a ∈ A, A.card ≤ (targets a \ avoid).card) :
    ∃ f : α → β,
      (∀ a ∈ A, f a ∈ targets a) ∧
      (∀ a ∈ A, f a ∉ avoid) ∧
      Set.InjOn f (A : Set α) := by
  induction A using Finset.induction_on generalizing avoid with
  | empty =>
    refine ⟨fun _ => Classical.arbitrary β, by simp, by simp, by simp⟩
  | @insert a s ha ih =>
    have hcard_s : ∀ x ∈ s, s.card ≤ (targets x \ avoid).card := by
      intro x hx
      have h1 := hcard x (Finset.mem_insert_of_mem hx)
      rw [Finset.card_insert_of_notMem ha] at h1
      omega
    obtain ⟨f, hft, hfa, hfinj⟩ := ih avoid hcard_s
    have h_avail : (targets a \ (avoid ∪ s.image f)).Nonempty := by
      have h1 := hcard a (Finset.mem_insert_self a s)
      rw [Finset.card_insert_of_notMem ha] at h1
      have hsub : targets a \ (avoid ∪ s.image f) = (targets a \ avoid) \ s.image f := by
        ext x; simp [and_assoc, not_or]
      rw [hsub]
      have hle : ((targets a \ avoid) \ s.image f).card ≥ (targets a \ avoid).card - (s.image f).card :=
        Finset.le_card_sdiff _ _
      have himg : (s.image f).card ≤ s.card := Finset.card_image_le
      have hpos : 0 < ((targets a \ avoid) \ s.image f).card := by omega
      exact Finset.card_pos.mp hpos
    obtain ⟨b, hb⟩ := h_avail
    rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hb
    refine ⟨Function.update f a b, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with hxa | hxs
      · subst hxa; simp [hb.1]
      · have hne : x ≠ a := fun h => ha (h ▸ hxs)
        simp [Function.update_of_ne hne, hft x hxs]
    · intro x hx
      rcases Finset.mem_insert.mp hx with hxa | hxs
      · subst hxa; simp [hb.2.1]
      · have hne : x ≠ a := fun h => ha (h ▸ hxs)
        simp [Function.update_of_ne hne, hfa x hxs]
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with hxa | hxs <;> rcases hy with hya | hys
      · exact hxa.trans hya.symm
      · have hne : y ≠ a := fun h => ha (h ▸ hys)
        rw [hxa, Function.update_self, Function.update_of_ne hne] at hxy
        exact absurd (hxy ▸ Finset.mem_image_of_mem f hys) hb.2.2
      · have hne : x ≠ a := fun h => ha (h ▸ hxs)
        rw [hya, Function.update_self, Function.update_of_ne hne] at hxy
        exact absurd (hxy.symm ▸ Finset.mem_image_of_mem f hxs) hb.2.2
      · have hnex : x ≠ a := fun h => ha (h ▸ hxs)
        have hney : y ≠ a := fun h => ha (h ▸ hys)
        rw [Function.update_of_ne hnex, Function.update_of_ne hney] at hxy
        exact hfinj hxs hys hxy

/-- In a tree, every path has length equal to `T.dist`. -/
lemma tree_path_length_eq_dist {V : Type*} [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (P : T.Walk u v) (hP : P.IsPath) : P.length = T.dist u v := by
  apply le_antisymm
  · obtain ⟨W, hW⟩ := (hT.connected.preconnected u v).exists_walk_length_eq_dist
    obtain ⟨_, _, huniq⟩ := hT.existsUnique_path u v
    have h1 : P = W.bypass := (huniq P hP).trans (huniq W.bypass W.bypass_isPath).symm
    rw [h1, ← hW]
    exact W.length_bypass_le_length
  · exact SimpleGraph.dist_le P

/-- Greedy embedding of any tree `T` on `Fin (k + 1)` into `G` when `∀ v, k ≤ G.degree v`. -/
lemma copy_of_min_degree {n k : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, k ≤ G.degree v)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) :
    Nonempty (T.Copy G) := by
  classical
  have hdist : ∀ v : Fin (k + 1), T.Reachable 0 v := fun v => hT.connected.preconnected 0 v
  have h_ind : ∀ m : ℕ, ∀ U : Finset (Fin (k + 1)),
      U.card = m → (0 : Fin (k + 1)) ∈ U →
      (∀ v ∈ U, ∀ w : Fin (k + 1), T.Adj v w → T.dist 0 w < T.dist 0 v → w ∈ U) →
      ∃ f : Fin (k + 1) → Fin n,
        Set.InjOn f (U : Set (Fin (k + 1))) ∧
        (∀ u ∈ U, ∀ v ∈ U, T.Adj u v → G.Adj (f u) (f v)) := by
    intro m
    induction m with
    | zero =>
      intro U hcard h0
      exact absurd (Finset.card_pos.mpr ⟨0, h0⟩) (by omega)
    | succ m ih =>
      intro U hcard h0 hclosed
      by_cases hm : m = 0
      · subst hm
        have hU : U = {0} := Finset.card_eq_one.mp hcard |>.elim fun x hx => by
          rw [hx] at h0; rw [← Finset.mem_singleton.mp h0] at hx; exact hx
        refine ⟨fun _ => ⟨0, by omega⟩, by rw [hU]; simp, ?_⟩
        intro u hu v hv huv
        rw [hU, Finset.mem_singleton] at hu hv
        subst hu; subst hv
        exact absurd huv (T.loopless.irrefl _)
      · have hUne : U.Nonempty := ⟨0, h0⟩
        obtain ⟨x, hxU, hxmax⟩ := Finset.exists_max_image U (fun v => T.dist 0 v) hUne
        have hx0 : x ≠ 0 := by
          intro hxeq
          have hU0 : ∀ v ∈ U, v = 0 := by
            intro v hv
            have hd := hxmax v hv
            rw [hxeq, SimpleGraph.dist_self] at hd
            exact ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable).mp (Nat.le_zero.mp hd)).resolve_right
              (not_not.mpr (hdist v)) |>.symm
          have hsub : U ⊆ {0} := fun v hv => Finset.mem_singleton.mpr (hU0 v hv)
          have := Finset.card_le_card hsub
          simp at this; omega
        obtain ⟨Px, hPx, hPx_uniq⟩ := hT.existsUnique_path 0 x
        have hPx_len : Px.length = T.dist 0 x := tree_path_length_eq_dist hT Px hPx
        cases hWr : Px.reverse with
        | nil => exact absurd rfl hx0
        | @cons _ p _ hxp Wr' =>
          have hPx_rev : Px = Wr'.reverse.concat hxp.symm := by
            have := congrArg SimpleGraph.Walk.reverse hWr
            simp only [SimpleGraph.Walk.reverse_reverse, SimpleGraph.Walk.reverse_cons] at this
            exact this
          have hpdist : T.dist 0 p < T.dist 0 x := by
            have h1 : T.dist 0 p ≤ Wr'.reverse.length := SimpleGraph.dist_le Wr'.reverse
            have h2 : Px.length = Wr'.reverse.length + 1 := by
              rw [hPx_rev, SimpleGraph.Walk.length_concat]
            omega
          have hpU : p ∈ U := hclosed x hxU p hxp hpdist
          have hpne : p ≠ x := (T.ne_of_adj hxp).symm
          have huniq : ∀ w ∈ U, T.Adj x w → w = p := by
            intro w hwU hxw
            by_contra hwp
            obtain ⟨Pw, hPw, _⟩ := hT.existsUnique_path 0 w
            have hPw_len : Pw.length = T.dist 0 w := tree_path_length_eq_dist hT Pw hPw
            by_cases hxPw : x ∈ Pw.support
            · let htake := Pw.takeUntil x hxPw
              have hlen_lt : htake.length < Pw.length := by
                have hspec := congrArg SimpleGraph.Walk.length (Pw.take_spec hxPw)
                rw [SimpleGraph.Walk.length_append] at hspec
                have hpos : 0 < (Pw.dropUntil x hxPw).length := by
                  cases hdrop : Pw.dropUntil x hxPw with
                  | nil => exact absurd rfl (T.ne_of_adj hxw)
                  | cons _ _ => simp
                change htake.length + (Pw.dropUntil x hxPw).length = Pw.length at hspec
                omega
              have hle : T.dist 0 x ≤ htake.length := SimpleGraph.dist_le htake
              have := hxmax w hwU
              omega
            · have hcat_path : (Pw.concat hxw.symm).IsPath := hPw.concat hxPw hxw.symm
              have heq : Pw.concat hxw.symm = Px := hPx_uniq (Pw.concat hxw.symm) hcat_path
              have hrev := congrArg SimpleGraph.Walk.reverse heq
              rw [SimpleGraph.Walk.reverse_concat, hWr] at hrev
              injection hrev with _ h1
              exact hwp h1
          let U' := U.erase x
          have hU'card : U'.card = m := by
            rw [Finset.card_erase_of_mem hxU, hcard]; omega
          have h0U' : (0 : Fin (k + 1)) ∈ U' := Finset.mem_erase.mpr ⟨hx0.symm, h0⟩
          have hU'closed : ∀ v ∈ U', ∀ w : Fin (k + 1), T.Adj v w → T.dist 0 w < T.dist 0 v → w ∈ U' := by
            intro v hv w hvw hdw
            have hvU : v ∈ U := Finset.mem_of_mem_erase hv
            have hwU : w ∈ U := hclosed v hvU w hvw hdw
            refine Finset.mem_erase.mpr ⟨?_, hwU⟩
            intro hwx; subst hwx
            have := hxmax v hvU
            omega
          obtain ⟨f, hfinj, hfadj⟩ := ih U' hU'card h0U' hU'closed
          have hpU' : p ∈ U' := Finset.mem_erase.mpr ⟨hpne, hpU⟩
          have hcard_U' : U'.card ≤ k := by
            have hle : U.card ≤ Fintype.card (Fin (k + 1)) := Finset.card_le_univ U
            simp at hle; omega
          have hfp_not_nbr : f p ∉ G.neighborFinset (f p) := by
            simp [SimpleGraph.mem_neighborFinset]
          have hsub : (G.neighborFinset (f p) \ U'.image f).Nonempty := by
            have h1 : (G.neighborFinset (f p) ∩ U'.image f).card ≤ (U'.image f \ {f p}).card := by
              refine Finset.card_le_card fun z hz => ?_
              rw [Finset.mem_inter] at hz
              rw [Finset.mem_sdiff, Finset.mem_singleton]
              refine ⟨hz.2, fun hzeq => hfp_not_nbr (hzeq ▸ hz.1)⟩
            have hfp_mem : f p ∈ U'.image f := Finset.mem_image_of_mem f hpU'
            have h2 : (U'.image f \ {f p}).card = (U'.image f).card - 1 := by
              rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hfp_mem]
            have h3 : (U'.image f).card ≤ U'.card := Finset.card_image_le
            have h4 : (G.neighborFinset (f p)).card = G.degree (f p) :=
              SimpleGraph.card_neighborFinset_eq_degree G (f p)
            have h5 : k ≤ G.degree (f p) := hdeg (f p)
            have h6 : (G.neighborFinset (f p) \ U'.image f).card +
                (G.neighborFinset (f p) ∩ U'.image f).card = (G.neighborFinset (f p)).card :=
              Finset.card_sdiff_add_card_inter _ _
            have hpos_U' : 1 ≤ (U'.image f).card := Finset.card_pos.mpr ⟨f p, hfp_mem⟩
            exact Finset.card_pos.mp (by omega)
          obtain ⟨y, hy⟩ := hsub
          rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hy
          refine ⟨Function.update f x y, ?_, ?_⟩
          · intro u hu v hv huv
            by_cases hux : u = x <;> by_cases hvx : v = x
            · exact hux.trans hvx.symm
            · have hvU' : v ∈ U' := Finset.mem_erase.mpr ⟨hvx, hv⟩
              rw [hux, Function.update_self, Function.update_of_ne hvx] at huv
              exact absurd (huv ▸ Finset.mem_image_of_mem f hvU') hy.2
            · have huU' : u ∈ U' := Finset.mem_erase.mpr ⟨hux, hu⟩
              rw [hvx, Function.update_self, Function.update_of_ne hux] at huv
              exact absurd (huv.symm ▸ Finset.mem_image_of_mem f huU') hy.2
            · have huU' : u ∈ U' := Finset.mem_erase.mpr ⟨hux, hu⟩
              have hvU' : v ∈ U' := Finset.mem_erase.mpr ⟨hvx, hv⟩
              rw [Function.update_of_ne hux, Function.update_of_ne hvx] at huv
              exact hfinj huU' hvU' huv
          · intro u hu v hv huv
            by_cases hux : u = x
            · have hvx : v ≠ x := fun h => T.loopless.irrefl _ (hux ▸ h ▸ huv)
              have hvp : v = p := huniq v hv (hux ▸ huv)
              rw [hux, Function.update_self, Function.update_of_ne hvx, hvp]
              exact hy.1.symm
            · by_cases hvx : v = x
              · have hup : u = p := huniq u hu (hvx ▸ huv.symm)
                rw [hvx, Function.update_self, Function.update_of_ne hux, hup]
                exact hy.1
              · have huU' : u ∈ U' := Finset.mem_erase.mpr ⟨hux, hu⟩
                have hvU' : v ∈ U' := Finset.mem_erase.mpr ⟨hvx, hv⟩
                rw [Function.update_of_ne hux, Function.update_of_ne hvx]
                exact hfadj u huU' v hvU' huv
  obtain ⟨f, hfinj, hfadj⟩ := h_ind (k + 1) Finset.univ (by simp) (Finset.mem_univ 0)
    (fun _ _ _ _ _ => Finset.mem_univ _)
  exact ⟨⟨⟨f, fun {u v} huv => hfadj u (Finset.mem_univ u) v (Finset.mem_univ v) huv⟩,
    fun u v h => hfinj (Finset.mem_univ u) (Finset.mem_univ v) h⟩⟩

/-- Leaf-extension lemma (eq. (1) of Piguet–Stein 2008):
    If `M` is an independent set of leaves of `T` whose unique neighbors lie in `Mᶜ` and are
    mapped into `L = {v | k ≤ G.degree v}` by a partial embedding `φ` of `Mᶜ`, then `T` embeds in `G`. -/
lemma extend_leaves {n k : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (k + 1)))
    (M : Finset (Fin (k + 1)))
    (parent : Fin (k + 1) → Fin (k + 1))
    (hparent_notMem : ∀ x ∈ M, parent x ∉ M)
    (hparent_adj : ∀ x ∈ M, T.Adj x (parent x))
    (hparent_uniq : ∀ x ∈ M, ∀ w : Fin (k + 1), T.Adj x w → w = parent x)
    (φ : Fin (k + 1) → Fin n)
    (hφ_inj : Set.InjOn φ ((Finset.univ \ M : Finset (Fin (k + 1))) : Set (Fin (k + 1))))
    (hφ_adj : ∀ u ∈ Finset.univ \ M, ∀ v ∈ Finset.univ \ M, T.Adj u v → G.Adj (φ u) (φ v))
    (hφ_L : ∀ x ∈ M, k ≤ G.degree (φ (parent x))) :
    Nonempty (T.Copy G) := by
  classical
  -- Induct on `M.card`!
  induction hMcard : M.card generalizing M φ with
  | zero =>
    have hMe : M = ∅ := Finset.card_eq_zero.mp hMcard
    subst hMe
    simp only [Finset.sdiff_empty] at hφ_inj hφ_adj
    exact ⟨⟨⟨φ, fun {u v} huv => hφ_adj u (Finset.mem_univ u) v (Finset.mem_univ v) huv⟩,
      fun u v h => hφ_inj (Finset.mem_univ u) (Finset.mem_univ v) h⟩⟩
  | succ m ih =>
    have hMne : M.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hxM⟩ := hMne
    let U := Finset.univ \ M
    have hpU : parent x ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hparent_notMem x hxM⟩
    have hUcard : U.card ≤ k := by
      have h1 : U.card + M.card = Fintype.card (Fin (k + 1)) := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ M), Finset.card_univ]
      simp at h1; omega
    have hfp_not_nbr : φ (parent x) ∉ G.neighborFinset (φ (parent x)) := by
      simp [SimpleGraph.mem_neighborFinset]
    have h_avail : (G.neighborFinset (φ (parent x)) \ U.image φ).Nonempty := by
      have h1 : (G.neighborFinset (φ (parent x)) ∩ U.image φ).card ≤
          (U.image φ \ {φ (parent x)}).card := by
        refine Finset.card_le_card fun z hz => ?_
        rw [Finset.mem_inter] at hz
        rw [Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨hz.2, fun hzeq => hfp_not_nbr (hzeq ▸ hz.1)⟩
      have hfp_mem : φ (parent x) ∈ U.image φ := Finset.mem_image_of_mem φ hpU
      have h2 : (U.image φ \ {φ (parent x)}).card = (U.image φ).card - 1 := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hfp_mem]
      have h3 : (U.image φ).card ≤ U.card := Finset.card_image_le
      have h4 : (G.neighborFinset (φ (parent x))).card = G.degree (φ (parent x)) :=
        SimpleGraph.card_neighborFinset_eq_degree G _
      have h5 : k ≤ G.degree (φ (parent x)) := hφ_L x hxM
      have h6 : (G.neighborFinset (φ (parent x)) \ U.image φ).card +
          (G.neighborFinset (φ (parent x)) ∩ U.image φ).card =
          (G.neighborFinset (φ (parent x))).card := Finset.card_sdiff_add_card_inter _ _
      have hpos_U : 1 ≤ (U.image φ).card := Finset.card_pos.mpr ⟨φ (parent x), hfp_mem⟩
      exact Finset.card_pos.mp (by omega)
    obtain ⟨y, hy⟩ := h_avail
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hy
    let M' := M.erase x
    have hU' : Finset.univ \ M' = insert x U := by
      ext z; simp [M', U]; tauto
    refine ih M' (fun z hz => fun h => hparent_notMem z (Finset.mem_of_mem_erase hz) (Finset.mem_of_mem_erase h))
      (fun z hz => hparent_adj z (Finset.mem_of_mem_erase hz))
      (fun z hz => hparent_uniq z (Finset.mem_of_mem_erase hz))
      (Function.update φ x y) ?_ ?_ ?_ (by rw [Finset.card_erase_of_mem hxM, hMcard]; omega)
    · rw [hU']
      intro u hu v hv huv
      simp only [Finset.mem_coe, Finset.mem_insert] at hu hv
      rcases hu with hux | huU <;> rcases hv with hvx | hvU
      · exact hux.trans hvx.symm
      · have hvx : v ≠ x := fun h => (Finset.mem_sdiff.mp hvU).2 (h ▸ hxM)
        rw [hux, Function.update_self, Function.update_of_ne hvx] at huv
        exact absurd (huv ▸ Finset.mem_image_of_mem φ hvU) hy.2
      · have hux : u ≠ x := fun h => (Finset.mem_sdiff.mp huU).2 (h ▸ hxM)
        rw [hvx, Function.update_self, Function.update_of_ne hux] at huv
        exact absurd (huv.symm ▸ Finset.mem_image_of_mem φ huU) hy.2
      · have hux : u ≠ x := fun h => (Finset.mem_sdiff.mp huU).2 (h ▸ hxM)
        have hvx : v ≠ x := fun h => (Finset.mem_sdiff.mp hvU).2 (h ▸ hxM)
        rw [Function.update_of_ne hux, Function.update_of_ne hvx] at huv
        exact hφ_inj huU hvU huv
    · rw [hU']
      intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with hux | huU
      · have hvx : v ≠ x := fun h => T.loopless.irrefl _ (hux ▸ h ▸ huv)
        have hvp : v = parent x := hparent_uniq x hxM v (hux ▸ huv)
        rw [hux, Function.update_self, Function.update_of_ne hvx, hvp]
        exact hy.1.symm
      · rcases Finset.mem_insert.mp hv with hvx | hvU
        · have hux : u ≠ x := fun h => T.loopless.irrefl _ (h ▸ hvx ▸ huv)
          have hup : u = parent x := hparent_uniq x hxM u (hvx ▸ huv.symm)
          rw [hvx, Function.update_self, Function.update_of_ne hux, hup]
          exact hy.1
        · have hux : u ≠ x := fun h => (Finset.mem_sdiff.mp huU).2 (h ▸ hxM)
          have hvx : v ≠ x := fun h => (Finset.mem_sdiff.mp hvU).2 (h ▸ hxM)
          rw [Function.update_of_ne hux, Function.update_of_ne hvx]
          exact hφ_adj u huU v hvU huv
    · intro z hz
      have hne : parent z ≠ x := fun h => hparent_notMem z (Finset.mem_of_mem_erase hz) (h ▸ hxM)
      rw [Function.update_of_ne hne]
      exact hφ_L z (Finset.mem_of_mem_erase hz)

end Greedy

/-! ## Section 3: Tree Diameter ≤ 5 Structural Decomposition -/

section TreeDecomp

/-- In a tree, for any edge `u - v` and any vertex `w`, `T.dist w u` and `T.dist w v` differ by 1. -/
lemma tree_dist_adj_cases {V : Type*} [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : T.Adj u v) (w : V) :
    T.dist w u = T.dist w v + 1 ∨ T.dist w v = T.dist w u + 1 := by
  obtain ⟨Pu, hPu, hPu_uniq⟩ := hT.existsUnique_path w u
  obtain ⟨Pv, hPv, hPv_uniq⟩ := hT.existsUnique_path w v
  have hlen_u : Pu.length = T.dist w u := tree_path_length_eq_dist hT Pu hPu
  have hlen_v : Pv.length = T.dist w v := tree_path_length_eq_dist hT Pv hPv
  by_cases hvPu : v ∈ Pu.support
  · -- `Pu.takeUntil v hvPu` is a path `w → v`, hence equals `Pv`.
    have htake_path : (Pu.takeUntil v hvPu).IsPath := hPu.takeUntil hvPu
    have htake_eq : Pu.takeUntil v hvPu = Pv := hPv_uniq _ htake_path
    -- `u ∉ Pv.support` because `u` is the last vertex of path `Pu` and `v ≠ u`.
    have huPv : u ∉ Pv.support := by
      intro hu
      rw [← htake_eq] at hu
      have hspec := Pu.take_spec hvPu
      have hnd := hPu.support_nodup
      have hdrop_ne : (Pu.dropUntil v hvPu).length > 0 := by
        cases h : Pu.dropUntil v hvPu with
        | nil => exact absurd rfl (T.ne_of_adj huv).symm
        | cons _ _ => simp
      -- If `u` is in `takeUntil v`, then `u` appears at index `< takeUntil.length < Pu.length`
      -- AND at index `Pu.length` (the end of `Pu`), contradicting `Pu.support.Nodup`!
      have hlen_lt : (Pu.takeUntil v hvPu).length < Pu.length := by
        have hs := congrArg SimpleGraph.Walk.length hspec
        rw [SimpleGraph.Walk.length_append] at hs
        omega
      -- Even simpler: `(Pu.takeUntil v hvPu).takeUntil u hu` is a path `w → u`, so equals `Pu`,
      -- which has length `≤ (Pu.takeUntil v hvPu).length < Pu.length`, contradiction!
      have ht2 := (htake_path.takeUntil hu)
      have heq2 : (Pu.takeUntil v hvPu).takeUntil u hu = Pu := hPu_uniq _ ht2
      have hle2 : ((Pu.takeUntil v hvPu).takeUntil u hu).length ≤ (Pu.takeUntil v hvPu).length := by
        have hs2 := congrArg SimpleGraph.Walk.length ((Pu.takeUntil v hvPu).take_spec hu)
        rw [SimpleGraph.Walk.length_append] at hs2
        omega
      rw [heq2] at hle2
      omega
    have hcat : (Pv.concat huv.symm).IsPath := hPv.concat huPv huv.symm
    have heq : Pv.concat huv.symm = Pu := hPu_uniq _ hcat
    left
    rw [← hlen_u, ← hlen_v, ← heq, SimpleGraph.Walk.length_concat]
  · have hcat : (Pu.concat huv).IsPath := hPu.concat hvPu huv
    have heq : Pu.concat huv = Pv := hPv_uniq _ hcat
    right
    rw [← hlen_u, ← hlen_v, ← heq, SimpleGraph.Walk.length_concat]

/-- In a tree of diameter `≤ 5` with `k ≥ 1` edges, there is a central edge `r₁ - r₂`
    such that every vertex has distance `≤ 2` to `r₁` or `r₂`. -/
lemma exists_central_edge {k : ℕ} (hk : 1 ≤ k)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree)
    (hdiam : ∀ u v : Fin (k + 1), T.dist u v ≤ 5) :
    ∃ r₁ r₂ : Fin (k + 1), T.Adj r₁ r₂ ∧ ∀ v : Fin (k + 1), T.dist r₁ v ≤ 2 ∨ T.dist r₂ v ≤ 2 := by
  classical
  -- Pick a pair `(u₀, v₀)` maximizing `T.dist u v`.
  have hne : (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))).Nonempty :=
    ⟨(0, 0), Finset.mem_univ _⟩
  obtain ⟨⟨u₀, v₀⟩, _, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun p : Fin (k + 1) × Fin (k + 1) => T.dist p.1 p.2) hne
  let d := T.dist u₀ v₀
  have hd_le : d ≤ 5 := hdiam u₀ v₀
  have hd_pos : 1 ≤ d := by
    have h01 : (0 : Fin (k + 1)) ≠ ⟨1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    have hdist01 : 1 ≤ T.dist (0 : Fin (k + 1)) ⟨1, by omega⟩ := by
      by_contra hlt
      have h0 : T.dist (0 : Fin (k + 1)) ⟨1, by omega⟩ = 0 := by omega
      have hreach := hT.connected.preconnected (0 : Fin (k + 1)) ⟨1, by omega⟩
      exact h01 ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right (not_not.mpr hreach))
    have := hmax (0, ⟨1, by omega⟩) (Finset.mem_univ _)
    exact le_trans hdist01 this
  obtain ⟨P, hP, _⟩ := hT.existsUnique_path u₀ v₀
  have hPlen : P.length = d := tree_path_length_eq_dist hT P hP
  let m := d / 2
  have hm_lt : m < P.length := by omega
  let r₁ := P.getVert m
  let r₂ := P.getVert (m + 1)
  have hradj : T.Adj r₁ r₂ := P.adj_getVert_succ hm_lt
  refine ⟨r₁, r₂, hradj, fun w => ?_⟩
  -- Take the unique path `Q : T.Walk w u₀` and find the FIRST vertex of `Q` on `P.support`.
  obtain ⟨Q, hQ, _⟩ := hT.existsUnique_path w u₀
  -- Since `u₀ ∈ P.support` and `u₀ ∈ Q.support`, the set of indices `i ≤ Q.length` with `Q.getVert i ∈ P.support` is nonempty.
  have hex_idx : ∃ i : ℕ, i ≤ Q.length ∧ Q.getVert i ∈ P.support :=
    ⟨Q.length, le_refl _, by simp⟩
  let i₀ := Nat.find hex_idx
  have hi₀_spec := Nat.find_spec hex_idx
  have hi₀_le : i₀ ≤ Q.length := hi₀_spec.1
  have hi₀_mem : Q.getVert i₀ ∈ P.support := hi₀_spec.2
  let x := Q.getVert i₀
  have hx_Q : x ∈ Q.support := SimpleGraph.Walk.getVert_mem_support Q i₀
  -- `x = P.getVert j` for some `j ≤ P.length`.
  obtain ⟨j, hj_le, hj_eq⟩ : ∃ j ≤ P.length, P.getVert j = x := by
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hi₀_mem
    have hj_len : j ≤ P.length := by
      have := P.length_support; omega
    refine ⟨j, hj_len, ?_⟩
    rw [SimpleGraph.Walk.getVert_eq_support_getElem P hj_len]
    exact hjeq
  -- Let `Q₁ = Q.takeUntil x hx_Q`. Every vertex of `Q₁` except `x` is NOT in `P.support`!
  let Q₁ := Q.takeUntil x hx_Q
  have hQ₁_path : Q₁.IsPath := hQ.takeUntil hx_Q
  have hQ₁_len : Q₁.length = T.dist w x := tree_path_length_eq_dist hT Q₁ hQ₁_path
  have hQ₁_disj : ∀ z ∈ Q₁.support, z ∈ P.support → z = x := by
    intro z hzQ₁ hzP
    by_contra hzx
    obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp hzQ₁
    have ht_le : t ≤ Q₁.length := by have := Q₁.length_support; omega
    have hQ₁_i₀ : Q₁.length = i₀ := by
      have h1 : Q.getVert Q₁.length = x := by
        have hspec := Q.take_spec hx_Q
        have h2 := SimpleGraph.Walk.getVert_append Q₁ (Q.dropUntil x hx_Q) Q₁.length
        simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, SimpleGraph.Walk.getVert_zero] at h2
        rw [hspec] at h2
        exact h2
      have hnd := hQ.support_nodup
      have hQ₁_le : Q₁.length ≤ Q.length := by
        have hs := congrArg SimpleGraph.Walk.length (Q.take_spec hx_Q)
        rw [SimpleGraph.Walk.length_append] at hs
        change Q₁.length + (Q.dropUntil x hx_Q).length = Q.length at hs
        omega
      have h_eq := (hnd.getElem_inj_iff (i := Q₁.length) (j := i₀)
        (hi := by have := Q.length_support; omega) (hj := by have := Q.length_support; omega)).mp
        (by
          simp only [← SimpleGraph.Walk.getVert_eq_support_getElem Q hQ₁_le,
                     ← SimpleGraph.Walk.getVert_eq_support_getElem Q hi₀_le]
          exact h1)
      exact h_eq
    have ht_lt : t < i₀ := by
      by_contra hge
      have hteq' : t = Q₁.length := by omega
      have hz_eq : z = x := by
        rw [← hteq, ← SimpleGraph.Walk.getVert_eq_support_getElem Q₁ ht_le, hteq',
            SimpleGraph.Walk.getVert_length]
      exact hzx hz_eq
    have hz_Q : Q.getVert t = z := by
      have hspec := Q.take_spec hx_Q
      have h2 := SimpleGraph.Walk.getVert_append Q₁ (Q.dropUntil x hx_Q) t
      have ht_lt_Q₁ : t < Q₁.length := by omega
      simp only [ht_lt_Q₁, ↓reduceIte] at h2
      rw [hspec] at h2
      rw [h2, SimpleGraph.Walk.getVert_eq_support_getElem Q₁ ht_le]
      exact hteq
    exact Nat.find_min hex_idx ht_lt ⟨by omega, hz_Q ▸ hzP⟩
  -- Split `P` at `x`: `P₁ = P.takeUntil x hi₀_mem` (length `j`) and `P₂ = P.dropUntil x hi₀_mem` (length `d - j`).
  let P₁ := P.takeUntil x hi₀_mem
  let P₂ := P.dropUntil x hi₀_mem
  have hP₁_path : P₁.IsPath := hP.takeUntil hi₀_mem
  have hP₂_path : P₂.IsPath := hP.dropUntil hi₀_mem
  have hP₁_len : P₁.length = j := by
    have h1 : P.getVert P₁.length = x := by
      have h2 := SimpleGraph.Walk.getVert_append P₁ P₂ P₁.length
      simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, SimpleGraph.Walk.getVert_zero] at h2
      rw [P.take_spec hi₀_mem] at h2
      exact h2
    have hP₁_le : P₁.length ≤ P.length := by
      have hs := congrArg SimpleGraph.Walk.length (P.take_spec hi₀_mem)
      rw [SimpleGraph.Walk.length_append] at hs
      change P₁.length + P₂.length = P.length at hs
      omega
    exact (hP.support_nodup.getElem_inj_iff (i := P₁.length) (j := j)
      (hi := by have := P.length_support; omega) (hj := by have := P.length_support; omega)).mp
      (by
        simp only [← SimpleGraph.Walk.getVert_eq_support_getElem P hP₁_le,
                   ← SimpleGraph.Walk.getVert_eq_support_getElem P hj_le]
        exact h1.trans hj_eq.symm)
  have hP₂_len : P₂.length = d - j := by
    have hs := congrArg SimpleGraph.Walk.length (P.take_spec hi₀_mem)
    rw [SimpleGraph.Walk.length_append] at hs
    change P₁.length + P₂.length = P.length at hs
    omega
  -- `Q₁.append P₁.reverse` is a path `w → u₀` of length `T.dist w x + j ≤ d`!
  have h_wu₀ : T.dist w x + j ≤ d := by
    have hpath : (Q₁.append P₁.reverse).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
      rw [List.nodup_append]
      refine ⟨hQ₁_path.support_nodup, (hP₁_path.reverse.support_nodup.tail), ?_⟩
      intro z hzQ₁ z' hzP₁ hzz'
      subst hzz'
      have hzP : z ∈ P.support := by
        have h1 : z ∈ P₁.reverse.support := List.mem_of_mem_tail hzP₁
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
        exact P.support_takeUntil_subset_support hi₀_mem h1
      have hzx : z = x := hQ₁_disj z hzQ₁ hzP
      subst hzx
      have hnd := hP₁_path.reverse.support_nodup
      rw [← SimpleGraph.Walk.cons_tail_support] at hnd
      exact (List.nodup_cons.mp hnd).1 hzP₁
    have hlen := tree_path_length_eq_dist hT _ hpath
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hQ₁_len, hP₁_len] at hlen
    have hle : T.dist w u₀ ≤ d := hmax (w, u₀) (Finset.mem_univ _)
    omega
  -- `Q₁.append P₂` is a path `w → v₀` of length `T.dist w x + (d - j) ≤ d`!
  have h_wv₀ : T.dist w x + (d - j) ≤ d := by
    have hpath : (Q₁.append P₂).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
      rw [List.nodup_append]
      refine ⟨hQ₁_path.support_nodup, hP₂_path.support_nodup.tail, ?_⟩
      intro z hzQ₁ z' hzP₂ hzz'
      subst hzz'
      have hzP : z ∈ P.support :=
        P.support_dropUntil_subset_support hi₀_mem (List.mem_of_mem_tail hzP₂)
      have hzx : z = x := hQ₁_disj z hzQ₁ hzP
      subst hzx
      have hnd := hP₂_path.support_nodup
      rw [← SimpleGraph.Walk.cons_tail_support] at hnd
      exact (List.nodup_cons.mp hnd).1 hzP₂
    have hlen := tree_path_length_eq_dist hT _ hpath
    rw [SimpleGraph.Walk.length_append, hQ₁_len, hP₂_len] at hlen
    have hle : T.dist w v₀ ≤ d := hmax (w, v₀) (Finset.mem_univ _)
    omega
  -- Triangle inequality for `T.dist` in connected graph `T`.
  have htri_dist : ∀ u v w : Fin (k + 1), T.dist u w ≤ T.dist u v + T.dist v w := by
    intro u v w
    obtain ⟨W1, hW1⟩ := (hT.connected.preconnected u v).exists_walk_length_eq_dist
    obtain ⟨W2, hW2⟩ := (hT.connected.preconnected v w).exists_walk_length_eq_dist
    have hle := SimpleGraph.dist_le (W1.append W2)
    rw [SimpleGraph.Walk.length_append, hW1, hW2] at hle
    exact hle
  -- Distance along `P`: `T.dist (P.getVert a) (P.getVert b) ≤ b - a`.
  have hP_dist : ∀ a b : ℕ, a ≤ b → b ≤ P.length → T.dist (P.getVert a) (P.getVert b) ≤ b - a := by
    intro a b hab hb
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction t with
    | zero => simp
    | succ t ih =>
      have ht_le : a + t ≤ P.length := by omega
      have hstep : T.dist (P.getVert (a + t)) (P.getVert (a + t + 1)) ≤ 1 := by
        have hadj := P.adj_getVert_succ (i := a + t) (by omega)
        exact SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
      have hadd : a + (t + 1) = a + t + 1 := by omega
      rw [hadd]
      have htri := htri_dist (P.getVert a) (P.getVert (a + t)) (P.getVert (a + t + 1))
      have ih' := ih ht_le
      omega
  -- Case split on `j ≤ m` vs `m + 1 ≤ j`!
  by_cases hjm : j ≤ m
  · left
    have h1 : T.dist r₁ x ≤ m - j := by
      rw [SimpleGraph.dist_comm, ← hj_eq]
      exact hP_dist j m hjm (by omega)
    have htri := htri_dist r₁ x w
    rw [SimpleGraph.dist_comm (u := x) (v := w)] at htri
    omega
  · right
    have h1 : T.dist r₂ x ≤ j - (m + 1) := by
      rw [← hj_eq]
      exact hP_dist (m + 1) j (by omega) hj_le
    have htri := htri_dist r₂ x w
    rw [SimpleGraph.dist_comm (u := x) (v := w)] at htri
    omega

/-- Complete structural decomposition of a tree `T` on `Fin (k + 1)` of diameter `≤ 5`
    around a central edge `r₁ - r₂`, normalized so `2 * (V₂.card + W₁.card) < k`. -/
structure Diam5Decomp {k : ℕ} (T : SimpleGraph (Fin (k + 1))) where
  r₁ : Fin (k + 1)
  r₂ : Fin (k + 1)
  hr_adj : T.Adj r₁ r₂
  V₁ : Finset (Fin (k + 1))
  V₂ : Finset (Fin (k + 1))
  W₁ : Finset (Fin (k + 1))
  W₂ : Finset (Fin (k + 1))
  V₁' : Finset (Fin (k + 1))
  V₂' : Finset (Fin (k + 1))
  pW₁ : Fin (k + 1) → Fin (k + 1)
  pW₂ : Fin (k + 1) → Fin (k + 1)
  hr_ne : r₁ ≠ r₂
  hr₁_V₁ : r₁ ∉ V₁
  hr₁_V₂ : r₁ ∉ V₂
  hr₁_W₁ : r₁ ∉ W₁
  hr₁_W₂ : r₁ ∉ W₂
  hr₂_V₁ : r₂ ∉ V₁
  hr₂_V₂ : r₂ ∉ V₂
  hr₂_W₁ : r₂ ∉ W₁
  hr₂_W₂ : r₂ ∉ W₂
  hdisj_V₁_V₂ : Disjoint V₁ V₂
  hdisj_V₁_W₁ : Disjoint V₁ W₁
  hdisj_V₁_W₂ : Disjoint V₁ W₂
  hdisj_V₂_W₁ : Disjoint V₂ W₁
  hdisj_V₂_W₂ : Disjoint V₂ W₂
  hdisj_W₁_W₂ : Disjoint W₁ W₂
  hcover : ∀ v : Fin (k + 1), v = r₁ ∨ v = r₂ ∨ v ∈ V₁ ∨ v ∈ V₂ ∨ v ∈ W₁ ∨ v ∈ W₂
  hcard : V₁.card + V₂.card + W₁.card + W₂.card + 2 = k + 1
  hV₁'_sub : V₁' ⊆ V₁
  hV₂'_sub : V₂' ⊆ V₂
  hV₁_adj : ∀ v ∈ V₁, T.Adj r₁ v
  hV₂_adj : ∀ v ∈ V₂, T.Adj r₂ v
  hpW₁_mem : ∀ w ∈ W₁, pW₁ w ∈ V₁'
  hpW₁_adj : ∀ w ∈ W₁, T.Adj (pW₁ w) w
  hpW₁_uniq : ∀ w ∈ W₁, ∀ u, T.Adj w u → u = pW₁ w
  hpW₂_mem : ∀ w ∈ W₂, pW₂ w ∈ V₂'
  hpW₂_adj : ∀ w ∈ W₂, T.Adj (pW₂ w) w
  hpW₂_uniq : ∀ w ∈ W₂, ∀ u, T.Adj w u → u = pW₂ w
  hV₁_leaf : ∀ v ∈ V₁ \ V₁', ∀ u, T.Adj v u → u = r₁
  hV₂_leaf : ∀ v ∈ V₂ \ V₂', ∀ u, T.Adj v u → u = r₂
  hV₁'_child : ∀ v ∈ V₁', ∃ w ∈ W₁, pW₁ w = v
  hV₂'_child : ∀ v ∈ V₂', ∃ w ∈ W₂, pW₂ w = v
  hV₁'_card : V₁'.card ≤ W₁.card
  hV₂'_card : V₂'.card ≤ W₂.card
  hedge : ∀ u v : Fin (k + 1), T.Adj u v →
    (u = r₁ ∧ v = r₂) ∨ (u = r₂ ∧ v = r₁) ∨
    (u = r₁ ∧ v ∈ V₁) ∨ (v = r₁ ∧ u ∈ V₁) ∨
    (u = r₂ ∧ v ∈ V₂) ∨ (v = r₂ ∧ u ∈ V₂) ∨
    (v ∈ W₁ ∧ u = pW₁ v) ∨ (u ∈ W₁ ∧ v = pW₁ u) ∨
    (v ∈ W₂ ∧ u = pW₂ v) ∨ (u ∈ W₂ ∧ v = pW₂ u)
  hwlog : 2 * (V₂.card + W₁.card) < k

private lemma build_diam5_decomp {k : ℕ}
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree)
    (r₁ r₂ : Fin (k + 1)) (hr_adj : T.Adj r₁ r₂)
    (hcov : ∀ v : Fin (k + 1), T.dist r₁ v ≤ 2 ∨ T.dist r₂ v ≤ 2)
    (hwlog : 2 * ((Finset.univ.filter fun v => T.dist r₂ v = 1 ∧ T.dist r₁ v = 2).card +
         (Finset.univ.filter fun v => T.dist r₁ v = 2 ∧ T.dist r₂ v = 3).card) < k) :
    Nonempty (Diam5Decomp T) := by
  classical
    let V₁ := Finset.univ.filter fun v => T.dist r₁ v = 1 ∧ T.dist r₂ v = 2
    let V₂ := Finset.univ.filter fun v => T.dist r₂ v = 1 ∧ T.dist r₁ v = 2
    let W₁ := Finset.univ.filter fun v => T.dist r₁ v = 2 ∧ T.dist r₂ v = 3
    let W₂ := Finset.univ.filter fun v => T.dist r₂ v = 2 ∧ T.dist r₁ v = 3
    have hreach : ∀ u v, T.Reachable u v := fun u v => hT.connected.preconnected u v
    have hdist0 : ∀ u v, T.dist u v = 0 ↔ u = v := fun u v => by
      rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
      simp [hreach u v]
    have hdist1 : ∀ u v, T.dist u v = 1 ↔ T.Adj u v := fun u v => SimpleGraph.dist_eq_one_iff_adj
    have hdiff : ∀ v, T.dist r₁ v = T.dist r₂ v + 1 ∨ T.dist r₂ v = T.dist r₁ v + 1 := fun v => by
      have := tree_dist_adj_cases hT hr_adj v
      simpa only [SimpleGraph.dist_comm] using this
    -- Key tree-separation lemma: any edge `{u, v} ≠ {r₁, r₂}` stays on the same side of `r₁ - r₂`!
    have hsame_side : ∀ u v : Fin (k + 1), T.Adj u v →
        T.dist r₁ u < T.dist r₂ u → T.dist r₂ v < T.dist r₁ v → u = r₁ ∧ v = r₂ := by
      intro u v huv hu_side hv_side
      obtain ⟨Qu, hQu, hQu_uniq⟩ := hT.existsUnique_path r₁ u
      obtain ⟨Pv, hPv, hPv_uniq⟩ := hT.existsUnique_path r₁ v
      obtain ⟨Pv₂, hPv₂, _⟩ := hT.existsUnique_path r₂ v
      have hQu_len : Qu.length = T.dist r₁ u := tree_path_length_eq_dist hT Qu hQu
      have hPv_len : Pv.length = T.dist r₁ v := tree_path_length_eq_dist hT Pv hPv
      have hPv₂_len : Pv₂.length = T.dist r₂ v := tree_path_length_eq_dist hT Pv₂ hPv₂
      -- `r₁ ∉ Pv₂.support` (otherwise `T.dist r₁ v < T.dist r₂ v`), so `cons hr_adj Pv₂ = Pv`, hence `r₂ ∈ Pv.support`!
      have hr₁_not_Pv₂ : r₁ ∉ Pv₂.support := by
        intro hmem
        have hle : T.dist r₁ v ≤ (Pv₂.dropUntil r₁ hmem).length := SimpleGraph.dist_le _
        have hs := congrArg SimpleGraph.Walk.length (Pv₂.take_spec hmem)
        rw [SimpleGraph.Walk.length_append] at hs
        omega
      have hPv_eq : SimpleGraph.Walk.cons hr_adj Pv₂ = Pv :=
        hPv_uniq _ (SimpleGraph.Walk.IsPath.cons hPv₂ hr₁_not_Pv₂)
      have hr₂_in_Pv : r₂ ∈ Pv.support := by
        rw [← hPv_eq]; simp
      -- `r₂ ∉ Qu.support` (otherwise `T.dist r₂ u < T.dist r₁ u`)!
      have hr₂_not_Qu : r₂ ∉ Qu.support := by
        intro hmem
        have hle : T.dist r₂ u ≤ (Qu.dropUntil r₂ hmem).length := SimpleGraph.dist_le _
        have hs := congrArg SimpleGraph.Walk.length (Qu.take_spec hmem)
        rw [SimpleGraph.Walk.length_append] at hs
        have hpos : 0 < (Qu.takeUntil r₂ hmem).length := by
          cases h : Qu.takeUntil r₂ hmem with
          | nil => exact absurd rfl (T.ne_of_adj hr_adj)
          | cons _ _ => simp
        omega
      -- `v ∉ Qu.support` (otherwise `Qu.takeUntil v = Pv`, so `r₂ ∈ Qu.support`, contradiction!)
      have hv_not_Qu : v ∉ Qu.support := by
        intro hvQ
        have heq : Qu.takeUntil v hvQ = Pv := hPv_uniq _ (hQu.takeUntil hvQ)
        exact hr₂_not_Qu (Qu.support_takeUntil_subset_support hvQ (heq.symm ▸ hr₂_in_Pv))
      -- Hence `Qu.concat huv = Pv`, so `r₂ ∈ (Qu.concat huv).support`, forcing `r₂ = v`!
      have hcat_eq : Qu.concat huv = Pv := hPv_uniq _ (hQu.concat hv_not_Qu huv)
      have hr₂_mem := hcat_eq.symm ▸ hr₂_in_Pv
      rw [SimpleGraph.Walk.support_concat] at hr₂_mem
      simp only [List.mem_append, List.mem_singleton] at hr₂_mem
      have hvr₂ : v = r₂ := (hr₂_mem.resolve_left hr₂_not_Qu).symm
      have hur₁ : u = r₁ := by
        have hlen := congrArg SimpleGraph.Walk.length hcat_eq
        rw [SimpleGraph.Walk.length_concat, hQu_len, hPv_len, hvr₂, (hdist1 r₁ r₂).mpr hr_adj] at hlen
        exact ((hdist0 r₁ u).mp (by omega)).symm
      exact ⟨hur₁, hvr₂⟩
    have h6 : ∀ v : Fin (k + 1), v = r₁ ∨ v = r₂ ∨ v ∈ V₁ ∨ v ∈ V₂ ∨ v ∈ W₁ ∨ v ∈ W₂ := by
      intro v
      have h1 := hcov v
      have h2 := hdiff v
      by_cases hd1 : T.dist r₁ v = 0
      · left; exact ((hdist0 r₁ v).mp hd1).symm
      · by_cases hd2 : T.dist r₂ v = 0
        · right; left; exact ((hdist0 r₂ v).mp hd2).symm
        · rcases h2 with h2 | h2 <;> rcases h1 with h1 | h1
          · right; right; right; left; simp only [V₂, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · by_cases hd21 : T.dist r₂ v = 1
            · right; right; right; left; simp only [V₂, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            · right; right; right; right; right; simp only [W₂, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · by_cases hd11 : T.dist r₁ v = 1
            · right; right; left; simp only [V₁, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            · right; right; right; right; left; simp only [W₁, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · right; right; left; simp only [V₁, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    -- Parent of `w ∈ W₁` (unique neighbor with `dist r₁ = 1`):
    have hW₁_par : ∀ w ∈ W₁, ∃! p : Fin (k + 1), T.Adj p w ∧ p ∈ V₁ := by
      intro w hw
      simp only [W₁, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨P, hP, hP_uniq⟩ := hT.existsUnique_path r₁ w
      have hPlen : P.length = 2 := by rw [tree_path_length_eq_dist hT P hP]; exact hw.1
      cases P with
      | nil => simp at hPlen
      | @cons _ p _ hr₁p P' =>
        cases P' with
        | nil => simp at hPlen
        | @cons _ w' _ hpw P'' =>
          cases P'' with
          | nil =>
            have hpV₁ : p ∈ V₁ := by
              have h1 : T.dist r₁ p = 1 := (hdist1 r₁ p).mpr hr₁p
              have h2 := hdiff p
              have hne : p ≠ r₂ := by
                intro hpr₂
                have : T.dist r₂ w = 1 := (hdist1 r₂ w).mpr (hpr₂ ▸ hpw)
                omega
              have hd2ne0 : T.dist r₂ p ≠ 0 := fun h => hne ((hdist0 r₂ p).mp h).symm
              simp only [V₁, Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            refine ⟨p, ⟨hpw, hpV₁⟩, fun q ⟨hqw, hqV₁⟩ => ?_⟩
            simp only [V₁, Finset.mem_filter, Finset.mem_univ, true_and] at hqV₁
            have hr₁q : T.Adj r₁ q := (hdist1 r₁ q).mp hqV₁.1
            have hq_path : (SimpleGraph.Walk.cons hr₁q (SimpleGraph.Walk.cons hqw SimpleGraph.Walk.nil)).IsPath := by
              rw [SimpleGraph.Walk.isPath_def]
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
                List.mem_cons, List.not_mem_nil, or_false, not_or]
              refine ⟨⟨T.ne_of_adj hr₁q, fun h => by rw [h, SimpleGraph.dist_self] at hw; omega⟩,
                T.ne_of_adj hqw, by simp⟩
            have heq := hP_uniq _ hq_path
            have hgv := congrArg (fun W => W.getVert 1) heq
            simpa using hgv
          | cons _ _ => simp at hPlen
    have hW₂_par : ∀ w ∈ W₂, ∃! p : Fin (k + 1), T.Adj p w ∧ p ∈ V₂ := by
      intro w hw
      simp only [W₂, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨P, hP, hP_uniq⟩ := hT.existsUnique_path r₂ w
      have hPlen : P.length = 2 := by rw [tree_path_length_eq_dist hT P hP]; exact hw.1
      cases P with
      | nil => simp at hPlen
      | @cons _ p _ hr₂p P' =>
        cases P' with
        | nil => simp at hPlen
        | @cons _ w' _ hpw P'' =>
          cases P'' with
          | nil =>
            have hpV₂ : p ∈ V₂ := by
              have h1 : T.dist r₂ p = 1 := (hdist1 r₂ p).mpr hr₂p
              have h2 := hdiff p
              have hne : p ≠ r₁ := by
                intro hpr₁
                have : T.dist r₁ w = 1 := (hdist1 r₁ w).mpr (hpr₁ ▸ hpw)
                omega
              have hd1ne0 : T.dist r₁ p ≠ 0 := fun h => hne ((hdist0 r₁ p).mp h).symm
              simp only [V₂, Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            refine ⟨p, ⟨hpw, hpV₂⟩, fun q ⟨hqw, hqV₂⟩ => ?_⟩
            simp only [V₂, Finset.mem_filter, Finset.mem_univ, true_and] at hqV₂
            have hr₂q : T.Adj r₂ q := (hdist1 r₂ q).mp hqV₂.1
            have hq_path : (SimpleGraph.Walk.cons hr₂q (SimpleGraph.Walk.cons hqw SimpleGraph.Walk.nil)).IsPath := by
              rw [SimpleGraph.Walk.isPath_def]
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
                List.mem_cons, List.not_mem_nil, or_false, not_or]
              refine ⟨⟨T.ne_of_adj hr₂q, fun h => by rw [h, SimpleGraph.dist_self] at hw; omega⟩,
                T.ne_of_adj hqw, by simp⟩
            have heq := hP_uniq _ hq_path
            have hgv := congrArg (fun W => W.getVert 1) heq
            simpa using hgv
          | cons _ _ => simp at hPlen
    let pW₁ : Fin (k + 1) → Fin (k + 1) := fun w =>
      if hw : w ∈ W₁ then (hW₁_par w hw).choose else r₁
    let pW₂ : Fin (k + 1) → Fin (k + 1) := fun w =>
      if hw : w ∈ W₂ then (hW₂_par w hw).choose else r₂
    let V₁' := W₁.image pW₁
    let V₂' := W₂.image pW₂
    have hpW₁_spec : ∀ w ∈ W₁, T.Adj (pW₁ w) w ∧ pW₁ w ∈ V₁ := fun w hw => by
      simp only [pW₁, hw, ↓reduceDIte]
      exact (hW₁_par w hw).choose_spec.1
    have hpW₂_spec : ∀ w ∈ W₂, T.Adj (pW₂ w) w ∧ pW₂ w ∈ V₂ := fun w hw => by
      simp only [pW₂, hw, ↓reduceDIte]
      exact (hW₂_par w hw).choose_spec.1
    have hV₁'_sub : V₁' ⊆ V₁ := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      exact (hpW₁_spec w hw).2
    have hV₂'_sub : V₂' ⊆ V₂ := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      exact (hpW₂_spec w hw).2
    have hpW₁_uniq : ∀ w ∈ W₁, ∀ u, T.Adj w u → u = pW₁ w := by
      intro w hw u hwu
      have hwu1 := tree_dist_adj_cases hT hwu r₁
      have hwu2 := tree_dist_adj_cases hT hwu r₂
      simp only [W₁, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hcu := hcov u
      have hdu := hdiff u
      have hu_side : ¬ (T.dist r₂ u < T.dist r₁ u) := fun h => by
        have := hsame_side w u hwu (by omega) h
        rw [this.1, SimpleGraph.dist_self] at hw; omega
      have huV₁ : u ∈ V₁ := by
        simp only [V₁, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have huniq := (hW₁_par w (by simp [W₁, hw])).choose_spec.2 u ⟨hwu.symm, huV₁⟩
      simp only [pW₁, show w ∈ W₁ by simp [W₁, hw], ↓reduceDIte]
      exact huniq
    have hpW₂_uniq : ∀ w ∈ W₂, ∀ u, T.Adj w u → u = pW₂ w := by
      intro w hw u hwu
      have hwu1 := tree_dist_adj_cases hT hwu r₁
      have hwu2 := tree_dist_adj_cases hT hwu r₂
      simp only [W₂, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hcu := hcov u
      have hdu := hdiff u
      have hu_side : ¬ (T.dist r₁ u < T.dist r₂ u) := fun h => by
        have := hsame_side u w hwu.symm h (by omega)
        rw [this.2, SimpleGraph.dist_self] at hw; omega
      have huV₂ : u ∈ V₂ := by
        simp only [V₂, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have huniq := (hW₂_par w (by simp [W₂, hw])).choose_spec.2 u ⟨hwu.symm, huV₂⟩
      simp only [pW₂, show w ∈ W₂ by simp [W₂, hw], ↓reduceDIte]
      exact huniq
    have hdisj_V₁_V₂ : Disjoint V₁ V₂ := Finset.disjoint_left.mpr fun v h1 h2 => by
      simp only [V₁, V₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hdisj_V₁_W₁ : Disjoint V₁ W₁ := Finset.disjoint_left.mpr fun v h1 h2 => by
      simp only [V₁, W₁, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hdisj_V₁_W₂ : Disjoint V₁ W₂ := Finset.disjoint_left.mpr fun v h1 h2 => by
      simp only [V₁, W₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hdisj_V₂_W₁ : Disjoint V₂ W₁ := Finset.disjoint_left.mpr fun v h1 h2 => by
      simp only [V₂, W₁, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hdisj_V₂_W₂ : Disjoint V₂ W₂ := Finset.disjoint_left.mpr fun v h1 h2 => by
      simp only [V₂, W₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hdisj_W₁_W₂ : Disjoint W₁ W₂ := Finset.disjoint_left.mpr fun v h1 h2 => by
      simp only [W₁, W₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hr₁_V₁ : r₁ ∉ V₁ := by simp [V₁]
    have hr₁_V₂ : r₁ ∉ V₂ := by simp [V₂]
    have hr₁_W₁ : r₁ ∉ W₁ := by simp [W₁]
    have hr₁_W₂ : r₁ ∉ W₂ := by simp [W₂]
    have hr₂_V₁ : r₂ ∉ V₁ := by simp [V₁]
    have hr₂_V₂ : r₂ ∉ V₂ := by simp [V₂]
    have hr₂_W₁ : r₂ ∉ W₁ := by simp [W₁]
    have hr₂_W₂ : r₂ ∉ W₂ := by simp [W₂]
    have hcard : V₁.card + V₂.card + W₁.card + W₂.card + 2 = k + 1 := by
      have hunion : ({r₁, r₂} : Finset (Fin (k + 1))) ∪ (V₁ ∪ V₂ ∪ W₁ ∪ W₂) = Finset.univ := by
        ext v; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ,
          iff_true]
        rcases h6 v with h | h | h | h | h | h <;> tauto
      have hcard_u : (({r₁, r₂} : Finset (Fin (k + 1))) ∪ (V₁ ∪ V₂ ∪ W₁ ∪ W₂)).card = k + 1 := by
        rw [hunion]; simp
      have hd1 : Disjoint ({r₁, r₂} : Finset (Fin (k + 1))) (V₁ ∪ V₂ ∪ W₁ ∪ W₂) := by
        rw [Finset.disjoint_left]
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        simp only [Finset.mem_union, not_or]
        rcases hv with rfl | rfl <;> exact ⟨⟨⟨by assumption, by assumption⟩, by assumption⟩, by assumption⟩
      rw [Finset.card_union_of_disjoint hd1, Finset.card_pair (T.ne_of_adj hr_adj),
          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_left.mpr ⟨hdisj_V₁_W₂, hdisj_V₂_W₂⟩, hdisj_W₁_W₂⟩),
          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_V₁_W₁, hdisj_V₂_W₁⟩),
          Finset.card_union_of_disjoint hdisj_V₁_V₂] at hcard_u
      omega
    have hedge : ∀ u v : Fin (k + 1), T.Adj u v →
        (u = r₁ ∧ v = r₂) ∨ (u = r₂ ∧ v = r₁) ∨
        (u = r₁ ∧ v ∈ V₁) ∨ (v = r₁ ∧ u ∈ V₁) ∨
        (u = r₂ ∧ v ∈ V₂) ∨ (v = r₂ ∧ u ∈ V₂) ∨
        (v ∈ W₁ ∧ u = pW₁ v) ∨ (u ∈ W₁ ∧ v = pW₁ u) ∨
        (v ∈ W₂ ∧ u = pW₂ v) ∨ (u ∈ W₂ ∧ v = pW₂ u) := by
      intro u v huv
      have hd1 := tree_dist_adj_cases hT huv r₁
      have hd2 := tree_dist_adj_cases hT huv r₂
      rcases h6 u with hu1 | hu2 | hu | hu | hu | hu
      · rcases h6 v with hv1 | hv2 | hv | hv | hv | hv
        · exact absurd (hu1 ▸ hv1 ▸ huv) (T.loopless.irrefl _)
        · exact Or.inl ⟨hu1, hv2⟩
        · exact Or.inr (Or.inr (Or.inl ⟨hu1, hv⟩))
        · simp only [V₂, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          have := (hdist1 r₁ v).mpr (hu1 ▸ huv); omega
        · simp only [W₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          have := (hdist1 r₁ v).mpr (hu1 ▸ huv); omega
        · simp only [W₂, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          have := (hdist1 r₁ v).mpr (hu1 ▸ huv); omega
      · rcases h6 v with hv1 | hv2 | hv | hv | hv | hv
        · exact Or.inr (Or.inl ⟨hu2, hv1⟩)
        · exact absurd (hu2 ▸ hv2 ▸ huv) (T.loopless.irrefl _)
        · simp only [V₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          have := (hdist1 r₂ v).mpr (hu2 ▸ huv); omega
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu2, hv⟩))))
        · simp only [W₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          have := (hdist1 r₂ v).mpr (hu2 ▸ huv); omega
        · simp only [W₂, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          have := (hdist1 r₂ v).mpr (hu2 ▸ huv); omega
      · rcases h6 v with hv1 | hv2 | hv | hv | hv | hv
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hv1, hu⟩)))
        · simp only [V₁, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          have := (hdist1 r₂ u).mpr (hv2 ▸ huv.symm); omega
        · simp only [V₁, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv; omega
        · simp only [V₁, V₂, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
          have := hsame_side u v huv (by omega) (by omega)
          rw [this.1, SimpleGraph.dist_self] at hu; omega
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hpW₁_uniq v hv u huv.symm⟩))))))
        · simp only [V₁, W₂, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv; omega
      · rcases h6 v with hv1 | hv2 | hv | hv | hv | hv
        · simp only [V₂, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          have := (hdist1 r₁ u).mpr (hv1 ▸ huv.symm); omega
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv2, hu⟩)))))
        · simp only [V₁, V₂, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
          have := hsame_side v u huv.symm (by omega) (by omega)
          rw [this.1, SimpleGraph.dist_self] at hv; omega
        · simp only [V₂, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv; omega
        · simp only [V₂, W₁, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv; omega
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hpW₂_uniq v hv u huv.symm⟩))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, hpW₁_uniq u hu v huv⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hu, hpW₂_uniq u hu v huv⟩))))))))
    have hV₁_leaf : ∀ v ∈ V₁ \ V₁', ∀ u, T.Adj v u → u = r₁ := by
      intro v hv u hvu
      rw [Finset.mem_sdiff] at hv
      have hd1 := tree_dist_adj_cases hT hvu r₁
      have hd2 := tree_dist_adj_cases hT hvu r₂
      have hv1 := (Finset.mem_filter.mp hv.1).2
      have hcu := hcov u
      have hdu := hdiff u
      by_cases hu0 : T.dist r₁ u = 0
      · exact ((hdist0 r₁ u).mp hu0).symm
      · exfalso
        have hu_side : ¬ (T.dist r₂ u < T.dist r₁ u) := fun h => by
          have := hsame_side v u hvu (by omega) h
          rw [this.1, SimpleGraph.dist_self] at hv1; omega
        have huW₁ : u ∈ W₁ := by
          simp only [W₁, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hvp : v = pW₁ u := hpW₁_uniq u huW₁ v hvu.symm
        exact hv.2 (hvp ▸ Finset.mem_image_of_mem pW₁ huW₁)
    have hV₂_leaf : ∀ v ∈ V₂ \ V₂', ∀ u, T.Adj v u → u = r₂ := by
      intro v hv u hvu
      rw [Finset.mem_sdiff] at hv
      have hd1 := tree_dist_adj_cases hT hvu r₁
      have hd2 := tree_dist_adj_cases hT hvu r₂
      have hv2 := (Finset.mem_filter.mp hv.1).2
      have hcu := hcov u
      have hdu := hdiff u
      by_cases hu0 : T.dist r₂ u = 0
      · exact ((hdist0 r₂ u).mp hu0).symm
      · exfalso
        have hu_side : ¬ (T.dist r₁ u < T.dist r₂ u) := fun h => by
          have := hsame_side u v hvu.symm h (by omega)
          rw [this.2, SimpleGraph.dist_self] at hv2; omega
        have huW₂ : u ∈ W₂ := by
          simp only [W₂, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hvp : v = pW₂ u := hpW₂_uniq u huW₂ v hvu.symm
        exact hv.2 (hvp ▸ Finset.mem_image_of_mem pW₂ huW₂)
    refine ⟨⟨r₁, r₂, hr_adj, V₁, V₂, W₁, W₂, V₁', V₂', pW₁, pW₂,
      T.ne_of_adj hr_adj, hr₁_V₁, hr₁_V₂, hr₁_W₁, hr₁_W₂, hr₂_V₁, hr₂_V₂, hr₂_W₁, hr₂_W₂,
      hdisj_V₁_V₂, hdisj_V₁_W₁, hdisj_V₁_W₂, hdisj_V₂_W₁, hdisj_V₂_W₂, hdisj_W₁_W₂,
      h6, hcard, hV₁'_sub, hV₂'_sub,
      fun v hv => (hdist1 r₁ v).mp (by simp only [V₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv; exact hv.1),
      fun v hv => (hdist1 r₂ v).mp (by simp only [V₂, Finset.mem_filter, Finset.mem_univ, true_and] at hv; exact hv.1),
      fun w hw => Finset.mem_image_of_mem pW₁ hw,
      fun w hw => (hpW₁_spec w hw).1,
      hpW₁_uniq,
      fun w hw => Finset.mem_image_of_mem pW₂ hw,
      fun w hw => (hpW₂_spec w hw).1,
      hpW₂_uniq,
      hV₁_leaf,
      hV₂_leaf,
      fun v hv => Finset.mem_image.mp hv,
      fun v hv => Finset.mem_image.mp hv,
      Finset.card_image_le,
      Finset.card_image_le,
      hedge,
      hwlog⟩⟩

lemma exists_diam5_decomp {k : ℕ} (hk : 1 ≤ k)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree)
    (hdiam : ∀ u v : Fin (k + 1), T.dist u v ≤ 5) :
    Nonempty (Diam5Decomp T) := by
  classical
  -- Now pick a central edge `(r₁, r₂)` and choose the orientation satisfying `hwlog`!
  obtain ⟨r₁, r₂, hr_adj, hcov⟩ := exists_central_edge hk T hT hdiam
  let V₁ := Finset.univ.filter fun v => T.dist r₁ v = 1 ∧ T.dist r₂ v = 2
  let V₂ := Finset.univ.filter fun v => T.dist r₂ v = 1 ∧ T.dist r₁ v = 2
  let W₁ := Finset.univ.filter fun v => T.dist r₁ v = 2 ∧ T.dist r₂ v = 3
  let W₂ := Finset.univ.filter fun v => T.dist r₂ v = 2 ∧ T.dist r₁ v = 3
  have hsum : (V₂.card + W₁.card) + (V₁.card + W₂.card) < k := by
    -- All four sets are pairwise disjoint and avoid `{r₁, r₂}`, so their sum is `≤ k - 1 < k`.
    have hdisj : Disjoint (V₁ ∪ V₂ ∪ W₁ ∪ W₂) ({r₁, r₂} : Finset (Fin (k + 1))) := by
      rw [Finset.disjoint_right]
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [Finset.mem_union, V₁, V₂, W₁, W₂, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or]
      rcases hv with rfl | rfl <;> simp
    have hle : (V₁ ∪ V₂ ∪ W₁ ∪ W₂).card + ({r₁, r₂} : Finset (Fin (k + 1))).card ≤ k + 1 := by
      rw [← Finset.card_union_of_disjoint hdisj]
      simpa using Finset.card_le_univ ((V₁ ∪ V₂ ∪ W₁ ∪ W₂) ∪ ({r₁, r₂} : Finset (Fin (k + 1))))
    rw [Finset.card_pair (T.ne_of_adj hr_adj)] at hle
    have h12 : Disjoint V₁ V₂ := Finset.disjoint_left.mpr fun v h1 h2 => by
      simp only [V₁, V₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have h13 : Disjoint V₁ W₁ := Finset.disjoint_left.mpr fun v h1 h2 => by
      simp only [V₁, W₁, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have h23 : Disjoint V₂ W₁ := Finset.disjoint_left.mpr fun v h1 h2 => by
      simp only [V₂, W₁, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have h14 : Disjoint V₁ W₂ := Finset.disjoint_left.mpr fun v h1 h2 => by
      simp only [V₁, W₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have h24 : Disjoint V₂ W₂ := Finset.disjoint_left.mpr fun v h1 h2 => by
      simp only [V₂, W₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have h34 : Disjoint W₁ W₂ := Finset.disjoint_left.mpr fun v h1 h2 => by
      simp only [W₁, W₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨h14, h24⟩, h34⟩),
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
        Finset.card_union_of_disjoint h12] at hle
    omega
  by_cases h : 2 * (V₂.card + W₁.card) < k
  · exact build_diam5_decomp T hT r₁ r₂ hr_adj hcov h
  · exact build_diam5_decomp T hT r₂ r₁ hr_adj.symm (fun v => (hcov v).symm) (by
      change 2 * (V₁.card + W₂.card) < k; omega)

end TreeDecomp

/-! ## Section 4: Piguet–Stein (2008) Theorem 1 (`lks_diam_le_5`) -/

section PiguetStein

/-- Unifying leaf-extension wrapper for all 6 partial embeddings in Piguet–Stein (2008). -/
lemma copy_of_diam5_partial {n k : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Finset (Fin n)) (hL : ∀ v ∈ L, k ≤ G.degree v)
    (T : SimpleGraph (Fin (k + 1))) (D : Diam5Decomp T)
    (U₁ U₂ U₃ U₄ : Finset (Fin (k + 1)))
    (hU₁_sub : U₁ ⊆ D.V₁) (hU₁_sup : D.V₁' ⊆ U₁)
    (hU₂_sub : U₂ ⊆ D.V₂) (hU₂_sup : D.V₂' ⊆ U₂)
    (hU₃_sub : U₃ ⊆ D.W₁) (hU₄_sub : U₄ ⊆ D.W₂)
    (φ : Fin (k + 1) → Fin n)
    (hφ_inj : Set.InjOn φ (({D.r₁, D.r₂} ∪ U₁ ∪ U₂ ∪ U₃ ∪ U₄ : Finset (Fin (k + 1))) : Set _))
    (hφ_r : G.Adj (φ D.r₁) (φ D.r₂))
    (hφ_U₁ : ∀ v ∈ U₁, G.Adj (φ D.r₁) (φ v))
    (hφ_U₂ : ∀ v ∈ U₂, G.Adj (φ D.r₂) (φ v))
    (hφ_U₃ : ∀ w ∈ U₃, G.Adj (φ (D.pW₁ w)) (φ w))
    (hφ_U₄ : ∀ w ∈ U₄, G.Adj (φ (D.pW₂ w)) (φ w))
    (hL_r₁ : (D.V₁ \ U₁).Nonempty → φ D.r₁ ∈ L)
    (hL_r₂ : (D.V₂ \ U₂).Nonempty → φ D.r₂ ∈ L)
    (hL_W₁ : ∀ w ∈ D.W₁ \ U₃, φ (D.pW₁ w) ∈ L)
    (hL_W₂ : ∀ w ∈ D.W₂ \ U₄, φ (D.pW₂ w) ∈ L) :
    Nonempty (T.Copy G) := by
  classical
  let K : Finset (Fin (k + 1)) := {D.r₁, D.r₂} ∪ U₁ ∪ U₂ ∪ U₃ ∪ U₄
  let M : Finset (Fin (k + 1)) := Finset.univ \ K
  have hUK : Finset.univ \ M = K := by
    ext v; simp [M]
  have hM_mem : ∀ x ∈ M, x ∈ D.V₁ \ U₁ ∨ x ∈ D.V₂ \ U₂ ∨ x ∈ D.W₁ \ U₃ ∨ x ∈ D.W₂ \ U₄ := by
    intro x hx
    simp only [M, K, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rcases D.hcover x with h | h | h | h | h | h
    · exact absurd h hx.1.1.1.1.1
    · exact absurd h hx.1.1.1.1.2
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨h, hx.1.1.1.2⟩)
    · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨h, hx.1.1.2⟩))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨h, hx.1.2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨h, hx.2⟩)))
  let parent : Fin (k + 1) → Fin (k + 1) := fun x =>
    if x ∈ D.V₁ then D.r₁
    else if x ∈ D.V₂ then D.r₂
    else if x ∈ D.W₁ then D.pW₁ x
    else D.pW₂ x
  refine extend_leaves G T M parent ?_ ?_ ?_ φ (hUK.symm ▸ hφ_inj) ?_ ?_
  · intro x hx
    simp only [M, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
    rcases hM_mem x hx with h | h | h | h
    · have h1 := (Finset.mem_sdiff.mp h).1
      simp only [parent, h1, ↓reduceIte, K, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · have h1 := (Finset.mem_sdiff.mp h).1
      have hnot1 : x ∉ D.V₁ := Finset.disjoint_right.mp D.hdisj_V₁_V₂ h1
      simp only [parent, hnot1, h1, ↓reduceIte, K, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · have h1 := (Finset.mem_sdiff.mp h).1
      have hnot1 : x ∉ D.V₁ := Finset.disjoint_right.mp D.hdisj_V₁_W₁ h1
      have hnot2 : x ∉ D.V₂ := Finset.disjoint_right.mp D.hdisj_V₂_W₁ h1
      simp only [parent, hnot1, hnot2, h1, ↓reduceIte, K, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      have hp : D.pW₁ x ∈ U₁ := hU₁_sup (D.hpW₁_mem x h1)
      tauto
    · have h1 := (Finset.mem_sdiff.mp h).1
      have hnot1 : x ∉ D.V₁ := Finset.disjoint_right.mp D.hdisj_V₁_W₂ h1
      have hnot2 : x ∉ D.V₂ := Finset.disjoint_right.mp D.hdisj_V₂_W₂ h1
      have hnot3 : x ∉ D.W₁ := Finset.disjoint_right.mp D.hdisj_W₁_W₂ h1
      simp only [parent, hnot1, hnot2, hnot3, ↓reduceIte, K, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      have hp : D.pW₂ x ∈ U₂ := hU₂_sup (D.hpW₂_mem x h1)
      tauto
  · intro x hx
    rcases hM_mem x hx with h | h | h | h
    · have h1 := (Finset.mem_sdiff.mp h).1
      simp only [parent, h1, ↓reduceIte]; exact (D.hV₁_adj x h1).symm
    · have h1 := (Finset.mem_sdiff.mp h).1
      have hnot1 : x ∉ D.V₁ := Finset.disjoint_right.mp D.hdisj_V₁_V₂ h1
      simp only [parent, hnot1, h1, ↓reduceIte]; exact (D.hV₂_adj x h1).symm
    · have h1 := (Finset.mem_sdiff.mp h).1
      have hnot1 : x ∉ D.V₁ := Finset.disjoint_right.mp D.hdisj_V₁_W₁ h1
      have hnot2 : x ∉ D.V₂ := Finset.disjoint_right.mp D.hdisj_V₂_W₁ h1
      simp only [parent, hnot1, hnot2, h1, ↓reduceIte]; exact (D.hpW₁_adj x h1).symm
    · have h1 := (Finset.mem_sdiff.mp h).1
      have hnot1 : x ∉ D.V₁ := Finset.disjoint_right.mp D.hdisj_V₁_W₂ h1
      have hnot2 : x ∉ D.V₂ := Finset.disjoint_right.mp D.hdisj_V₂_W₂ h1
      have hnot3 : x ∉ D.W₁ := Finset.disjoint_right.mp D.hdisj_W₁_W₂ h1
      simp only [parent, hnot1, hnot2, hnot3, ↓reduceIte]; exact (D.hpW₂_adj x h1).symm
  · intro x hx w hxw
    rcases hM_mem x hx with h | h | h | h
    · rw [Finset.mem_sdiff] at h
      simp only [parent, h.1, ↓reduceIte]
      exact D.hV₁_leaf x (Finset.mem_sdiff.mpr ⟨h.1, fun h' => h.2 (hU₁_sup h')⟩) w hxw
    · rw [Finset.mem_sdiff] at h
      have hnot1 : x ∉ D.V₁ := Finset.disjoint_right.mp D.hdisj_V₁_V₂ h.1
      simp only [parent, hnot1, h.1, ↓reduceIte]
      exact D.hV₂_leaf x (Finset.mem_sdiff.mpr ⟨h.1, fun h' => h.2 (hU₂_sup h')⟩) w hxw
    · rw [Finset.mem_sdiff] at h
      have hnot1 : x ∉ D.V₁ := Finset.disjoint_right.mp D.hdisj_V₁_W₁ h.1
      have hnot2 : x ∉ D.V₂ := Finset.disjoint_right.mp D.hdisj_V₂_W₁ h.1
      simp only [parent, hnot1, hnot2, h.1, ↓reduceIte]
      exact D.hpW₁_uniq x h.1 w hxw
    · rw [Finset.mem_sdiff] at h
      have hnot1 : x ∉ D.V₁ := Finset.disjoint_right.mp D.hdisj_V₁_W₂ h.1
      have hnot2 : x ∉ D.V₂ := Finset.disjoint_right.mp D.hdisj_V₂_W₂ h.1
      have hnot3 : x ∉ D.W₁ := Finset.disjoint_right.mp D.hdisj_W₁_W₂ h.1
      simp only [parent, hnot1, hnot2, hnot3, ↓reduceIte]
      exact D.hpW₂_uniq x h.1 w hxw
  · rw [hUK]
    intro u hu v hv huv
    have hK_mem : ∀ z ∈ K,
        (z ∈ D.V₁ → z ∈ U₁) ∧ (z ∈ D.V₂ → z ∈ U₂) ∧
        (z ∈ D.W₁ → z ∈ U₃) ∧ (z ∈ D.W₂ → z ∈ U₄) := by
      intro z hz
      simp only [K, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rcases hz with ((((rfl | rfl) | h1) | h2) | h3) | h4
        · exact absurd h D.hr₁_V₁
        · exact absurd h D.hr₂_V₁
        · exact h1
        · exact absurd h (Finset.disjoint_right.mp D.hdisj_V₁_V₂ (hU₂_sub h2))
        · exact absurd h (Finset.disjoint_right.mp D.hdisj_V₁_W₁ (hU₃_sub h3))
        · exact absurd h (Finset.disjoint_right.mp D.hdisj_V₁_W₂ (hU₄_sub h4))
      · rcases hz with ((((rfl | rfl) | h1) | h2) | h3) | h4
        · exact absurd h D.hr₁_V₂
        · exact absurd h D.hr₂_V₂
        · exact absurd h (Finset.disjoint_left.mp D.hdisj_V₁_V₂ (hU₁_sub h1))
        · exact h2
        · exact absurd h (Finset.disjoint_right.mp D.hdisj_V₂_W₁ (hU₃_sub h3))
        · exact absurd h (Finset.disjoint_right.mp D.hdisj_V₂_W₂ (hU₄_sub h4))
      · rcases hz with ((((rfl | rfl) | h1) | h2) | h3) | h4
        · exact absurd h D.hr₁_W₁
        · exact absurd h D.hr₂_W₁
        · exact absurd h (Finset.disjoint_left.mp D.hdisj_V₁_W₁ (hU₁_sub h1))
        · exact absurd h (Finset.disjoint_left.mp D.hdisj_V₂_W₁ (hU₂_sub h2))
        · exact h3
        · exact absurd h (Finset.disjoint_right.mp D.hdisj_W₁_W₂ (hU₄_sub h4))
      · rcases hz with ((((rfl | rfl) | h1) | h2) | h3) | h4
        · exact absurd h D.hr₁_W₂
        · exact absurd h D.hr₂_W₂
        · exact absurd h (Finset.disjoint_left.mp D.hdisj_V₁_W₂ (hU₁_sub h1))
        · exact absurd h (Finset.disjoint_left.mp D.hdisj_V₂_W₂ (hU₂_sub h2))
        · exact absurd h (Finset.disjoint_left.mp D.hdisj_W₁_W₂ (hU₃_sub h3))
        · exact h4
    rcases D.hedge u v huv with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hvV₁⟩ | ⟨rfl, huV₁⟩ |
      ⟨rfl, hvV₂⟩ | ⟨rfl, huV₂⟩ | ⟨hvW₁, rfl⟩ | ⟨huW₁, rfl⟩ |
      ⟨hvW₂, rfl⟩ | ⟨huW₂, rfl⟩
    · exact hφ_r
    · exact hφ_r.symm
    · exact hφ_U₁ v ((hK_mem v hv).1 hvV₁)
    · exact (hφ_U₁ u ((hK_mem u hu).1 huV₁)).symm
    · exact hφ_U₂ v ((hK_mem v hv).2.1 hvV₂)
    · exact (hφ_U₂ u ((hK_mem u hu).2.1 huV₂)).symm
    · exact hφ_U₃ v ((hK_mem v hv).2.2.1 hvW₁)
    · exact (hφ_U₃ u ((hK_mem u hu).2.2.1 huW₁)).symm
    · exact hφ_U₄ v ((hK_mem v hv).2.2.2 hvW₂)
    · exact (hφ_U₄ u ((hK_mem u hu).2.2.2 huW₂)).symm
  · intro x hx
    rcases hM_mem x hx with h | h | h | h
    · have h1 := (Finset.mem_sdiff.mp h).1
      have hp : parent x = D.r₁ := by simp [parent, h1]
      rw [hp]; exact hL _ (hL_r₁ ⟨x, h⟩)
    · have h1 := (Finset.mem_sdiff.mp h).1
      have hnot1 : x ∉ D.V₁ := Finset.disjoint_right.mp D.hdisj_V₁_V₂ h1
      have hp : parent x = D.r₂ := by simp [parent, hnot1, h1]
      rw [hp]; exact hL _ (hL_r₂ ⟨x, h⟩)
    · have h1 := (Finset.mem_sdiff.mp h).1
      have hnot1 : x ∉ D.V₁ := Finset.disjoint_right.mp D.hdisj_V₁_W₁ h1
      have hnot2 : x ∉ D.V₂ := Finset.disjoint_right.mp D.hdisj_V₂_W₁ h1
      have hp : parent x = D.pW₁ x := by simp [parent, hnot1, hnot2, h1]
      rw [hp]; exact hL _ (hL_W₁ x h)
    · have h1 := (Finset.mem_sdiff.mp h).1
      have hnot1 : x ∉ D.V₁ := Finset.disjoint_right.mp D.hdisj_V₁_W₂ h1
      have hnot2 : x ∉ D.V₂ := Finset.disjoint_right.mp D.hdisj_V₂_W₂ h1
      have hnot3 : x ∉ D.W₁ := Finset.disjoint_right.mp D.hdisj_W₁_W₂ h1
      have hp : parent x = D.pW₂ x := by simp [parent, hnot1, hnot2, hnot3]
      rw [hp]; exact hL _ (hL_W₂ x h)

/-- Helper: cardinality of `target \ avoid` when `avoid` is bounded. -/
lemma card_sdiff_ge {α : Type*} [DecidableEq α] (A B : Finset α) :
    A.card - B.card ≤ (A \ B).card := by
  have h := Finset.le_card_sdiff B A
  omega

/-- Helper: injectivity of piecewise map on 2 disjoint sets `U₁, U₂` plus 2 points `r₁, r₂`. -/
lemma injOn_piecewise2 {α β : Type*} [DecidableEq α] [DecidableEq β]
    {r₁ r₂ : α} (hr : r₁ ≠ r₂)
    {U₁ U₂ : Finset α}
    (hr₁_1 : r₁ ∉ U₁) (hr₁_2 : r₁ ∉ U₂)
    (hr₂_1 : r₂ ∉ U₁) (hr₂_2 : r₂ ∉ U₂)
    (h12 : Disjoint U₁ U₂)
    {u v : β} (huv : u ≠ v)
    {f₁ f₂ : α → β}
    (hf₁_inj : Set.InjOn f₁ (U₁ : Set α))
    (hf₁_av : ∀ a ∈ U₁, f₁ a ≠ u ∧ f₁ a ≠ v)
    (hf₂_inj : Set.InjOn f₂ (U₂ : Set α))
    (hf₂_av : ∀ a ∈ U₂, f₂ a ≠ u ∧ f₂ a ≠ v ∧ f₂ a ∉ U₁.image f₁) :
    Set.InjOn (fun x => if x = r₁ then u else if x = r₂ then v else if x ∈ U₁ then f₁ x else f₂ x)
      (({r₁, r₂} ∪ U₁ ∪ U₂ : Finset α) : Set α) := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with ((hx1' | hx2') | hx1) | hx2 <;>
  rcases hy with ((hy1' | hy2') | hy1) | hy2
  · exact hx1'.trans hy1'.symm
  · rw [hx1', hy2'] at hxy; simp [hr.symm] at hxy; exact absurd hxy huv
  · have hyr₁ : y ≠ r₁ := fun h => hr₁_1 (h ▸ hy1)
    have hyr₂ : y ≠ r₂ := fun h => hr₂_1 (h ▸ hy1)
    rw [hx1'] at hxy; simp [hyr₁, hyr₂, hy1] at hxy; exact absurd hxy.symm (hf₁_av y hy1).1
  · have hyr₁ : y ≠ r₁ := fun h => hr₁_2 (h ▸ hy2)
    have hyr₂ : y ≠ r₂ := fun h => hr₂_2 (h ▸ hy2)
    have hy1 : y ∉ U₁ := Finset.disjoint_right.mp h12 hy2
    rw [hx1'] at hxy; simp [hyr₁, hyr₂, hy1] at hxy; exact absurd hxy.symm (hf₂_av y hy2).1
  · rw [hx2', hy1'] at hxy; simp [hr.symm] at hxy; exact absurd hxy.symm huv
  · exact hx2'.trans hy2'.symm
  · have hyr₁ : y ≠ r₁ := fun h => hr₁_1 (h ▸ hy1)
    have hyr₂ : y ≠ r₂ := fun h => hr₂_1 (h ▸ hy1)
    rw [hx2'] at hxy; simp [hr.symm, hyr₁, hyr₂, hy1] at hxy; exact absurd hxy.symm (hf₁_av y hy1).2
  · have hyr₁ : y ≠ r₁ := fun h => hr₁_2 (h ▸ hy2)
    have hyr₂ : y ≠ r₂ := fun h => hr₂_2 (h ▸ hy2)
    have hy1 : y ∉ U₁ := Finset.disjoint_right.mp h12 hy2
    rw [hx2'] at hxy; simp [hr.symm, hyr₁, hyr₂, hy1] at hxy; exact absurd hxy.symm (hf₂_av y hy2).2.1
  · have hxr₁ : x ≠ r₁ := fun h => hr₁_1 (h ▸ hx1)
    have hxr₂ : x ≠ r₂ := fun h => hr₂_1 (h ▸ hx1)
    rw [hy1'] at hxy; simp [hxr₁, hxr₂, hx1] at hxy; exact absurd hxy (hf₁_av x hx1).1
  · have hxr₁ : x ≠ r₁ := fun h => hr₁_1 (h ▸ hx1)
    have hxr₂ : x ≠ r₂ := fun h => hr₂_1 (h ▸ hx1)
    rw [hy2'] at hxy; simp [hr.symm, hxr₁, hxr₂, hx1] at hxy; exact absurd hxy (hf₁_av x hx1).2
  · have hxr₁ : x ≠ r₁ := fun h => hr₁_1 (h ▸ hx1)
    have hxr₂ : x ≠ r₂ := fun h => hr₂_1 (h ▸ hx1)
    have hyr₁ : y ≠ r₁ := fun h => hr₁_1 (h ▸ hy1)
    have hyr₂ : y ≠ r₂ := fun h => hr₂_1 (h ▸ hy1)
    simp [hxr₁, hxr₂, hx1, hyr₁, hyr₂, hy1] at hxy
    exact hf₁_inj hx1 hy1 hxy
  · have hxr₁ : x ≠ r₁ := fun h => hr₁_1 (h ▸ hx1)
    have hxr₂ : x ≠ r₂ := fun h => hr₂_1 (h ▸ hx1)
    have hyr₁ : y ≠ r₁ := fun h => hr₁_2 (h ▸ hy2)
    have hyr₂ : y ≠ r₂ := fun h => hr₂_2 (h ▸ hy2)
    have hy1 : y ∉ U₁ := Finset.disjoint_right.mp h12 hy2
    simp [hxr₁, hxr₂, hx1, hyr₁, hyr₂, hy1] at hxy
    exact absurd (hxy ▸ Finset.mem_image_of_mem f₁ hx1) (hf₂_av y hy2).2.2
  · have hxr₁ : x ≠ r₁ := fun h => hr₁_2 (h ▸ hx2)
    have hxr₂ : x ≠ r₂ := fun h => hr₂_2 (h ▸ hx2)
    have hx1 : x ∉ U₁ := Finset.disjoint_right.mp h12 hx2
    rw [hy1'] at hxy; simp [hxr₁, hxr₂, hx1] at hxy; exact absurd hxy (hf₂_av x hx2).1
  · have hxr₁ : x ≠ r₁ := fun h => hr₁_2 (h ▸ hx2)
    have hxr₂ : x ≠ r₂ := fun h => hr₂_2 (h ▸ hx2)
    have hx1 : x ∉ U₁ := Finset.disjoint_right.mp h12 hx2
    rw [hy2'] at hxy; simp [hr.symm, hxr₁, hxr₂, hx1] at hxy; exact absurd hxy (hf₂_av x hx2).2.1
  · have hxr₁ : x ≠ r₁ := fun h => hr₁_2 (h ▸ hx2)
    have hxr₂ : x ≠ r₂ := fun h => hr₂_2 (h ▸ hx2)
    have hx1 : x ∉ U₁ := Finset.disjoint_right.mp h12 hx2
    have hyr₁ : y ≠ r₁ := fun h => hr₁_1 (h ▸ hy1)
    have hyr₂ : y ≠ r₂ := fun h => hr₂_1 (h ▸ hy1)
    simp [hxr₁, hxr₂, hx1, hyr₁, hyr₂, hy1] at hxy
    exact absurd (hxy.symm ▸ Finset.mem_image_of_mem f₁ hy1) (hf₂_av x hx2).2.2
  · have hxr₁ : x ≠ r₁ := fun h => hr₁_2 (h ▸ hx2)
    have hxr₂ : x ≠ r₂ := fun h => hr₂_2 (h ▸ hx2)
    have hx1 : x ∉ U₁ := Finset.disjoint_right.mp h12 hx2
    have hyr₁ : y ≠ r₁ := fun h => hr₁_2 (h ▸ hy2)
    have hyr₂ : y ≠ r₂ := fun h => hr₂_2 (h ▸ hy2)
    have hy1 : y ∉ U₁ := Finset.disjoint_right.mp h12 hy2
    simp [hxr₁, hxr₂, hx1, hyr₁, hyr₂, hy1] at hxy
    exact hf₂_inj hx2 hy2 hxy

set_option maxHeartbeats 1200000 in
/-- **Piguet–Stein (2008), Theorem 1**: Every graph on `n ≥ 1` vertices with at least `n / 2`
    vertices of degree at least `k ≥ 1` contains every tree on `k + 1` vertices of diameter `≤ 5`. -/
theorem lks_diam_le_5 {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (G₀ : SimpleGraph (Fin n)) [DecidableRel G₀.Adj]
    (hS₀ : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G₀.degree v).card)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree)
    (hdiam : ∀ u v : Fin (k + 1), T.dist u v ≤ 5) :
    Nonempty (T.Copy G₀) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let L₀ : Finset (Fin n) := Finset.univ.filter fun v : Fin n => k ≤ G₀.degree v
  -- Pass to `G = deleteOutside G₀ L₀`, where `S = Lᶜ` is independent and `L` is unchanged.
  let G : SimpleGraph (Fin n) := deleteOutside G₀ L₀
  suffices hcopy : Nonempty (T.Copy G) by
    obtain ⟨c⟩ := hcopy
    exact ⟨⟨⟨c.toHom.toFun, fun {u v} huv => (deleteOutside_le G₀ L₀) (c.toHom.map_rel' huv)⟩, c.injective⟩⟩
  let L : Finset (Fin n) := Finset.univ.filter fun v : Fin n => k ≤ G.degree v
  have hL_eq : L = L₀ := by
    ext v
    simp only [L, L₀, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact le_trans h (deleteOutside_degree_le G₀ L₀ v)
    · intro h; rw [deleteOutside_degree_of_mem G₀ L₀ (by simp [L₀, h])]; exact h
  let S : Finset (Fin n) := Finset.univ \ L
  have hS_indep : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := by
    intro u hu v hv
    rw [Finset.mem_sdiff, hL_eq] at hu hv
    exact deleteOutside_indep G₀ L₀ hu.2 hv.2
  have hLS_disj : Disjoint L S := Finset.disjoint_sdiff
  have hLS_union : L ∪ S = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ L)
  have hS_le_L : S.card ≤ L.card := by
    have h1 : L.card + S.card = n := by
      rw [← Finset.card_union_of_disjoint hLS_disj, hLS_union]; simp
    have h2 : n ≤ 2 * L₀.card := hS₀
    rw [hL_eq] at h1 ⊢
    omega
  -- If `S = ∅`, then every vertex has degree `≥ k`, so `copy_of_min_degree` finishes!
  by_cases hSe : S = ∅
  · refine copy_of_min_degree hn G (fun v => ?_) T hT
    have hvL : v ∈ L := by
      by_contra h
      have hvS : v ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h⟩
      rw [hSe] at hvS; exact Finset.notMem_empty v hvS
    exact (Finset.mem_filter.mp hvL).2
  have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
  -- Now assume for contradiction that `T` has no copy in `G`.
  by_contra hno
  -- Decompose `T` around a central edge `(r₁, r₂)` with `2 * (|V₂| + |W₁|) < k`.
  obtain ⟨DT⟩ := exists_diam5_decomp hk T hT hdiam
  have hP'Q : 2 * (DT.V₁'.card + DT.V₂.card) < k := by
    have := DT.hV₁'_card; have := DT.hwlog; omega
  -- Partition `V(G)` into `A, B, C, D`!
  let A : Finset (Fin n) := L.filter fun v => 2 * degIn G L v < k
  let B : Finset (Fin n) := L.filter fun v => k ≤ 2 * degIn G L v
  let C : Finset (Fin n) := S.filter fun v => k ≤ 2 * degIn G L v
  let D : Finset (Fin n) := S.filter fun v => 2 * degIn G L v < k
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun v h1 h2 => by
    simp only [A, B, Finset.mem_filter] at h1 h2; omega
  have hAB_union : A ∪ B = L := by
    ext v; simp only [A, B, Finset.mem_union, Finset.mem_filter]; constructor
    · rintro (h | h) <;> exact h.1
    · intro hv; by_cases h : 2 * degIn G L v < k <;> [left; right] <;> exact ⟨hv, by omega⟩
  have hCD_disj : Disjoint C D := Finset.disjoint_left.mpr fun v h1 h2 => by
    simp only [C, D, Finset.mem_filter] at h1 h2; omega
  have hCD_union : C ∪ D = S := by
    ext v; simp only [C, D, Finset.mem_union, Finset.mem_filter]; constructor
    · rintro (h | h) <;> exact h.1
    · intro hv; by_cases h : k ≤ 2 * degIn G L v <;> [left; right] <;> exact ⟨hv, by omega⟩
  have hA_sub_L : A ⊆ L := Finset.filter_subset _ _
  have hB_sub_L : B ⊆ L := Finset.filter_subset _ _
  have hC_sub_S : C ⊆ S := Finset.filter_subset _ _
  have hD_sub_S : D ⊆ S := Finset.filter_subset _ _
  have hL_deg : ∀ v ∈ L, k ≤ G.degree v := fun v hv => (Finset.mem_filter.mp hv).2
  have hS_deg : ∀ v ∈ S, G.degree v < k := fun v hv => by
    have h1 := (Finset.mem_sdiff.mp hv).2
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at h1
    exact h1
  have hS_degL : ∀ v ∈ S, degIn G L v = G.degree v := by
    intro v hv
    rw [← degIn_univ G v, ← hLS_union, degIn_union_of_disjoint G hLS_disj]
    have h0 : degIn G S v = 0 := by
      rw [degIn_eq_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hw; exact hS_indep v hv w hw
    omega

  -- =========================================================================
  -- CLAIM 1 (eq. 4): `B` is independent!
  -- =========================================================================
  have hB_indep : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v := by
    intro u hu v hv huv
    have huL : u ∈ L := hB_sub_L hu
    have hvL : v ∈ L := hB_sub_L hv
    have hu_deg : k ≤ 2 * degIn G L u := (Finset.mem_filter.mp hu).2
    have hv_deg : k ≤ 2 * degIn G L v := (Finset.mem_filter.mp hv).2
    have huv_ne : u ≠ v := G.ne_of_adj huv
    -- Map `V₁'` into `N_L(u) \ {u, v}`:
    obtain ⟨f₁, hf₁_t, hf₁_av, hf₁_inj⟩ := greedy_map_finset DT.V₁'
      (fun _ => G.neighborFinset u ∩ L) {u, v} (fun _ _ => by
        have h1 : ((G.neighborFinset u ∩ L) \ {u, v}).card ≥ (G.neighborFinset u ∩ L).card - 1 := by
          have hu_not : u ∉ G.neighborFinset u ∩ L := by simp [SimpleGraph.mem_neighborFinset]
          have hsub : (G.neighborFinset u ∩ L) \ {u, v} = (G.neighborFinset u ∩ L) \ {v} := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
            constructor
            · rintro ⟨hz, _, hzv⟩; exact ⟨hz, hzv⟩
            · rintro ⟨hz, hzv⟩; exact ⟨hz, fun hzu => hu_not (hzu ▸ hz), hzv⟩
          rw [hsub]
          have := Finset.le_card_sdiff {v} (G.neighborFinset u ∩ L)
          simp at this; omega
        unfold degIn at hu_deg
        omega)
    -- Map `V₂` into `N_L(v) \ ({u, v} ∪ f₁(V₁'))`:
    obtain ⟨f₂, hf₂_t, hf₂_av, hf₂_inj⟩ := greedy_map_finset DT.V₂
      (fun _ => G.neighborFinset v ∩ L) ({u, v} ∪ DT.V₁'.image f₁) (fun _ _ => by
        have hv_not : v ∉ G.neighborFinset v ∩ L := by simp [SimpleGraph.mem_neighborFinset]
        have hsub : (G.neighborFinset v ∩ L) \ ({u, v} ∪ DT.V₁'.image f₁) =
            (G.neighborFinset v ∩ L) \ (insert u (DT.V₁'.image f₁)) := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, not_or]
          constructor
          · rintro ⟨hz, ⟨hzu, _⟩, hzi⟩; exact ⟨hz, hzu, hzi⟩
          · rintro ⟨hz, hzu, hzi⟩; exact ⟨hz, ⟨hzu, fun hzv => hv_not (hzv ▸ hz)⟩, hzi⟩
        rw [hsub]
        have h1 := Finset.le_card_sdiff (insert u (DT.V₁'.image f₁)) (G.neighborFinset v ∩ L)
        have h2 : (insert u (DT.V₁'.image f₁)).card ≤ 1 + DT.V₁'.card := by
          have := Finset.card_insert_le u (DT.V₁'.image f₁)
          have := Finset.card_image_le (f := f₁) (s := DT.V₁')
          omega
        unfold degIn at hv_deg
        omega)
    let φ : Fin (k + 1) → Fin n := fun x =>
      if x = DT.r₁ then u else if x = DT.r₂ then v else if x ∈ DT.V₁' then f₁ x else f₂ x
    have hφ_inj : Set.InjOn φ (({DT.r₁, DT.r₂} ∪ DT.V₁' ∪ DT.V₂ ∪ ∅ ∪ ∅ : Finset (Fin (k + 1))) : Set _) := by
      simp only [Finset.union_empty]
      exact injOn_piecewise2 DT.hr_ne
        (fun h => DT.hr₁_V₁ (DT.hV₁'_sub h)) DT.hr₁_V₂
        (fun h => DT.hr₂_V₁ (DT.hV₁'_sub h)) DT.hr₂_V₂
        (DT.hdisj_V₁_V₂.mono_left DT.hV₁'_sub)
        huv_ne hf₁_inj (fun a ha => by
          have h := hf₁_av a ha; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h)
        hf₂_inj (fun a ha => by
          have h := hf₂_av a ha
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at h
          exact ⟨h.1.1, h.1.2, h.2⟩)
    apply hno
    refine copy_of_diam5_partial G L hL_deg T DT DT.V₁' DT.V₂ ∅ ∅ DT.hV₁'_sub (le_refl _) (le_refl _) DT.hV₂'_sub
      (Finset.empty_subset _) (Finset.empty_subset _) φ hφ_inj ?_ ?_ ?_ (by simp) (by simp) ?_ ?_ ?_ ?_
    · dsimp only [φ]; simp [DT.hr_ne.symm, huv]
    · intro x hx
      have hx1 : x ≠ DT.r₁ := fun h => DT.hr₁_V₁ (DT.hV₁'_sub (h ▸ hx))
      have hx2 : x ≠ DT.r₂ := fun h => DT.hr₂_V₁ (DT.hV₁'_sub (h ▸ hx))
      dsimp only [φ]; simp [↓reduceIte, hx1, hx2, hx]
      exact (SimpleGraph.mem_neighborFinset G u _).mp (Finset.mem_inter.mp (hf₁_t x hx)).1
    · intro x hx
      have hx1 : x ≠ DT.r₁ := fun h => DT.hr₁_V₂ (h ▸ hx)
      have hx2 : x ≠ DT.r₂ := fun h => DT.hr₂_V₂ (h ▸ hx)
      have hx3 : x ∉ DT.V₁' := Finset.disjoint_right.mp (DT.hdisj_V₁_V₂.mono_left DT.hV₁'_sub) hx
      dsimp only [φ]; simp [↓reduceIte, DT.hr_ne.symm, hx1, hx2, hx3]
      exact (SimpleGraph.mem_neighborFinset G v _).mp (Finset.mem_inter.mp (hf₂_t x hx)).1
    · intro _; dsimp only [φ]; simp; exact huL
    · intro hne; simp at hne
    · intro w hw
      rw [Finset.sdiff_empty] at hw
      have hp := DT.hpW₁_mem w hw
      have hp1 : DT.pW₁ w ≠ DT.r₁ := fun h => DT.hr₁_V₁ (DT.hV₁'_sub (h ▸ hp))
      have hp2 : DT.pW₁ w ≠ DT.r₂ := fun h => DT.hr₂_V₁ (DT.hV₁'_sub (h ▸ hp))
      dsimp only [φ]; simp [hp1, hp2, hp, ↓reduceIte]
      exact (Finset.mem_inter.mp (hf₁_t _ hp)).2
    · intro w hw
      rw [Finset.sdiff_empty] at hw
      have hp : DT.pW₂ w ∈ DT.V₂ := DT.hV₂'_sub (DT.hpW₂_mem w hw)
      have hp1 : DT.pW₂ w ≠ DT.r₁ := fun h => DT.hr₁_V₂ (h ▸ hp)
      have hp2 : DT.pW₂ w ≠ DT.r₂ := fun h => DT.hr₂_V₂ (h ▸ hp)
      have hp3 : DT.pW₂ w ∉ DT.V₁' := Finset.disjoint_right.mp (DT.hdisj_V₁_V₂.mono_left DT.hV₁'_sub) hp
      dsimp only [φ]; simp [hp1, hp2, hp3, ↓reduceIte]
      exact (Finset.mem_inter.mp (hf₂_t _ hp)).2

  -- =========================================================================
  -- CLAIM 2 (eq. 5 & 6): Let `N = {v ∈ L | ∃ b ∈ B, G.Adj v b}`.
  -- Then `N ⊆ A`, `∀ v ∈ N, 4 * deg_B(v) < k`, and `2 * |B| ≤ |N|`.
  -- =========================================================================
  let N : Finset (Fin n) := L.filter fun v => ∃ b ∈ B, G.Adj v b
  have hN_sub_A : N ⊆ A := by
    intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨b, hbB, hvb⟩ := hv.2
    have hvnotB : v ∉ B := fun hvB => hB_indep v hvB b hbB hvb
    have hvAB : v ∈ A ∪ B := hAB_union.symm ▸ hv.1
    exact (Finset.mem_union.mp hvAB).resolve_right hvnotB
  have hdegB_lt : ∀ v ∈ N, 4 * degIn G B v < k := by
    intro v hvN
    by_contra hge
    have hvL : v ∈ L := (Finset.mem_filter.mp hvN).1
    have hdeg_v : k ≤ 4 * degIn G B v := by omega
    have hV12' : 2 * (DT.V₁'.card + DT.V₂'.card) < k := by
      have := Finset.card_le_card DT.hV₂'_sub; omega
    -- Helper: if `4 * |U_a| < k` and `2 * |U_b| < k`, embedding `r_a ↦ v`, `r_b ∪ U_a` into `N_B(v)`,
    -- `U_b` into `N_L(φ(r_b)) \ {v}` contradicts `hno`!
    -- Split into `4 * |V₁'| < k` vs `4 * |V₂'| < k`:
    rcases lt_or_ge (4 * DT.V₁'.card) k with hV₁'_small | hV₁'_big
    · -- Case 2a: `4 * |V₁'| < k`!
      have hBne : (G.neighborFinset v ∩ B).Nonempty := by
        unfold degIn at hdeg_v; exact Finset.card_pos.mp (by omega)
      obtain ⟨u, hu⟩ := hBne
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu
      have huv : G.Adj v u := hu.1
      have huv_ne : v ≠ u := G.ne_of_adj huv
      have huB : u ∈ B := hu.2
      have hu_deg : k ≤ 2 * degIn G L u := (Finset.mem_filter.mp huB).2
      obtain ⟨f₁, hf₁_t, hf₁_av, hf₁_inj⟩ := greedy_map_finset DT.V₁'
        (fun _ => G.neighborFinset v ∩ B) {v, u} (fun _ _ => by
          have hv_not : v ∉ G.neighborFinset v ∩ B := by simp [SimpleGraph.mem_neighborFinset]
          have hsub : (G.neighborFinset v ∩ B) \ {v, u} = (G.neighborFinset v ∩ B) \ {u} := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
            constructor
            · rintro ⟨hz, _, hzu⟩; exact ⟨hz, hzu⟩
            · rintro ⟨hz, hzu⟩; exact ⟨hz, fun hzv => hv_not (hzv ▸ hz), hzu⟩
          rw [hsub]
          have := Finset.le_card_sdiff {u} (G.neighborFinset v ∩ B)
          simp at this; unfold degIn at hdeg_v; omega)
      -- Since `B` is independent and `f₁(V₁') ⊆ B`, `N_L(u)` is DISJOINT from `f₁(V₁')`!
      obtain ⟨f₂, hf₂_t, hf₂_av, hf₂_inj⟩ := greedy_map_finset DT.V₂'
        (fun _ => G.neighborFinset u ∩ L) ({v, u} ∪ DT.V₁'.image f₁) (fun _ _ => by
          have hsub : (G.neighborFinset u ∩ L) \ ({v, u} ∪ DT.V₁'.image f₁) =
              (G.neighborFinset u ∩ L) \ {v} := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton, not_or]
            constructor
            · rintro ⟨hz, ⟨hzv, _⟩, _⟩; exact ⟨hz, hzv⟩
            · rintro ⟨hz, hzv⟩
              refine ⟨hz, ⟨hzv, fun hzu => by simp [SimpleGraph.mem_neighborFinset] at hz; exact G.loopless.irrefl u (hzu ▸ hz.1)⟩, ?_⟩
              intro hzimg
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hzimg
              exact hB_indep u huB (f₁ a) (Finset.mem_inter.mp (hf₁_t a ha)).2
                ((SimpleGraph.mem_neighborFinset G u _).mp (Finset.mem_inter.mp hz).1)
          rw [hsub]
          have := Finset.le_card_sdiff {v} (G.neighborFinset u ∩ L)
          simp at this; unfold degIn at hu_deg; omega)
      let φ : Fin (k + 1) → Fin n := fun x =>
        if x = DT.r₁ then v else if x = DT.r₂ then u else if x ∈ DT.V₁' then f₁ x else f₂ x
      have hφ_inj : Set.InjOn φ (({DT.r₁, DT.r₂} ∪ DT.V₁' ∪ DT.V₂' ∪ ∅ ∪ ∅ : Finset (Fin (k + 1))) : Set _) := by
        simp only [Finset.union_empty]
        exact injOn_piecewise2 DT.hr_ne
          (fun h => DT.hr₁_V₁ (DT.hV₁'_sub h)) (fun h => DT.hr₁_V₂ (DT.hV₂'_sub h))
          (fun h => DT.hr₂_V₁ (DT.hV₁'_sub h)) (fun h => DT.hr₂_V₂ (DT.hV₂'_sub h))
          ((DT.hdisj_V₁_V₂.mono_left DT.hV₁'_sub).mono_right DT.hV₂'_sub)
          huv_ne hf₁_inj (fun a ha => by
            have h := hf₁_av a ha; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h)
          hf₂_inj (fun a ha => by
            have h := hf₂_av a ha
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at h
            exact ⟨h.1.1, h.1.2, h.2⟩)
      apply hno
      refine copy_of_diam5_partial G L hL_deg T DT DT.V₁' DT.V₂' ∅ ∅ DT.hV₁'_sub (le_refl _) DT.hV₂'_sub (le_refl _)
        (Finset.empty_subset _) (Finset.empty_subset _) φ hφ_inj ?_ ?_ ?_ (by simp) (by simp) ?_ ?_ ?_ ?_
      · dsimp only [φ]; simp [DT.hr_ne.symm, huv]
      · intro x hx
        have hx1 : x ≠ DT.r₁ := fun h => DT.hr₁_V₁ (DT.hV₁'_sub (h ▸ hx))
        have hx2 : x ≠ DT.r₂ := fun h => DT.hr₂_V₁ (DT.hV₁'_sub (h ▸ hx))
        dsimp only [φ]; simp [↓reduceIte, hx1, hx2, hx]
        exact (SimpleGraph.mem_neighborFinset G v _).mp (Finset.mem_inter.mp (hf₁_t x hx)).1
      · intro x hx
        have hx1 : x ≠ DT.r₁ := fun h => DT.hr₁_V₂ (DT.hV₂'_sub (h ▸ hx))
        have hx2 : x ≠ DT.r₂ := fun h => DT.hr₂_V₂ (DT.hV₂'_sub (h ▸ hx))
        have hx3 : x ∉ DT.V₁' := Finset.disjoint_right.mp ((DT.hdisj_V₁_V₂.mono_left DT.hV₁'_sub).mono_right DT.hV₂'_sub) hx
        dsimp only [φ]; simp [↓reduceIte, DT.hr_ne.symm, hx1, hx2, hx3]
        exact (SimpleGraph.mem_neighborFinset G u _).mp (Finset.mem_inter.mp (hf₂_t x hx)).1
      · intro _; dsimp only [φ]; simp; exact hvL
      · intro _; dsimp only [φ]; simp [DT.hr_ne.symm, ↓reduceIte]; exact (hB_sub_L huB)
      · intro w hw
        rw [Finset.sdiff_empty] at hw
        have hp := DT.hpW₁_mem w hw
        have hp1 : DT.pW₁ w ≠ DT.r₁ := fun h => DT.hr₁_V₁ (DT.hV₁'_sub (h ▸ hp))
        have hp2 : DT.pW₁ w ≠ DT.r₂ := fun h => DT.hr₂_V₁ (DT.hV₁'_sub (h ▸ hp))
        dsimp only [φ]; simp [hp1, hp2, hp, ↓reduceIte]
        exact (hB_sub_L (Finset.mem_inter.mp (hf₁_t _ hp)).2)
      · intro w hw
        rw [Finset.sdiff_empty] at hw
        have hp := DT.hpW₂_mem w hw
        have hp1 : DT.pW₂ w ≠ DT.r₁ := fun h => DT.hr₁_V₂ (DT.hV₂'_sub (h ▸ hp))
        have hp2 : DT.pW₂ w ≠ DT.r₂ := fun h => DT.hr₂_V₂ (DT.hV₂'_sub (h ▸ hp))
        have hp3 : DT.pW₂ w ∉ DT.V₁' := Finset.disjoint_right.mp ((DT.hdisj_V₁_V₂.mono_left DT.hV₁'_sub).mono_right DT.hV₂'_sub) hp
        dsimp only [φ]; simp [hp1, hp2, hp3, ↓reduceIte]
        exact (Finset.mem_inter.mp (hf₂_t _ hp)).2
    · -- Case 2b: `4 * |V₂'| < k`! (Symmetric: map `r₂ ↦ v`, `r₁ ↦ u ∈ N_B(v)`, `V₂'` into `N_B(v)`, `V₁'` into `N_L(u)`!)
      have hV₂'_small : 4 * DT.V₂'.card < k := by omega
      have hBne : (G.neighborFinset v ∩ B).Nonempty := by
        unfold degIn at hdeg_v; exact Finset.card_pos.mp (by omega)
      obtain ⟨u, hu⟩ := hBne
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu
      have huv : G.Adj u v := hu.1.symm
      have huv_ne : u ≠ v := G.ne_of_adj huv
      have huB : u ∈ B := hu.2
      have hu_deg : k ≤ 2 * degIn G L u := (Finset.mem_filter.mp huB).2
      obtain ⟨f₂, hf₂_t, hf₂_av, hf₂_inj⟩ := greedy_map_finset DT.V₂'
        (fun _ => G.neighborFinset v ∩ B) {u, v} (fun _ _ => by
          have hv_not : v ∉ G.neighborFinset v ∩ B := by simp [SimpleGraph.mem_neighborFinset]
          have hsub : (G.neighborFinset v ∩ B) \ {u, v} = (G.neighborFinset v ∩ B) \ {u} := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
            constructor
            · rintro ⟨hz, hzu, _⟩; exact ⟨hz, hzu⟩
            · rintro ⟨hz, hzu⟩; exact ⟨hz, hzu, fun hzv => hv_not (hzv ▸ hz)⟩
          rw [hsub]
          have := Finset.le_card_sdiff {u} (G.neighborFinset v ∩ B)
          simp at this; unfold degIn at hdeg_v; omega)
      obtain ⟨f₁, hf₁_t, hf₁_av, hf₁_inj⟩ := greedy_map_finset DT.V₁'
        (fun _ => G.neighborFinset u ∩ L) ({u, v} ∪ DT.V₂'.image f₂) (fun _ _ => by
          have hsub : (G.neighborFinset u ∩ L) \ ({u, v} ∪ DT.V₂'.image f₂) =
              (G.neighborFinset u ∩ L) \ {v} := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton, not_or]
            constructor
            · rintro ⟨hz, ⟨_, hzv⟩, _⟩; exact ⟨hz, hzv⟩
            · rintro ⟨hz, hzv⟩
              refine ⟨hz, ⟨fun hzu => by simp [SimpleGraph.mem_neighborFinset] at hz; exact G.loopless.irrefl u (hzu ▸ hz.1), hzv⟩, ?_⟩
              intro hzimg
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hzimg
              exact hB_indep u huB (f₂ a) (Finset.mem_inter.mp (hf₂_t a ha)).2
                ((SimpleGraph.mem_neighborFinset G u _).mp (Finset.mem_inter.mp hz).1)
          rw [hsub]
          have := Finset.le_card_sdiff {v} (G.neighborFinset u ∩ L)
          simp at this; unfold degIn at hu_deg; omega)
      let φ : Fin (k + 1) → Fin n := fun x =>
        if x = DT.r₁ then u else if x = DT.r₂ then v else if x ∈ DT.V₂' then f₂ x else f₁ x
      have hφ_inj : Set.InjOn φ (({DT.r₁, DT.r₂} ∪ DT.V₁' ∪ DT.V₂' ∪ ∅ ∪ ∅ : Finset (Fin (k + 1))) : Set _) := by
        have heq_set : ({DT.r₁, DT.r₂} ∪ DT.V₁' ∪ DT.V₂' ∪ ∅ ∪ ∅ : Finset (Fin (k + 1))) =
            {DT.r₁, DT.r₂} ∪ DT.V₂' ∪ DT.V₁' := by ext x; simp; tauto
        rw [heq_set]
        exact injOn_piecewise2 DT.hr_ne
          (fun h => DT.hr₁_V₂ (DT.hV₂'_sub h)) (fun h => DT.hr₁_V₁ (DT.hV₁'_sub h))
          (fun h => DT.hr₂_V₂ (DT.hV₂'_sub h)) (fun h => DT.hr₂_V₁ (DT.hV₁'_sub h))
          ((DT.hdisj_V₁_V₂.symm.mono_left DT.hV₂'_sub).mono_right DT.hV₁'_sub)
          huv_ne hf₂_inj (fun a ha => by
            have h := hf₂_av a ha; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h)
          hf₁_inj (fun a ha => by
            have h := hf₁_av a ha
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at h
            exact ⟨h.1.1, h.1.2, h.2⟩)
      apply hno
      refine copy_of_diam5_partial G L hL_deg T DT DT.V₁' DT.V₂' ∅ ∅ DT.hV₁'_sub (le_refl _) DT.hV₂'_sub (le_refl _)
        (Finset.empty_subset _) (Finset.empty_subset _) φ hφ_inj ?_ ?_ ?_ (by simp) (by simp) ?_ ?_ ?_ ?_
      · dsimp only [φ]; simp [DT.hr_ne.symm, huv]
      · intro x hx
        have hx1 : x ≠ DT.r₁ := fun h => DT.hr₁_V₁ (DT.hV₁'_sub (h ▸ hx))
        have hx2 : x ≠ DT.r₂ := fun h => DT.hr₂_V₁ (DT.hV₁'_sub (h ▸ hx))
        have hx3 : x ∉ DT.V₂' := Finset.disjoint_left.mp ((DT.hdisj_V₁_V₂.mono_left DT.hV₁'_sub).mono_right DT.hV₂'_sub) hx
        dsimp only [φ]; simp [↓reduceIte, hx1, hx2, hx3]
        exact (SimpleGraph.mem_neighborFinset G u _).mp (Finset.mem_inter.mp (hf₁_t x hx)).1
      · intro x hx
        have hx1 : x ≠ DT.r₁ := fun h => DT.hr₁_V₂ (DT.hV₂'_sub (h ▸ hx))
        have hx2 : x ≠ DT.r₂ := fun h => DT.hr₂_V₂ (DT.hV₂'_sub (h ▸ hx))
        dsimp only [φ]; simp [↓reduceIte, DT.hr_ne.symm, hx1, hx2, hx]
        exact (SimpleGraph.mem_neighborFinset G v _).mp (Finset.mem_inter.mp (hf₂_t x hx)).1
      · intro _; dsimp only [φ]; simp; exact (hB_sub_L huB)
      · intro _; dsimp only [φ]; simp [DT.hr_ne.symm, ↓reduceIte]; exact hvL
      · intro w hw
        rw [Finset.sdiff_empty] at hw
        have hp := DT.hpW₁_mem w hw
        have hp1 : DT.pW₁ w ≠ DT.r₁ := fun h => DT.hr₁_V₁ (DT.hV₁'_sub (h ▸ hp))
        have hp2 : DT.pW₁ w ≠ DT.r₂ := fun h => DT.hr₂_V₁ (DT.hV₁'_sub (h ▸ hp))
        have hp3 : DT.pW₁ w ∉ DT.V₂' := Finset.disjoint_left.mp ((DT.hdisj_V₁_V₂.mono_left DT.hV₁'_sub).mono_right DT.hV₂'_sub) hp
        dsimp only [φ]; simp [hp1, hp2, hp3, ↓reduceIte]
        exact (Finset.mem_inter.mp (hf₁_t _ hp)).2
      · intro w hw
        rw [Finset.sdiff_empty] at hw
        have hp := DT.hpW₂_mem w hw
        have hp1 : DT.pW₂ w ≠ DT.r₁ := fun h => DT.hr₁_V₂ (DT.hV₂'_sub (h ▸ hp))
        have hp2 : DT.pW₂ w ≠ DT.r₂ := fun h => DT.hr₂_V₂ (DT.hV₂'_sub (h ▸ hp))
        dsimp only [φ]; simp [hp1, hp2, hp, ↓reduceIte]
        exact (hB_sub_L (Finset.mem_inter.mp (hf₂_t _ hp)).2)

  have hN_ge_2B : 2 * B.card ≤ N.card := by
    have h1 : B.card * k ≤ 2 * edgesBetween G B N := by
      calc B.card * k = ∑ _b ∈ B, k := by simp
        _ ≤ ∑ b ∈ B, 2 * degIn G L b := Finset.sum_le_sum fun b hb => (Finset.mem_filter.mp hb).2
        _ = 2 * ∑ b ∈ B, degIn G L b := (Finset.mul_sum _ _ _).symm
        _ = 2 * edgesBetween G B N := by
          congr 1; unfold edgesBetween
          refine Finset.sum_congr rfl fun b hb => ?_
          unfold degIn; congr 1; ext w
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, N, Finset.mem_filter]
          exact ⟨fun ⟨hbw, hwL⟩ => ⟨hbw, hwL, b, hb, hbw.symm⟩, fun ⟨hbw, hwL, _⟩ => ⟨hbw, hwL⟩⟩
    have h2 : 4 * edgesBetween G B N ≤ N.card * k := by
      rw [edgesBetween_symm]
      calc 4 * edgesBetween G N B = ∑ v ∈ N, 4 * degIn G B v := by
            unfold edgesBetween; rw [Finset.mul_sum]
        _ ≤ ∑ _v ∈ N, k := Finset.sum_le_sum fun v hv => le_of_lt (hdegB_lt v hv)
        _ = N.card * k := by simp
    have h3 : 2 * B.card * k ≤ N.card * k := by
      have hmul : 2 * B.card * k = 2 * (B.card * k) := by ring
      omega
    exact Nat.le_of_mul_le_mul_right h3 (by omega)

  -- =========================================================================
  -- CLAIM 3 (eq. 7, 8, 9): `X = {v ∈ L | k ≤ 2 * deg_{C ∪ L}(v)}` has `e(X, C) = 0`,
  -- hence `X = B` and `e(B, C) = 0`!
  -- =========================================================================
  let X : Finset (Fin n) := L.filter fun v => k ≤ 2 * degIn G (C ∪ L) v
  have hXC_zero : ∀ u ∈ X, ∀ v ∈ C, ¬ G.Adj u v := by
    intro u huX v hvC huv
    have huL : u ∈ L := (Finset.mem_filter.mp huX).1
    have hu_deg : k ≤ 2 * degIn G (C ∪ L) u := (Finset.mem_filter.mp huX).2
    have hvS : v ∈ S := hC_sub_S hvC
    have hv_deg : k ≤ 2 * degIn G L v := (Finset.mem_filter.mp hvC).2
    have huv_ne : u ≠ v := G.ne_of_adj huv
    -- Map `V₁'` into `N_{C ∪ L}(u) \ {u, v}`:
    obtain ⟨f₁, hf₁_t, hf₁_av, hf₁_inj⟩ := greedy_map_finset DT.V₁'
      (fun _ => G.neighborFinset u ∩ (C ∪ L)) {u, v} (fun _ _ => by
        have hu_not : u ∉ G.neighborFinset u ∩ (C ∪ L) := by simp [SimpleGraph.mem_neighborFinset]
        have hsub : (G.neighborFinset u ∩ (C ∪ L)) \ {u, v} = (G.neighborFinset u ∩ (C ∪ L)) \ {v} := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
          constructor
          · rintro ⟨hz, _, hzv⟩; exact ⟨hz, hzv⟩
          · rintro ⟨hz, hzv⟩; exact ⟨hz, fun hzu => hu_not (hzu ▸ hz), hzv⟩
        rw [hsub]
        have := Finset.le_card_sdiff {v} (G.neighborFinset u ∩ (C ∪ L))
        simp at this; unfold degIn at hu_deg; omega)
    let V₁C : Finset (Fin (k + 1)) := DT.V₁'.filter fun x => f₁ x ∈ C
    let V₁L : Finset (Fin (k + 1)) := DT.V₁'.filter fun x => f₁ x ∈ L
    let W₁C : Finset (Fin (k + 1)) := DT.W₁.filter fun w => DT.pW₁ w ∈ V₁C
    -- Map `W₁C ∪ V₂` into `L` avoiding `{u, v} ∪ f₁(V₁')`:
    have hV₁L_le : V₁L.card ≤ (DT.W₁ \ W₁C).card := by
      have hsub : V₁L ⊆ (DT.W₁ \ W₁C).image DT.pW₁ := by
        intro x hx
        have hx' := (Finset.mem_filter.mp hx)
        obtain ⟨w, hwW₁, hpw⟩ := DT.hV₁'_child x hx'.1
        refine Finset.mem_image.mpr ⟨w, Finset.mem_sdiff.mpr ⟨hwW₁, ?_⟩, hpw⟩
        intro hwC
        have h1 := (Finset.mem_filter.mp hwC).2; rw [hpw] at h1; have hxC : f₁ x ∈ C := (Finset.mem_filter.mp h1).2
        exact Finset.disjoint_left.mp hLS_disj hx'.2 (hC_sub_S hxC)
      exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
    have hW₁_split : W₁C.card + (DT.W₁ \ W₁C).card = DT.W₁.card :=
      by rw [Nat.add_comm]; exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hdisj_W₁C_V₂ : Disjoint W₁C DT.V₂ :=
      DT.hdisj_V₂_W₁.symm.mono_left (Finset.filter_subset _ _)
    have hW₁CV₂_card : (W₁C ∪ DT.V₂).card = W₁C.card + DT.V₂.card :=
      Finset.card_union_of_disjoint hdisj_W₁C_V₂
    let target2 : Fin (k + 1) → Finset (Fin n) := fun x =>
      if x ∈ W₁C then G.neighborFinset (f₁ (DT.pW₁ x)) ∩ L else G.neighborFinset v ∩ L
    obtain ⟨f₂, hf₂_t, hf₂_av, hf₂_inj⟩ := greedy_map_finset (W₁C ∪ DT.V₂) target2
      ({u, v} ∪ DT.V₁'.image f₁) (fun x hx => by
        -- Notice `target2 x ⊆ L`, and `v ∉ L`, and `f₁(V₁C) ⊆ C` is disjoint from `L`!
        have hsub : target2 x \ ({u, v} ∪ DT.V₁'.image f₁) =
            target2 x \ (insert u (V₁L.image f₁)) := by
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, not_or]
          have hztL : z ∈ target2 x → z ∈ L := fun hz => by
            dsimp only [target2] at hz; split_ifs at hz <;> exact (Finset.mem_inter.mp hz).2
          constructor
          · rintro ⟨hz, ⟨hzu, _⟩, hzi⟩
            exact ⟨hz, hzu, fun h => hzi (Finset.image_subset_image (Finset.filter_subset _ _) h)⟩
          · rintro ⟨hz, hzu, hzi⟩
            have hzL := hztL hz
            refine ⟨hz, ⟨hzu, fun hzv => Finset.disjoint_left.mp hLS_disj hzL (hzv ▸ hvS)⟩, ?_⟩
            intro hzimg
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hzimg
            exact hzi (Finset.mem_image_of_mem f₁ (Finset.mem_filter.mpr ⟨ha, hzL⟩))
        rw [hsub]
        have h1 := Finset.le_card_sdiff (insert u (V₁L.image f₁)) (target2 x)
        have h2 : (insert u (V₁L.image f₁)).card ≤ 1 + V₁L.card := by
          have := Finset.card_insert_le u (V₁L.image f₁)
          have := Finset.card_image_le (f := f₁) (s := V₁L)
          omega
        have h3 : k ≤ 2 * (target2 x).card := by
          dsimp only [target2]
          split_ifs with hxW
          · have hpC := (Finset.mem_filter.mp hxW).2
            have hfpC := (Finset.mem_filter.mp hpC).2
            exact (Finset.mem_filter.mp hfpC).2
          · exact hv_deg
        have := DT.hwlog
        omega)
    let φ : Fin (k + 1) → Fin n := fun x =>
      if x = DT.r₁ then u else if x = DT.r₂ then v else if x ∈ DT.V₁' then f₁ x else f₂ x
    have hφ_inj : Set.InjOn φ (({DT.r₁, DT.r₂} ∪ DT.V₁' ∪ DT.V₂ ∪ W₁C ∪ ∅ : Finset (Fin (k + 1))) : Set _) := by
      have heq_set : ({DT.r₁, DT.r₂} ∪ DT.V₁' ∪ DT.V₂ ∪ W₁C ∪ ∅ : Finset (Fin (k + 1))) =
          {DT.r₁, DT.r₂} ∪ DT.V₁' ∪ (W₁C ∪ DT.V₂) := by ext x; simp; tauto
      rw [heq_set]
      exact injOn_piecewise2 DT.hr_ne
        (fun h => DT.hr₁_V₁ (DT.hV₁'_sub h))
        (by simp only [Finset.mem_union, not_or]; exact ⟨fun h => DT.hr₁_W₁ (Finset.filter_subset _ _ h), DT.hr₁_V₂⟩)
        (fun h => DT.hr₂_V₁ (DT.hV₁'_sub h))
        (by simp only [Finset.mem_union, not_or]; exact ⟨fun h => DT.hr₂_W₁ (Finset.filter_subset _ _ h), DT.hr₂_V₂⟩)
        (Finset.disjoint_union_right.mpr ⟨(DT.hdisj_V₁_W₁.mono_left DT.hV₁'_sub).mono_right (Finset.filter_subset _ _),
          DT.hdisj_V₁_V₂.mono_left DT.hV₁'_sub⟩)
        huv_ne hf₁_inj (fun a ha => by
          have h := hf₁_av a ha; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h)
        hf₂_inj (fun a ha => by
          have h := hf₂_av a ha
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at h
          exact ⟨h.1.1, h.1.2, h.2⟩)
    apply hno
    refine copy_of_diam5_partial G L hL_deg T DT DT.V₁' DT.V₂ W₁C ∅ DT.hV₁'_sub (le_refl _) (le_refl _) DT.hV₂'_sub
      (Finset.filter_subset _ _) (Finset.empty_subset _) φ hφ_inj ?_ ?_ ?_ ?_ (by simp) ?_ ?_ ?_ ?_
    · dsimp only [φ]; simp [DT.hr_ne.symm, huv]
    · intro x hx
      have hx1 : x ≠ DT.r₁ := fun h => DT.hr₁_V₁ (DT.hV₁'_sub (h ▸ hx))
      have hx2 : x ≠ DT.r₂ := fun h => DT.hr₂_V₁ (DT.hV₁'_sub (h ▸ hx))
      dsimp only [φ]; simp [↓reduceIte, hx1, hx2, hx]
      exact (SimpleGraph.mem_neighborFinset G u _).mp (Finset.mem_inter.mp (hf₁_t x hx)).1
    · intro x hx
      have hx1 : x ≠ DT.r₁ := fun h => DT.hr₁_V₂ (h ▸ hx)
      have hx2 : x ≠ DT.r₂ := fun h => DT.hr₂_V₂ (h ▸ hx)
      have hx3 : x ∉ DT.V₁' := Finset.disjoint_right.mp (DT.hdisj_V₁_V₂.mono_left DT.hV₁'_sub) hx
      have hxW : x ∉ W₁C := Finset.disjoint_right.mp hdisj_W₁C_V₂ hx
      dsimp only [φ]; simp [↓reduceIte, DT.hr_ne.symm, hx1, hx2, hx3]
      have ht := hf₂_t x (Finset.mem_union_right _ hx)
      simp only [target2, hxW, ↓reduceIte] at ht
      exact (SimpleGraph.mem_neighborFinset G v _).mp (Finset.mem_inter.mp ht).1
    · intro w hw
      have hwW₁ : w ∈ DT.W₁ := (Finset.mem_filter.mp hw).1
      have hp := DT.hpW₁_mem w hwW₁
      have hp1 : DT.pW₁ w ≠ DT.r₁ := fun h => DT.hr₁_V₁ (DT.hV₁'_sub (h ▸ hp))
      have hp2 : DT.pW₁ w ≠ DT.r₂ := fun h => DT.hr₂_V₁ (DT.hV₁'_sub (h ▸ hp))
      have hw1 : w ≠ DT.r₁ := fun h => DT.hr₁_W₁ (h ▸ hwW₁)
      have hw2 : w ≠ DT.r₂ := fun h => DT.hr₂_W₁ (h ▸ hwW₁)
      have hw3 : w ∉ DT.V₁' := Finset.disjoint_right.mp (DT.hdisj_V₁_W₁.mono_left DT.hV₁'_sub) hwW₁
      dsimp only [φ]; simp [hp1, hp2, hp, hw1, hw2, hw3, ↓reduceIte]
      have ht := hf₂_t w (Finset.mem_union_left _ hw)
      simp only [target2, hw, ↓reduceIte] at ht
      exact (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp ht).1
    · intro _; dsimp only [φ]; simp; exact huL
    · intro hne; simp at hne
    · intro w hw
      rw [Finset.mem_sdiff] at hw
      have hp := DT.hpW₁_mem w hw.1
      have hp1 : DT.pW₁ w ≠ DT.r₁ := fun h => DT.hr₁_V₁ (DT.hV₁'_sub (h ▸ hp))
      have hp2 : DT.pW₁ w ≠ DT.r₂ := fun h => DT.hr₂_V₁ (DT.hV₁'_sub (h ▸ hp))
      dsimp only [φ]; simp [hp1, hp2, hp, ↓reduceIte]
      have hfp := (Finset.mem_inter.mp (hf₁_t _ hp)).2
      rcases Finset.mem_union.mp hfp with hfpC | hfpL
      · have hwC : w ∈ W₁C := Finset.mem_filter.mpr ⟨hw.1, Finset.mem_filter.mpr ⟨hp, hfpC⟩⟩
        exact absurd hwC hw.2
      · exact hfpL
    · intro w hw
      rw [Finset.sdiff_empty] at hw
      have hp : DT.pW₂ w ∈ DT.V₂ := DT.hV₂'_sub (DT.hpW₂_mem w hw)
      have hp1 : DT.pW₂ w ≠ DT.r₁ := fun h => DT.hr₁_V₂ (h ▸ hp)
      have hp2 : DT.pW₂ w ≠ DT.r₂ := fun h => DT.hr₂_V₂ (h ▸ hp)
      have hp3 : DT.pW₂ w ∉ DT.V₁' := Finset.disjoint_right.mp (DT.hdisj_V₁_V₂.mono_left DT.hV₁'_sub) hp
      have hpW : DT.pW₂ w ∉ W₁C := Finset.disjoint_right.mp hdisj_W₁C_V₂ hp
      dsimp only [φ]; simp [hp1, hp2, hp3, ↓reduceIte]
      have ht := hf₂_t _ (Finset.mem_union_right _ hp)
      simp only [target2, hpW, ↓reduceIte] at ht
      exact (Finset.mem_inter.mp ht).2

  have hX_eq_B : X = B := by
    ext v
    simp only [X, B, Finset.mem_filter]
    constructor
    · rintro ⟨hvL, hdeg⟩
      refine ⟨hvL, ?_⟩
      have hdisj_CL : Disjoint C L := hLS_disj.symm.mono_left hC_sub_S
      rw [degIn_union_of_disjoint G hdisj_CL] at hdeg
      have h0 : degIn G C v = 0 := by
        rw [degIn_eq_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c hc
        exact hXC_zero v (Finset.mem_filter.mpr ⟨hvL, by rw [degIn_union_of_disjoint G hdisj_CL]; exact hdeg⟩) c hc
      omega
    · rintro ⟨hvL, hdeg⟩
      exact ⟨hvL, le_trans hdeg (Nat.mul_le_mul_left 2 (degIn_mono G Finset.subset_union_right v))⟩

  have hBC_zero : ∀ u ∈ B, ∀ v ∈ C, ¬ G.Adj u v := fun u hu => hXC_zero u (hX_eq_B.symm ▸ hu)

  -- =========================================================================
  -- CLAIM 4 (eq. 10): `D.Nonempty`!
  -- =========================================================================
  have hDne : D.Nonempty := by
    by_contra hDe
    rw [Finset.not_nonempty_iff_eq_empty] at hDe
    have hCne : C.Nonempty := by
      rw [← hCD_union, hDe, Finset.union_empty] at hSne; exact hSne
    obtain ⟨c, hcC⟩ := hCne
    have hc_deg : k ≤ 2 * degIn G L c := (Finset.mem_filter.mp hcC).2
    have hLne : (G.neighborFinset c ∩ L).Nonempty := by
      unfold degIn at hc_deg; exact Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hLne
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at ha
    have ha_notX : a ∉ X := fun haX => hXC_zero a haX c hcC ha.1.symm
    have ha_lt : 2 * degIn G (C ∪ L) a < k := by
      simp only [X, Finset.mem_filter, ha.2, true_and, not_le] at ha_notX; exact ha_notX
    have hCLD_union : (C ∪ L) ∪ D = Finset.univ := by
      rw [Finset.union_right_comm, hCD_union, Finset.union_comm, hLS_union]
    have hCLD_disj : Disjoint (C ∪ L) D :=
      Finset.disjoint_union_left.mpr ⟨hCD_disj, hLS_disj.mono_right hD_sub_S⟩
    have hdeg_split : G.degree a = degIn G (C ∪ L) a + degIn G D a := by
      rw [← degIn_univ G a, ← hCLD_union, degIn_union_of_disjoint G hCLD_disj]
    have hdegD0 : degIn G D a = 0 := by simp [degIn, hDe]
    have ha_ge := hL_deg a ha.2
    omega

  -- =========================================================================
  -- CLAIM 5 (eq. 11): `∃ w ∈ N, k ≤ 4 * deg_{C ∪ L}(w)`!
  -- =========================================================================
  have hex_w : ∃ w ∈ N, k ≤ 4 * degIn G (C ∪ L) w := by
    by_contra hnone
    push Not at hnone
    have hCLD_union : (C ∪ L) ∪ D = Finset.univ := by
      rw [Finset.union_right_comm, hCD_union, Finset.union_comm, hLS_union]
    have hCLD_disj : Disjoint (C ∪ L) D :=
      Finset.disjoint_union_left.mpr ⟨hCD_disj, hLS_disj.mono_right hD_sub_S⟩
    have hdeg_split : ∀ a : Fin n, G.degree a = degIn G (C ∪ L) a + degIn G D a := fun a => by
      rw [← degIn_univ G a, ← hCLD_union, degIn_union_of_disjoint G hCLD_disj]
    have hAN_split : (A \ N) ∪ N = A := Finset.sdiff_union_of_subset hN_sub_A
    have hAN_disj : Disjoint (A \ N) N := Finset.sdiff_disjoint
    have h_low : (A \ N).card * (2 * k) + N.card * (3 * k) ≤ 4 * edgesBetween G A D := by
      conv_rhs => rw [← hAN_split]
      rw [edgesBetween_union_left G hAN_disj, Nat.mul_add]
      refine Nat.add_le_add ?_ ?_
      · calc (A \ N).card * (2 * k) = ∑ _a ∈ A \ N, 2 * k := by simp
          _ ≤ ∑ a ∈ A \ N, 4 * degIn G D a := Finset.sum_le_sum fun a ha => by
            have haA : a ∈ A := (Finset.mem_sdiff.mp ha).1
            have haL : a ∈ L := hA_sub_L haA
            have ha_notX : a ∉ X := by rw [hX_eq_B]; exact Finset.disjoint_left.mp hAB_disj haA
            have ha_lt : 2 * degIn G (C ∪ L) a < k := by
              simp only [X, Finset.mem_filter, haL, true_and, not_le] at ha_notX; exact ha_notX
            have := hdeg_split a; have := hL_deg a haL; omega
          _ = 4 * edgesBetween G (A \ N) D := (Finset.mul_sum _ _ _).symm
      · calc N.card * (3 * k) = ∑ _w ∈ N, 3 * k := by simp
          _ ≤ ∑ w ∈ N, 4 * degIn G D w := Finset.sum_le_sum fun w hw => by
            have hwL : w ∈ L := (Finset.mem_filter.mp hw).1
            have hw_lt : 4 * degIn G (C ∪ L) w < k := hnone w hw
            have := hdeg_split w; have := hL_deg w hwL; omega
          _ = 4 * edgesBetween G N D := (Finset.mul_sum _ _ _).symm
    have h_high : 4 * edgesBetween G A D < D.card * (2 * k) := by
      calc 4 * edgesBetween G A D ≤ 4 * edgesBetween G L D :=
            Nat.mul_le_mul_left 4 (edgesBetween_mono_left G hA_sub_L)
        _ = 4 * edgesBetween G D L := by rw [edgesBetween_symm]
        _ = ∑ d ∈ D, 4 * degIn G L d := by unfold edgesBetween; rw [Finset.mul_sum]
        _ < ∑ _d ∈ D, 2 * k := Finset.sum_lt_sum_of_nonempty hDne fun d hd => by
            have := (Finset.mem_filter.mp hd).2; omega
        _ = D.card * (2 * k) := by simp
    have hA_card : (A \ N).card + N.card = A.card := Finset.card_sdiff_add_card_eq_card hN_sub_A
    have hL_card : A.card + B.card = L.card := by
      rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]
    have hD_le_S : D.card ≤ S.card := Finset.card_le_card hD_sub_S
    have h_comb : (2 * A.card + N.card) * k < 2 * D.card * k := by
      have h1 : (A \ N).card * (2 * k) + N.card * (3 * k) = (2 * A.card + N.card) * k := by
        calc (A \ N).card * (2 * k) + N.card * (3 * k)
            = (2 * (A \ N).card + 3 * N.card) * k := by ring
          _ = (2 * ((A \ N).card + N.card) + N.card) * k := by ring
          _ = (2 * A.card + N.card) * k := by rw [hA_card]
      have h2 : D.card * (2 * k) = 2 * D.card * k := by ring
      omega
    have h_lt : 2 * A.card + N.card < 2 * D.card := Nat.lt_of_mul_lt_mul_right h_comb
    omega

  obtain ⟨w, hwN, hw_deg⟩ := hex_w
  have hwL : w ∈ L := (Finset.mem_filter.mp hwN).1
  obtain ⟨u₀, hu₀B, hwu₀⟩ := (Finset.mem_filter.mp hwN).2
  have hu₀L : u₀ ∈ L := hB_sub_L hu₀B
  have hu₀_deg : k ≤ 2 * degIn G L u₀ := (Finset.mem_filter.mp hu₀B).2
  have hwu₀_ne : w ≠ u₀ := G.ne_of_adj hwu₀

  -- =========================================================================
  -- CLAIM 6 (eq. 12 & 13): `k ≤ 4 * |V₁'|`, hence `4 * |V₂| < k`!
  -- =========================================================================
  have hV₁'_ge : k ≤ 4 * DT.V₁'.card := by
    by_contra hlt
    -- Map `r₁ ↦ w`, `r₂ ↦ u₀`, `V₁'` into `N_{C ∪ L}(w) \ {w, u₀}`, then `W₁C ∪ V₂` into `L`!
    obtain ⟨f₁, hf₁_t, hf₁_av, hf₁_inj⟩ := greedy_map_finset DT.V₁'
      (fun _ => G.neighborFinset w ∩ (C ∪ L)) {w, u₀} (fun _ _ => by
        have hw_not : w ∉ G.neighborFinset w ∩ (C ∪ L) := by simp [SimpleGraph.mem_neighborFinset]
        have hsub : (G.neighborFinset w ∩ (C ∪ L)) \ {w, u₀} = (G.neighborFinset w ∩ (C ∪ L)) \ {u₀} := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
          constructor
          · rintro ⟨hz, _, hzu⟩; exact ⟨hz, hzu⟩
          · rintro ⟨hz, hzu⟩; exact ⟨hz, fun hzw => hw_not (hzw ▸ hz), hzu⟩
        rw [hsub]
        have := Finset.le_card_sdiff {u₀} (G.neighborFinset w ∩ (C ∪ L))
        simp at this; unfold degIn at hw_deg; omega)
    let V₁C : Finset (Fin (k + 1)) := DT.V₁'.filter fun x => f₁ x ∈ C
    let V₁L : Finset (Fin (k + 1)) := DT.V₁'.filter fun x => f₁ x ∈ L
    let W₁C : Finset (Fin (k + 1)) := DT.W₁.filter fun x => DT.pW₁ x ∈ V₁C
    have hV₁L_le : V₁L.card ≤ (DT.W₁ \ W₁C).card := by
      have hsub : V₁L ⊆ (DT.W₁ \ W₁C).image DT.pW₁ := by
        intro x hx
        have hx' := Finset.mem_filter.mp hx
        obtain ⟨z, hzW₁, hpz⟩ := DT.hV₁'_child x hx'.1
        refine Finset.mem_image.mpr ⟨z, Finset.mem_sdiff.mpr ⟨hzW₁, ?_⟩, hpz⟩
        intro hzC
        have h1 := (Finset.mem_filter.mp hzC).2; rw [hpz] at h1; have hxC : f₁ x ∈ C := (Finset.mem_filter.mp h1).2
        exact Finset.disjoint_left.mp hLS_disj hx'.2 (hC_sub_S hxC)
      exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
    have hW₁_split : W₁C.card + (DT.W₁ \ W₁C).card = DT.W₁.card :=
      by rw [Nat.add_comm]; exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hdisj_W₁C_V₂ : Disjoint W₁C DT.V₂ :=
      DT.hdisj_V₂_W₁.symm.mono_left (Finset.filter_subset _ _)
    have hW₁CV₂_card : (W₁C ∪ DT.V₂).card = W₁C.card + DT.V₂.card :=
      Finset.card_union_of_disjoint hdisj_W₁C_V₂
    let target2 : Fin (k + 1) → Finset (Fin n) := fun x =>
      if x ∈ W₁C then G.neighborFinset (f₁ (DT.pW₁ x)) ∩ L else G.neighborFinset u₀ ∩ L
    obtain ⟨f₂, hf₂_t, hf₂_av, hf₂_inj⟩ := greedy_map_finset (W₁C ∪ DT.V₂) target2
      ({w, u₀} ∪ DT.V₁'.image f₁) (fun x hx => by
        -- Notice `u₀ ∉ target2 x` ALWAYS! (If `x ∈ W₁C`, parent is in `C`, and `e(B, C) = 0`; else `u₀ ∉ N(u₀)`!)
        have hu₀_not : u₀ ∉ target2 x := by
          dsimp only [target2]
          split_ifs with hxW
          · intro hmem
            have hpC := (Finset.mem_filter.mp hxW).2
            have hfpC := (Finset.mem_filter.mp hpC).2
            exact hBC_zero u₀ hu₀B _ hfpC ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hmem).1).symm
          · simp [SimpleGraph.mem_neighborFinset]
        have hsub : target2 x \ ({w, u₀} ∪ DT.V₁'.image f₁) =
            target2 x \ (insert w (V₁L.image f₁)) := by
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, not_or]
          have hztL : z ∈ target2 x → z ∈ L := fun hz => by
            dsimp only [target2] at hz; split_ifs at hz <;> exact (Finset.mem_inter.mp hz).2
          constructor
          · rintro ⟨hz, ⟨hzw, _⟩, hzi⟩
            exact ⟨hz, hzw, fun h => hzi (Finset.image_subset_image (Finset.filter_subset _ _) h)⟩
          · rintro ⟨hz, hzw, hzi⟩
            refine ⟨hz, ⟨hzw, fun hzu => hu₀_not (hzu ▸ hz)⟩, ?_⟩
            intro hzimg
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hzimg
            exact hzi (Finset.mem_image_of_mem f₁ (Finset.mem_filter.mpr ⟨ha, hztL hz⟩))
        rw [hsub]
        have h1 := Finset.le_card_sdiff (insert w (V₁L.image f₁)) (target2 x)
        have h2 : (insert w (V₁L.image f₁)).card ≤ 1 + V₁L.card := by
          have := Finset.card_insert_le w (V₁L.image f₁)
          have := Finset.card_image_le (f := f₁) (s := V₁L)
          omega
        have h3 : k ≤ 2 * (target2 x).card := by
          dsimp only [target2]
          split_ifs with hxW
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hxW).2).2).2
          · exact hu₀_deg
        have := DT.hwlog
        omega)
    let φ : Fin (k + 1) → Fin n := fun x =>
      if x = DT.r₁ then w else if x = DT.r₂ then u₀ else if x ∈ DT.V₁' then f₁ x else f₂ x
    have hφ_inj : Set.InjOn φ (({DT.r₁, DT.r₂} ∪ DT.V₁' ∪ DT.V₂ ∪ W₁C ∪ ∅ : Finset (Fin (k + 1))) : Set _) := by
      have heq_set : ({DT.r₁, DT.r₂} ∪ DT.V₁' ∪ DT.V₂ ∪ W₁C ∪ ∅ : Finset (Fin (k + 1))) =
          {DT.r₁, DT.r₂} ∪ DT.V₁' ∪ (W₁C ∪ DT.V₂) := by ext x; simp; tauto
      rw [heq_set]
      exact injOn_piecewise2 DT.hr_ne
        (fun h => DT.hr₁_V₁ (DT.hV₁'_sub h))
        (by simp only [Finset.mem_union, not_or]; exact ⟨fun h => DT.hr₁_W₁ (Finset.filter_subset _ _ h), DT.hr₁_V₂⟩)
        (fun h => DT.hr₂_V₁ (DT.hV₁'_sub h))
        (by simp only [Finset.mem_union, not_or]; exact ⟨fun h => DT.hr₂_W₁ (Finset.filter_subset _ _ h), DT.hr₂_V₂⟩)
        (Finset.disjoint_union_right.mpr ⟨(DT.hdisj_V₁_W₁.mono_left DT.hV₁'_sub).mono_right (Finset.filter_subset _ _),
          DT.hdisj_V₁_V₂.mono_left DT.hV₁'_sub⟩)
        hwu₀_ne hf₁_inj (fun a ha => by
          have h := hf₁_av a ha; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h)
        hf₂_inj (fun a ha => by
          have h := hf₂_av a ha
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at h
          exact ⟨h.1.1, h.1.2, h.2⟩)
    apply hno
    refine copy_of_diam5_partial G L hL_deg T DT DT.V₁' DT.V₂ W₁C ∅ DT.hV₁'_sub (le_refl _) (le_refl _) DT.hV₂'_sub
      (Finset.filter_subset _ _) (Finset.empty_subset _) φ hφ_inj ?_ ?_ ?_ ?_ (by simp) ?_ ?_ ?_ ?_
    · dsimp only [φ]; simp [DT.hr_ne.symm, hwu₀]
    · intro x hx
      have hx1 : x ≠ DT.r₁ := fun h => DT.hr₁_V₁ (DT.hV₁'_sub (h ▸ hx))
      have hx2 : x ≠ DT.r₂ := fun h => DT.hr₂_V₁ (DT.hV₁'_sub (h ▸ hx))
      dsimp only [φ]; simp [↓reduceIte, hx1, hx2, hx]
      exact (SimpleGraph.mem_neighborFinset G w _).mp (Finset.mem_inter.mp (hf₁_t x hx)).1
    · intro x hx
      have hx1 : x ≠ DT.r₁ := fun h => DT.hr₁_V₂ (h ▸ hx)
      have hx2 : x ≠ DT.r₂ := fun h => DT.hr₂_V₂ (h ▸ hx)
      have hx3 : x ∉ DT.V₁' := Finset.disjoint_right.mp (DT.hdisj_V₁_V₂.mono_left DT.hV₁'_sub) hx
      have hxW : x ∉ W₁C := Finset.disjoint_right.mp hdisj_W₁C_V₂ hx
      dsimp only [φ]; simp [↓reduceIte, DT.hr_ne.symm, hx1, hx2, hx3]
      have ht := hf₂_t x (Finset.mem_union_right _ hx)
      simp only [target2, hxW, ↓reduceIte] at ht
      exact (SimpleGraph.mem_neighborFinset G u₀ _).mp (Finset.mem_inter.mp ht).1
    · intro z hz
      have hzW₁ : z ∈ DT.W₁ := (Finset.mem_filter.mp hz).1
      have hp := DT.hpW₁_mem z hzW₁
      have hp1 : DT.pW₁ z ≠ DT.r₁ := fun h => DT.hr₁_V₁ (DT.hV₁'_sub (h ▸ hp))
      have hp2 : DT.pW₁ z ≠ DT.r₂ := fun h => DT.hr₂_V₁ (DT.hV₁'_sub (h ▸ hp))
      have hz1 : z ≠ DT.r₁ := fun h => DT.hr₁_W₁ (h ▸ hzW₁)
      have hz2 : z ≠ DT.r₂ := fun h => DT.hr₂_W₁ (h ▸ hzW₁)
      have hz3 : z ∉ DT.V₁' := Finset.disjoint_right.mp (DT.hdisj_V₁_W₁.mono_left DT.hV₁'_sub) hzW₁
      dsimp only [φ]; simp [hp1, hp2, hp, hz1, hz2, hz3, ↓reduceIte]
      have ht := hf₂_t z (Finset.mem_union_left _ hz)
      simp only [target2, hz, ↓reduceIte] at ht
      exact (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp ht).1
    · intro _; dsimp only [φ]; simp; exact hwL
    · intro hne; simp at hne
    · intro z hz
      rw [Finset.mem_sdiff] at hz
      have hp := DT.hpW₁_mem z hz.1
      have hp1 : DT.pW₁ z ≠ DT.r₁ := fun h => DT.hr₁_V₁ (DT.hV₁'_sub (h ▸ hp))
      have hp2 : DT.pW₁ z ≠ DT.r₂ := fun h => DT.hr₂_V₁ (DT.hV₁'_sub (h ▸ hp))
      dsimp only [φ]; simp [hp1, hp2, hp, ↓reduceIte]
      have hfp := (Finset.mem_inter.mp (hf₁_t _ hp)).2
      rcases Finset.mem_union.mp hfp with hfpC | hfpL
      · have hzC : z ∈ W₁C := Finset.mem_filter.mpr ⟨hz.1, Finset.mem_filter.mpr ⟨hp, hfpC⟩⟩
        exact absurd hzC hz.2
      · exact hfpL
    · intro z hz
      rw [Finset.sdiff_empty] at hz
      have hp : DT.pW₂ z ∈ DT.V₂ := DT.hV₂'_sub (DT.hpW₂_mem z hz)
      have hp1 : DT.pW₂ z ≠ DT.r₁ := fun h => DT.hr₁_V₂ (h ▸ hp)
      have hp2 : DT.pW₂ z ≠ DT.r₂ := fun h => DT.hr₂_V₂ (h ▸ hp)
      have hp3 : DT.pW₂ z ∉ DT.V₁' := Finset.disjoint_right.mp (DT.hdisj_V₁_V₂.mono_left DT.hV₁'_sub) hp
      have hpW : DT.pW₂ z ∉ W₁C := Finset.disjoint_right.mp hdisj_W₁C_V₂ hp
      dsimp only [φ]; simp [hp1, hp2, hp3, ↓reduceIte]
      have ht := hf₂_t _ (Finset.mem_union_right _ hp)
      simp only [target2, hpW, ↓reduceIte] at ht
      exact (Finset.mem_inter.mp ht).2

  have hV₂_lt : 4 * DT.V₂.card < k := by
    have := DT.hV₁'_card; have := DT.hwlog; omega

  -- =========================================================================
  -- CLAIM 7 (eq. 14 & 15): `k ≤ 2 * (|V₁'| + |W₂|)`, hence `2 * (|V₁| + |V₂|) < k`!
  -- =========================================================================
  have hV₁'W₂_ge : k ≤ 2 * (DT.V₁'.card + DT.W₂.card) := by
    by_contra hlt
    -- Map `r₂ ↦ w`, `r₁ ↦ u₀`, `V₂` into `N_{C ∪ L}(w) \ {u₀, w}` putting as many of `V₂ \ V₂'` into `C` as possible!
    have hdisj_CL : Disjoint C L := hLS_disj.symm.mono_left hC_sub_S
    have hNC_NL_card : (G.neighborFinset w ∩ C).card + ((G.neighborFinset w ∩ L) \ {u₀}).card ≥ DT.V₂.card := by
      have hu₀_in : u₀ ∈ G.neighborFinset w ∩ L :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G w u₀).mpr hwu₀, hu₀L⟩
      have h1 : degIn G (C ∪ L) w = (G.neighborFinset w ∩ C).card + (G.neighborFinset w ∩ L).card :=
        degIn_union_of_disjoint G hdisj_CL w
      have h2 : ((G.neighborFinset w ∩ L) \ {u₀}).card = (G.neighborFinset w ∩ L).card - 1 := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hu₀_in]
      have h3 : 1 ≤ (G.neighborFinset w ∩ L).card := Finset.card_pos.mpr ⟨u₀, hu₀_in⟩
      omega
    -- Construct `f₂ : V₂ → (N_C(w) ∪ (N_L(w) \ {u₀}))` injective such that either
    -- `(∀ x ∈ V₂', f₂ x ∈ L)` OR `(∀ x ∈ V₂ \ V₂', f₂ x ∈ C)`!
    have hex_f₂ : ∃ f₂ : Fin (k + 1) → Fin n,
        (∀ x ∈ DT.V₂, f₂ x ∈ G.neighborFinset w ∩ (C ∪ L)) ∧
        (∀ x ∈ DT.V₂, f₂ x ≠ u₀ ∧ f₂ x ≠ w) ∧
        Set.InjOn f₂ (DT.V₂ : Set (Fin (k + 1))) ∧
        ((∀ x ∈ DT.V₂', f₂ x ∈ L) ∨ (∀ x ∈ DT.V₂ \ DT.V₂', f₂ x ∈ C)) := by
      by_cases hcase : (DT.V₂ \ DT.V₂').card ≤ (G.neighborFinset w ∩ C).card
      · -- Put ALL of `V₂ \ V₂'` into `N_C(w)`, then put `V₂'` into remaining `(N_C(w) ∪ (N_L(w) \ {u₀}))`!
        obtain ⟨g₁, hg₁_t, hg₁_av, hg₁_inj⟩ := greedy_map_finset (DT.V₂ \ DT.V₂')
          (fun _ => G.neighborFinset w ∩ C) ∅ (fun _ _ => by simp; exact hcase)
        obtain ⟨g₂, hg₂_t, hg₂_av, hg₂_inj⟩ := greedy_map_finset DT.V₂'
          (fun _ => (G.neighborFinset w ∩ C) ∪ ((G.neighborFinset w ∩ L) \ {u₀}))
          ((DT.V₂ \ DT.V₂').image g₁) (fun _ _ => by
            have hd : Disjoint (G.neighborFinset w ∩ C) ((G.neighborFinset w ∩ L) \ {u₀}) :=
              (hdisj_CL.mono Finset.inter_subset_right Finset.inter_subset_right).mono_right Finset.sdiff_subset
            have h1 := Finset.le_card_sdiff ((DT.V₂ \ DT.V₂').image g₁)
              ((G.neighborFinset w ∩ C) ∪ ((G.neighborFinset w ∩ L) \ {u₀}))
            rw [Finset.card_union_of_disjoint hd] at h1
            have h2 : ((DT.V₂ \ DT.V₂').image g₁).card ≤ (DT.V₂ \ DT.V₂').card := Finset.card_image_le
            have h3 : (DT.V₂ \ DT.V₂').card + DT.V₂'.card = DT.V₂.card :=
              Finset.card_sdiff_add_card_eq_card DT.hV₂'_sub
            omega)
        refine ⟨fun x => if x ∈ DT.V₂' then g₂ x else g₁ x, ?_, ?_, ?_, Or.inr ?_⟩
        · intro x hx
          by_cases hx' : x ∈ DT.V₂'
          · simp only [hx', ↓reduceIte]
            rcases Finset.mem_union.mp (hg₂_t x hx') with hC | hL
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hC).1, Finset.mem_union_left _ (Finset.mem_inter.mp hC).2⟩
            · have hL' := (Finset.mem_sdiff.mp hL).1
              exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hL').1, Finset.mem_union_right _ (Finset.mem_inter.mp hL').2⟩
          · simp only [hx', ↓reduceIte]
            have hC := hg₁_t x (Finset.mem_sdiff.mpr ⟨hx, hx'⟩)
            exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hC).1, Finset.mem_union_left _ (Finset.mem_inter.mp hC).2⟩
        · intro x hx
          by_cases hx' : x ∈ DT.V₂'
          · simp only [hx', ↓reduceIte]
            rcases Finset.mem_union.mp (hg₂_t x hx') with hC | hL
            · exact ⟨fun h => Finset.disjoint_left.mp hdisj_CL (Finset.mem_inter.mp hC).2 (h ▸ hu₀L),
                fun h => Finset.disjoint_left.mp hdisj_CL (Finset.mem_inter.mp hC).2 (h ▸ hwL)⟩
            · rw [Finset.mem_sdiff, Finset.mem_singleton] at hL
              exact ⟨hL.2, fun h => by simp [SimpleGraph.mem_neighborFinset] at hL; exact G.loopless.irrefl w (h ▸ hL.1.1)⟩
          · simp only [hx', ↓reduceIte]
            have hC := hg₁_t x (Finset.mem_sdiff.mpr ⟨hx, hx'⟩)
            exact ⟨fun h => Finset.disjoint_left.mp hdisj_CL (Finset.mem_inter.mp hC).2 (h ▸ hu₀L),
              fun h => Finset.disjoint_left.mp hdisj_CL (Finset.mem_inter.mp hC).2 (h ▸ hwL)⟩
        · intro x hx y hy hxy
          by_cases hx' : x ∈ DT.V₂' <;> by_cases hy' : y ∈ DT.V₂'
          · simp only [hx', hy', ↓reduceIte] at hxy; exact hg₂_inj hx' hy' hxy
          · simp only [hx', hy', ↓reduceIte] at hxy
            exact absurd (hxy ▸ Finset.mem_image_of_mem g₁ (Finset.mem_sdiff.mpr ⟨hy, hy'⟩)) (hg₂_av x hx')
          · simp only [hx', hy', ↓reduceIte] at hxy
            exact absurd (hxy.symm ▸ Finset.mem_image_of_mem g₁ (Finset.mem_sdiff.mpr ⟨hx, hx'⟩)) (hg₂_av y hy')
          · simp only [hx', hy', ↓reduceIte] at hxy
            exact hg₁_inj (Finset.mem_sdiff.mpr ⟨hx, hx'⟩) (Finset.mem_sdiff.mpr ⟨hy, hy'⟩) hxy
        · intro x hx
          have hx' := Finset.mem_sdiff.mp hx
          simp only [hx'.2, ↓reduceIte]
          exact (Finset.mem_inter.mp (hg₁_t x hx)).2
      · -- Otherwise `(N_C(w)).card < (V₂ \ V₂').card`, so `V₂'.card ≤ (N_L(w) \ {u₀}).card`!
        -- Put ALL of `V₂'` into `N_L(w) \ {u₀}`, then put `V₂ \ V₂'` into the remaining `(N_C(w) ∪ (N_L(w) \ {u₀}))`!
        have hV₂'_le_L : DT.V₂'.card ≤ ((G.neighborFinset w ∩ L) \ {u₀}).card := by
          have h3 : (DT.V₂ \ DT.V₂').card + DT.V₂'.card = DT.V₂.card :=
            Finset.card_sdiff_add_card_eq_card DT.hV₂'_sub
          omega
        obtain ⟨g₁, hg₁_t, hg₁_av, hg₁_inj⟩ := greedy_map_finset DT.V₂'
          (fun _ => (G.neighborFinset w ∩ L) \ {u₀}) ∅ (fun _ _ => by simp; exact hV₂'_le_L)
        obtain ⟨g₂, hg₂_t, hg₂_av, hg₂_inj⟩ := greedy_map_finset (DT.V₂ \ DT.V₂')
          (fun _ => (G.neighborFinset w ∩ C) ∪ ((G.neighborFinset w ∩ L) \ {u₀}))
          (DT.V₂'.image g₁) (fun _ _ => by
            have hd : Disjoint (G.neighborFinset w ∩ C) ((G.neighborFinset w ∩ L) \ {u₀}) :=
              (hdisj_CL.mono Finset.inter_subset_right Finset.inter_subset_right).mono_right Finset.sdiff_subset
            have h1 := Finset.le_card_sdiff (DT.V₂'.image g₁)
              ((G.neighborFinset w ∩ C) ∪ ((G.neighborFinset w ∩ L) \ {u₀}))
            rw [Finset.card_union_of_disjoint hd] at h1
            have h2 : (DT.V₂'.image g₁).card ≤ DT.V₂'.card := Finset.card_image_le
            have h3 : (DT.V₂ \ DT.V₂').card + DT.V₂'.card = DT.V₂.card :=
              Finset.card_sdiff_add_card_eq_card DT.hV₂'_sub
            omega)
        refine ⟨fun x => if x ∈ DT.V₂' then g₁ x else g₂ x, ?_, ?_, ?_, Or.inl ?_⟩
        · intro x hx
          by_cases hx' : x ∈ DT.V₂'
          · simp only [hx', ↓reduceIte]
            have hL' := (Finset.mem_sdiff.mp (hg₁_t x hx')).1
            exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hL').1, Finset.mem_union_right _ (Finset.mem_inter.mp hL').2⟩
          · simp only [hx', ↓reduceIte]
            rcases Finset.mem_union.mp (hg₂_t x (Finset.mem_sdiff.mpr ⟨hx, hx'⟩)) with hC | hL
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hC).1, Finset.mem_union_left _ (Finset.mem_inter.mp hC).2⟩
            · have hL' := (Finset.mem_sdiff.mp hL).1
              exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hL').1, Finset.mem_union_right _ (Finset.mem_inter.mp hL').2⟩
        · intro x hx
          by_cases hx' : x ∈ DT.V₂'
          · simp only [hx', ↓reduceIte]
            have hL := hg₁_t x hx'
            rw [Finset.mem_sdiff, Finset.mem_singleton] at hL
            exact ⟨hL.2, fun h => by simp [SimpleGraph.mem_neighborFinset] at hL; exact G.loopless.irrefl w (h ▸ hL.1.1)⟩
          · simp only [hx', ↓reduceIte]
            rcases Finset.mem_union.mp (hg₂_t x (Finset.mem_sdiff.mpr ⟨hx, hx'⟩)) with hC | hL
            · exact ⟨fun h => Finset.disjoint_left.mp hdisj_CL (Finset.mem_inter.mp hC).2 (h ▸ hu₀L),
                fun h => Finset.disjoint_left.mp hdisj_CL (Finset.mem_inter.mp hC).2 (h ▸ hwL)⟩
            · rw [Finset.mem_sdiff, Finset.mem_singleton] at hL
              exact ⟨hL.2, fun h => by simp [SimpleGraph.mem_neighborFinset] at hL; exact G.loopless.irrefl w (h ▸ hL.1.1)⟩
        · intro x hx y hy hxy
          by_cases hx' : x ∈ DT.V₂' <;> by_cases hy' : y ∈ DT.V₂'
          · simp only [hx', hy', ↓reduceIte] at hxy; exact hg₁_inj hx' hy' hxy
          · simp only [hx', hy', ↓reduceIte] at hxy
            exact absurd (hxy.symm ▸ Finset.mem_image_of_mem g₁ hx') (hg₂_av y (Finset.mem_sdiff.mpr ⟨hy, hy'⟩))
          · simp only [hx', hy', ↓reduceIte] at hxy
            exact absurd (hxy ▸ Finset.mem_image_of_mem g₁ hy') (hg₂_av x (Finset.mem_sdiff.mpr ⟨hx, hx'⟩))
          · simp only [hx', hy', ↓reduceIte] at hxy
            exact hg₂_inj (Finset.mem_sdiff.mpr ⟨hx, hx'⟩) (Finset.mem_sdiff.mpr ⟨hy, hy'⟩) hxy
        · intro x hx
          simp only [hx, ↓reduceIte]
          exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hg₁_t x hx)).1).2
    obtain ⟨f₂, hf₂_t, hf₂_av, hf₂_inj, hf₂_split⟩ := hex_f₂
    let V₂C : Finset (Fin (k + 1)) := DT.V₂.filter fun x => f₂ x ∈ C
    let V₂L : Finset (Fin (k + 1)) := DT.V₂.filter fun x => f₂ x ∈ L
    let W₂C : Finset (Fin (k + 1)) := DT.W₂.filter fun z => DT.pW₂ z ∈ V₂C
    -- Key cardinality bound: `|V₂L| + |W₂C| + |V₁'| < k/2` (i.e. `2 * (|V₂L| + |W₂C| + |V₁'|) < k`)!
    have hkey_card : 2 * (V₂L.card + W₂C.card + DT.V₁'.card) < k := by
      rcases hf₂_split with hall_L | hall_C
      · -- `W₂C = ∅`, so `V₂L.card + 0 + V₁'.card ≤ V₂.card + V₁'.card`!
        have hW₂C_empty : W₂C = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro z hz hmem
          have hp := DT.hpW₂_mem z hz
          have hfpC := (Finset.mem_filter.mp hmem).2
          exact Finset.disjoint_left.mp hdisj_CL hfpC (hall_L _ hp)
        rw [hW₂C_empty, Finset.card_empty]
        have hle : V₂L.card ≤ DT.V₂.card := Finset.card_filter_le _ _
        omega
      · -- `V₂L ⊆ V₂'`, so `V₂L.card ≤ (W₂ \ W₂C).card`, hence `V₂L.card + W₂C.card ≤ W₂.card`!
        have hV₂L_le : V₂L.card ≤ (DT.W₂ \ W₂C).card := by
          have hsub : V₂L ⊆ (DT.W₂ \ W₂C).image DT.pW₂ := by
            intro x hx
            have hx' := Finset.mem_filter.mp hx
            have hxV₂' : x ∈ DT.V₂' := by
              by_contra hnot
              exact Finset.disjoint_left.mp hdisj_CL (hall_C x (Finset.mem_sdiff.mpr ⟨hx'.1, hnot⟩)) hx'.2
            obtain ⟨z, hzW₂, hpz⟩ := DT.hV₂'_child x hxV₂'
            refine Finset.mem_image.mpr ⟨z, Finset.mem_sdiff.mpr ⟨hzW₂, ?_⟩, hpz⟩
            intro hzC
            have h1 := (Finset.mem_filter.mp hzC).2; rw [hpz] at h1; have hxC : f₂ x ∈ C := (Finset.mem_filter.mp h1).2
            exact Finset.disjoint_left.mp hdisj_CL hxC hx'.2
          exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
        have hW₂_split : W₂C.card + (DT.W₂ \ W₂C).card = DT.W₂.card :=
          by rw [Nat.add_comm]; exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
        omega
    -- Map `W₂C ∪ V₁'` into `L` avoiding `{u₀, w} ∪ f₂(V₂)`!
    have hdisj_W₂C_V₁' : Disjoint W₂C DT.V₁' :=
      (DT.hdisj_V₁_W₂.symm.mono_left (Finset.filter_subset _ _)).mono_right DT.hV₁'_sub
    have hW₂CV₁'_card : (W₂C ∪ DT.V₁').card = W₂C.card + DT.V₁'.card :=
      Finset.card_union_of_disjoint hdisj_W₂C_V₁'
    let target3 : Fin (k + 1) → Finset (Fin n) := fun x =>
      if x ∈ W₂C then G.neighborFinset (f₂ (DT.pW₂ x)) ∩ L else G.neighborFinset u₀ ∩ L
    obtain ⟨f₃, hf₃_t, hf₃_av, hf₃_inj⟩ := greedy_map_finset (W₂C ∪ DT.V₁') target3
      ({u₀, w} ∪ DT.V₂.image f₂) (fun x hx => by
        have hu₀_not : u₀ ∉ target3 x := by
          dsimp only [target3]
          split_ifs with hxW
          · intro hmem
            have hpC := (Finset.mem_filter.mp hxW).2
            have hfpC := (Finset.mem_filter.mp hpC).2
            exact hBC_zero u₀ hu₀B _ hfpC ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hmem).1).symm
          · simp [SimpleGraph.mem_neighborFinset]
        have hsub : target3 x \ ({u₀, w} ∪ DT.V₂.image f₂) =
            target3 x \ (insert w (V₂L.image f₂)) := by
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, not_or]
          have hztL : z ∈ target3 x → z ∈ L := fun hz => by
            dsimp only [target3] at hz; split_ifs at hz <;> exact (Finset.mem_inter.mp hz).2
          constructor
          · rintro ⟨hz, ⟨_, hzw⟩, hzi⟩
            exact ⟨hz, hzw, fun h => hzi (Finset.image_subset_image (Finset.filter_subset _ _) h)⟩
          · rintro ⟨hz, hzw, hzi⟩
            refine ⟨hz, ⟨fun hzu => hu₀_not (hzu ▸ hz), hzw⟩, ?_⟩
            intro hzimg
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hzimg
            exact hzi (Finset.mem_image_of_mem f₂ (Finset.mem_filter.mpr ⟨ha, hztL hz⟩))
        rw [hsub]
        have h1 := Finset.le_card_sdiff (insert w (V₂L.image f₂)) (target3 x)
        have h2 : (insert w (V₂L.image f₂)).card ≤ 1 + V₂L.card := by
          have := Finset.card_insert_le w (V₂L.image f₂)
          have := Finset.card_image_le (f := f₂) (s := V₂L)
          omega
        have h3 : k ≤ 2 * (target3 x).card := by
          dsimp only [target3]
          split_ifs with hxW
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hxW).2).2).2
          · exact hu₀_deg
        omega)
    let φ : Fin (k + 1) → Fin n := fun x =>
      if x = DT.r₁ then u₀ else if x = DT.r₂ then w else if x ∈ DT.V₂ then f₂ x else f₃ x
    have hφ_inj : Set.InjOn φ (({DT.r₁, DT.r₂} ∪ DT.V₁' ∪ DT.V₂ ∪ ∅ ∪ W₂C : Finset (Fin (k + 1))) : Set _) := by
      have heq_set : ({DT.r₁, DT.r₂} ∪ DT.V₁' ∪ DT.V₂ ∪ ∅ ∪ W₂C : Finset (Fin (k + 1))) =
          {DT.r₁, DT.r₂} ∪ DT.V₂ ∪ (W₂C ∪ DT.V₁') := by ext x; simp; tauto
      rw [heq_set]
      exact injOn_piecewise2 DT.hr_ne
        DT.hr₁_V₂
        (by simp only [Finset.mem_union, not_or]; exact ⟨fun h => DT.hr₁_W₂ (Finset.filter_subset _ _ h), fun h => DT.hr₁_V₁ (DT.hV₁'_sub h)⟩)
        DT.hr₂_V₂
        (by simp only [Finset.mem_union, not_or]; exact ⟨fun h => DT.hr₂_W₂ (Finset.filter_subset _ _ h), fun h => DT.hr₂_V₁ (DT.hV₁'_sub h)⟩)
        (Finset.disjoint_union_right.mpr ⟨DT.hdisj_V₂_W₂.mono_right (Finset.filter_subset _ _),
          DT.hdisj_V₁_V₂.symm.mono_right DT.hV₁'_sub⟩)
        hwu₀_ne.symm hf₂_inj hf₂_av
        hf₃_inj (fun a ha => by
          have h := hf₃_av a ha
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at h
          exact ⟨h.1.1, h.1.2, h.2⟩)
    apply hno
    refine copy_of_diam5_partial G L hL_deg T DT DT.V₁' DT.V₂ ∅ W₂C DT.hV₁'_sub (le_refl _) (le_refl _) DT.hV₂'_sub
      (Finset.empty_subset _) (Finset.filter_subset _ _) φ hφ_inj ?_ ?_ ?_ (by simp) ?_ ?_ ?_ ?_ ?_
    · dsimp only [φ]; simp [DT.hr_ne.symm, hwu₀.symm]
    · intro x hx
      have hx1 : x ≠ DT.r₁ := fun h => DT.hr₁_V₁ (DT.hV₁'_sub (h ▸ hx))
      have hx2 : x ≠ DT.r₂ := fun h => DT.hr₂_V₁ (DT.hV₁'_sub (h ▸ hx))
      have hx3 : x ∉ DT.V₂ := Finset.disjoint_left.mp (DT.hdisj_V₁_V₂.mono_left DT.hV₁'_sub) hx
      have hxW : x ∉ W₂C := Finset.disjoint_right.mp hdisj_W₂C_V₁' hx
      dsimp only [φ]; simp [↓reduceIte, hx1, hx2, hx3]
      have ht := hf₃_t x (Finset.mem_union_right _ hx)
      simp only [target3, hxW, ↓reduceIte] at ht
      exact (SimpleGraph.mem_neighborFinset G u₀ _).mp (Finset.mem_inter.mp ht).1
    · intro x hx
      have hx1 : x ≠ DT.r₁ := fun h => DT.hr₁_V₂ (h ▸ hx)
      have hx2 : x ≠ DT.r₂ := fun h => DT.hr₂_V₂ (h ▸ hx)
      dsimp only [φ]; simp [↓reduceIte, DT.hr_ne.symm, hx1, hx2, hx]
      exact (SimpleGraph.mem_neighborFinset G w _).mp (Finset.mem_inter.mp (hf₂_t x hx)).1
    · intro z hz
      have hzW₂ : z ∈ DT.W₂ := (Finset.mem_filter.mp hz).1
      have hp : DT.pW₂ z ∈ DT.V₂ := DT.hV₂'_sub (DT.hpW₂_mem z hzW₂)
      have hp1 : DT.pW₂ z ≠ DT.r₁ := fun h => DT.hr₁_V₂ (h ▸ hp)
      have hp2 : DT.pW₂ z ≠ DT.r₂ := fun h => DT.hr₂_V₂ (h ▸ hp)
      have hz1 : z ≠ DT.r₁ := fun h => DT.hr₁_W₂ (h ▸ hzW₂)
      have hz2 : z ≠ DT.r₂ := fun h => DT.hr₂_W₂ (h ▸ hzW₂)
      have hz3 : z ∉ DT.V₂ := Finset.disjoint_right.mp DT.hdisj_V₂_W₂ hzW₂
      dsimp only [φ]; simp [hp1, hp2, hp, hz1, hz2, hz3, ↓reduceIte]
      have ht := hf₃_t z (Finset.mem_union_left _ hz)
      simp only [target3, hz, ↓reduceIte] at ht
      exact (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp ht).1
    · intro _; dsimp only [φ]; simp; exact hu₀L
    · intro hne; simp at hne
    · intro z hz
      rw [Finset.sdiff_empty] at hz
      have hp := DT.hpW₁_mem z hz
      have hp1 : DT.pW₁ z ≠ DT.r₁ := fun h => DT.hr₁_V₁ (DT.hV₁'_sub (h ▸ hp))
      have hp2 : DT.pW₁ z ≠ DT.r₂ := fun h => DT.hr₂_V₁ (DT.hV₁'_sub (h ▸ hp))
      have hp3 : DT.pW₁ z ∉ DT.V₂ := Finset.disjoint_left.mp (DT.hdisj_V₁_V₂.mono_left DT.hV₁'_sub) hp
      have hpW : DT.pW₁ z ∉ W₂C := Finset.disjoint_right.mp hdisj_W₂C_V₁' hp
      dsimp only [φ]; simp [hp1, hp2, hp3, ↓reduceIte]
      have ht := hf₃_t _ (Finset.mem_union_right _ hp)
      simp only [target3, hpW, ↓reduceIte] at ht
      exact (Finset.mem_inter.mp ht).2
    · intro z hz
      rw [Finset.mem_sdiff] at hz
      have hp : DT.pW₂ z ∈ DT.V₂ := DT.hV₂'_sub (DT.hpW₂_mem z hz.1)
      have hp1 : DT.pW₂ z ≠ DT.r₁ := fun h => DT.hr₁_V₂ (h ▸ hp)
      have hp2 : DT.pW₂ z ≠ DT.r₂ := fun h => DT.hr₂_V₂ (h ▸ hp)
      dsimp only [φ]; simp [hp1, hp2, hp, ↓reduceIte]
      have hfp := (Finset.mem_inter.mp (hf₂_t _ hp)).2
      rcases Finset.mem_union.mp hfp with hfpC | hfpL
      · have hzC : z ∈ W₂C := Finset.mem_filter.mpr ⟨hz.1, Finset.mem_filter.mpr ⟨hp, hfpC⟩⟩
        exact absurd hzC hz.2
      · exact hfpL

  have hV₁V₂_lt : 2 * (DT.V₁.card + DT.V₂.card) < k := by
    have := DT.hcard; have := DT.hV₁'_card; omega

  -- =========================================================================
  -- CLAIM 8 (eq. 16): Let `Nt = {v ∈ L | ∃ u ∈ B ∪ C, G.Adj v u}`.
  -- Then `Nt ⊆ A` and `∀ v ∈ Nt, 4 * deg_L(v) < k`!
  -- =========================================================================
  let Nt : Finset (Fin n) := L.filter fun v => ∃ u ∈ B ∪ C, G.Adj v u
  have hNt_sub_A : Nt ⊆ A := by
    intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨u, huBC, hvu⟩ := hv.2
    have hvnotB : v ∉ B := fun hvB => by
      rcases Finset.mem_union.mp huBC with huB | huC
      · exact hB_indep v hvB u huB hvu
      · exact hBC_zero v hvB u huC hvu
    exact (Finset.mem_union.mp (hAB_union.symm ▸ hv.1)).resolve_right hvnotB
  have hNt_degL : ∀ v ∈ Nt, 4 * degIn G L v < k := by
    intro v hvNt
    by_contra hge
    have hv_deg : k ≤ 4 * degIn G L v := by omega
    obtain ⟨u, huBC, hvu⟩ := (Finset.mem_filter.mp hvNt).2
    have hu_deg : k ≤ 2 * degIn G L u := by
      rcases Finset.mem_union.mp huBC with huB | huC
      · exact (Finset.mem_filter.mp huB).2
      · exact (Finset.mem_filter.mp huC).2
    have huv_ne : u ≠ v := G.ne_of_adj hvu.symm
    -- Map `r₁ ↦ u`, `r₂ ↦ v`, `V₂` into `N_L(v) \ {u, v}`, `V₁` into `N_L(u) \ ({u, v} ∪ f₂(V₂))`!
    obtain ⟨f₂, hf₂_t, hf₂_av, hf₂_inj⟩ := greedy_map_finset DT.V₂
      (fun _ => G.neighborFinset v ∩ L) {u, v} (fun _ _ => by
        have hv_not : v ∉ G.neighborFinset v ∩ L := by simp [SimpleGraph.mem_neighborFinset]
        have hsub : (G.neighborFinset v ∩ L) \ {u, v} = (G.neighborFinset v ∩ L) \ {u} := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
          constructor
          · rintro ⟨hz, hzu, _⟩; exact ⟨hz, hzu⟩
          · rintro ⟨hz, hzu⟩; exact ⟨hz, hzu, fun hzv => hv_not (hzv ▸ hz)⟩
        rw [hsub]
        have := Finset.le_card_sdiff {u} (G.neighborFinset v ∩ L)
        simp at this; unfold degIn at hv_deg; omega)
    obtain ⟨f₁, hf₁_t, hf₁_av, hf₁_inj⟩ := greedy_map_finset DT.V₁
      (fun _ => G.neighborFinset u ∩ L) ({u, v} ∪ DT.V₂.image f₂) (fun _ _ => by
        have hu_not : u ∉ G.neighborFinset u ∩ L := by simp [SimpleGraph.mem_neighborFinset]
        have hsub : (G.neighborFinset u ∩ L) \ ({u, v} ∪ DT.V₂.image f₂) =
            (G.neighborFinset u ∩ L) \ (insert v (DT.V₂.image f₂)) := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, not_or]
          constructor
          · rintro ⟨hz, ⟨_, hzv⟩, hzi⟩; exact ⟨hz, hzv, hzi⟩
          · rintro ⟨hz, hzv, hzi⟩; exact ⟨hz, ⟨fun hzu => hu_not (hzu ▸ hz), hzv⟩, hzi⟩
        rw [hsub]
        have h1 := Finset.le_card_sdiff (insert v (DT.V₂.image f₂)) (G.neighborFinset u ∩ L)
        have h2 : (insert v (DT.V₂.image f₂)).card ≤ 1 + DT.V₂.card := by
          have := Finset.card_insert_le v (DT.V₂.image f₂)
          have := Finset.card_image_le (f := f₂) (s := DT.V₂)
          omega
        unfold degIn at hu_deg
        omega)
    let φ : Fin (k + 1) → Fin n := fun x =>
      if x = DT.r₁ then u else if x = DT.r₂ then v else if x ∈ DT.V₂ then f₂ x else f₁ x
    have hφ_inj : Set.InjOn φ (({DT.r₁, DT.r₂} ∪ DT.V₁ ∪ DT.V₂ ∪ ∅ ∪ ∅ : Finset (Fin (k + 1))) : Set _) := by
      have heq_set : ({DT.r₁, DT.r₂} ∪ DT.V₁ ∪ DT.V₂ ∪ ∅ ∪ ∅ : Finset (Fin (k + 1))) =
          {DT.r₁, DT.r₂} ∪ DT.V₂ ∪ DT.V₁ := by ext x; simp; tauto
      rw [heq_set]
      exact injOn_piecewise2 DT.hr_ne
        DT.hr₁_V₂ DT.hr₁_V₁
        DT.hr₂_V₂ DT.hr₂_V₁
        DT.hdisj_V₁_V₂.symm
        huv_ne hf₂_inj (fun a ha => by
          have h := hf₂_av a ha; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h)
        hf₁_inj (fun a ha => by
          have h := hf₁_av a ha
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at h
          exact ⟨h.1.1, h.1.2, h.2⟩)
    apply hno
    refine copy_of_diam5_partial G L hL_deg T DT DT.V₁ DT.V₂ ∅ ∅ (le_refl _) DT.hV₁'_sub (le_refl _) DT.hV₂'_sub
      (Finset.empty_subset _) (Finset.empty_subset _) φ hφ_inj ?_ ?_ ?_ (by simp) (by simp) ?_ ?_ ?_ ?_
    · dsimp only [φ]; simp [DT.hr_ne.symm, hvu.symm]
    · intro x hx
      have hx1 : x ≠ DT.r₁ := fun h => DT.hr₁_V₁ (h ▸ hx)
      have hx2 : x ≠ DT.r₂ := fun h => DT.hr₂_V₁ (h ▸ hx)
      have hx3 : x ∉ DT.V₂ := Finset.disjoint_left.mp DT.hdisj_V₁_V₂ hx
      dsimp only [φ]; simp [↓reduceIte, hx1, hx2, hx3]
      exact (SimpleGraph.mem_neighborFinset G u _).mp (Finset.mem_inter.mp (hf₁_t x hx)).1
    · intro x hx
      have hx1 : x ≠ DT.r₁ := fun h => DT.hr₁_V₂ (h ▸ hx)
      have hx2 : x ≠ DT.r₂ := fun h => DT.hr₂_V₂ (h ▸ hx)
      dsimp only [φ]; simp [↓reduceIte, DT.hr_ne.symm, hx1, hx2, hx]
      exact (SimpleGraph.mem_neighborFinset G v _).mp (Finset.mem_inter.mp (hf₂_t x hx)).1
    · intro hne; simp at hne
    · intro hne; simp at hne
    · intro z hz
      rw [Finset.sdiff_empty] at hz
      have hp : DT.pW₁ z ∈ DT.V₁ := DT.hV₁'_sub (DT.hpW₁_mem z hz)
      have hp1 : DT.pW₁ z ≠ DT.r₁ := fun h => DT.hr₁_V₁ (h ▸ hp)
      have hp2 : DT.pW₁ z ≠ DT.r₂ := fun h => DT.hr₂_V₁ (h ▸ hp)
      have hp3 : DT.pW₁ z ∉ DT.V₂ := Finset.disjoint_left.mp DT.hdisj_V₁_V₂ hp
      dsimp only [φ]; simp [hp1, hp2, hp3, ↓reduceIte]
      exact (Finset.mem_inter.mp (hf₁_t _ hp)).2
    · intro z hz
      rw [Finset.sdiff_empty] at hz
      have hp : DT.pW₂ z ∈ DT.V₂ := DT.hV₂'_sub (DT.hpW₂_mem z hz)
      have hp1 : DT.pW₂ z ≠ DT.r₁ := fun h => DT.hr₁_V₂ (h ▸ hp)
      have hp2 : DT.pW₂ z ≠ DT.r₂ := fun h => DT.hr₂_V₂ (h ▸ hp)
      dsimp only [φ]; simp [hp1, hp2, hp, ↓reduceIte]
      exact (Finset.mem_inter.mp (hf₂_t _ hp)).2

  -- =========================================================================
  -- FINAL DOUBLE-COUNTING CONTRADICTION (lines 389–413 of Piguet–Stein 2008)!
  -- =========================================================================
  have hCLD_union : (C ∪ L) ∪ D = Finset.univ := by
    rw [Finset.union_right_comm, hCD_union, Finset.union_comm, hLS_union]
  have hCLD_disj : Disjoint (C ∪ L) D :=
    Finset.disjoint_union_left.mpr ⟨hCD_disj, hLS_disj.mono_right hD_sub_S⟩
  have hdisj_CL : Disjoint C L := hLS_disj.symm.mono_left hC_sub_S
  have hdeg_split : ∀ a : Fin n, G.degree a = degIn G C a + degIn G L a + degIn G D a := fun a => by
    rw [← degIn_univ G a, ← hCLD_union, degIn_union_of_disjoint G hCLD_disj,
        degIn_union_of_disjoint G hdisj_CL]
  -- Step A: `4 * e(D, L) ≤ 2 * k * |D|` AND `4 * e(D, L) + 4 * e(B ∪ C, Nt) ≥ 2 * k * |A| + k * |Nt| + 4 * k * |B|`.
  have hEDL_up : 4 * edgesBetween G D L ≤ D.card * (2 * k) := by
    calc 4 * edgesBetween G D L = ∑ d ∈ D, 4 * degIn G L d := by unfold edgesBetween; rw [Finset.mul_sum]
      _ ≤ ∑ _d ∈ D, 2 * k := Finset.sum_le_sum fun d hd => by
          have := (Finset.mem_filter.mp hd).2; omega
      _ = D.card * (2 * k) := by simp
  have hEDL_lo : A.card * (2 * k) + Nt.card * k + B.card * (4 * k) ≤
      4 * edgesBetween G L D + 4 * edgesBetween G (B ∪ C) Nt := by
    have hANt_split : (A \ Nt) ∪ Nt = A := Finset.sdiff_union_of_subset hNt_sub_A
    have hANt_disj : Disjoint (A \ Nt) Nt := Finset.sdiff_disjoint
    have hBC_disj : Disjoint B C := hLS_disj.mono hB_sub_L hC_sub_S
    conv_rhs =>
      rw [← hAB_union, edgesBetween_union_left G hAB_disj, ← hANt_split,
          edgesBetween_union_left G hANt_disj, edgesBetween_union_left G hBC_disj]
    have h1 : (A \ Nt).card * (2 * k) ≤ 4 * edgesBetween G (A \ Nt) D := by
      calc (A \ Nt).card * (2 * k) = ∑ _a ∈ A \ Nt, 2 * k := by simp
        _ ≤ ∑ a ∈ A \ Nt, 4 * degIn G D a := Finset.sum_le_sum fun a ha => by
            have haA : a ∈ A := (Finset.mem_sdiff.mp ha).1
            have haL : a ∈ L := hA_sub_L haA
            have ha_notX : a ∉ X := by rw [hX_eq_B]; exact Finset.disjoint_left.mp hAB_disj haA
            have ha_lt : 2 * degIn G (C ∪ L) a < k := by
              simp only [X, Finset.mem_filter, haL, true_and, not_le] at ha_notX; exact ha_notX
            rw [degIn_union_of_disjoint G hdisj_CL] at ha_lt
            have := hdeg_split a; have := hL_deg a haL; omega
        _ = 4 * edgesBetween G (A \ Nt) D := (Finset.mul_sum _ _ _).symm
    have h2 : Nt.card * (3 * k) ≤ 4 * edgesBetween G Nt D + 4 * edgesBetween G C Nt := by
      rw [edgesBetween_symm G C Nt]
      calc Nt.card * (3 * k) = ∑ _a ∈ Nt, 3 * k := by simp
        _ ≤ ∑ a ∈ Nt, (4 * degIn G D a + 4 * degIn G C a) := Finset.sum_le_sum fun a ha => by
            have haL : a ∈ L := (Finset.mem_filter.mp ha).1
            have := hNt_degL a ha; have := hdeg_split a; have := hL_deg a haL; omega
        _ = 4 * edgesBetween G Nt D + 4 * edgesBetween G Nt C := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
    have h3 : B.card * (4 * k) ≤ 4 * edgesBetween G B D + 4 * edgesBetween G B Nt := by
      calc B.card * (4 * k) = ∑ _b ∈ B, 4 * k := by simp
        _ ≤ ∑ b ∈ B, (4 * degIn G D b + 4 * degIn G Nt b) := Finset.sum_le_sum fun b hb => by
            have hbL : b ∈ L := hB_sub_L hb
            have hdegC0 : degIn G C b = 0 := by
              rw [degIn_eq_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro c hc; exact hBC_zero b hb c hc
            have hdegL_eq : degIn G L b = degIn G Nt b := by
              unfold degIn; congr 1; ext v
              simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Nt, Finset.mem_filter]
              exact ⟨fun ⟨hbv, hvL⟩ => ⟨hbv, hvL, b, Finset.mem_union_left _ hb, hbv.symm⟩,
                     fun ⟨hbv, hvL, _⟩ => ⟨hbv, hvL⟩⟩
            have := hdeg_split b; have := hL_deg b hbL; omega
        _ = 4 * edgesBetween G B D + 4 * edgesBetween G B Nt := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
    have hA_card : (A \ Nt).card + Nt.card = A.card := Finset.card_sdiff_add_card_eq_card hNt_sub_A
    have h_alg : A.card * (2 * k) + Nt.card * k = (A \ Nt).card * (2 * k) + Nt.card * (3 * k) := by
      rw [← hA_card]; ring
    omega
  -- Step B: `4 * e(B ∪ C, Nt) ≤ 2 * k * |Nt|`, yielding `2 * |B| + 2 * |C| ≤ |Nt|`!
  have hEBCNt_up : 4 * edgesBetween G (B ∪ C) Nt ≤ Nt.card * (2 * k) := by
    rw [edgesBetween_symm]
    calc 4 * edgesBetween G Nt (B ∪ C) = ∑ a ∈ Nt, 4 * degIn G (B ∪ C) a := by
          unfold edgesBetween; rw [Finset.mul_sum]
      _ ≤ ∑ _a ∈ Nt, 2 * k := Finset.sum_le_sum fun a ha => by
          have haA : a ∈ A := hNt_sub_A ha
          have haL : a ∈ L := hA_sub_L haA
          have ha_notX : a ∉ X := by rw [hX_eq_B]; exact Finset.disjoint_left.mp hAB_disj haA
          have ha_lt : 2 * degIn G (C ∪ L) a < k := by
            simp only [X, Finset.mem_filter, haL, true_and, not_le] at ha_notX; exact ha_notX
          have hsub : B ∪ C ⊆ C ∪ L := Finset.union_subset
            (Finset.Subset.trans hB_sub_L Finset.subset_union_right) Finset.subset_union_left
          have hle := degIn_mono G hsub a
          omega
      _ = Nt.card * (2 * k) := by simp
  have h2BC_le_Nt : 2 * B.card + 2 * C.card ≤ Nt.card := by
    have hL_card : A.card + B.card = L.card := by
      rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]
    have hS_card : C.card + D.card = S.card := by
      rw [← Finset.card_union_of_disjoint hCD_disj, hCD_union]
    rw [edgesBetween_symm G L D] at hEDL_lo
    have h_mul : (2 * B.card + 2 * C.card) * k ≤ Nt.card * k := by
      have h1 : (A.card + B.card) * (2 * k) = A.card * (2 * k) + B.card * (2 * k) := by ring
      have h2 : (C.card + D.card) * (2 * k) = C.card * (2 * k) + D.card * (2 * k) := by ring
      have h3 : S.card * (2 * k) ≤ L.card * (2 * k) := Nat.mul_le_mul_right _ hS_le_L
      rw [← hL_card, ← hS_card] at h3
      have h4 : (2 * B.card + 2 * C.card) * k = B.card * (2 * k) + C.card * (2 * k) := by ring
      have h5 : Nt.card * (2 * k) = Nt.card * k + Nt.card * k := by ring
      have h6 : B.card * (4 * k) = B.card * (2 * k) + B.card * (2 * k) := by ring
      omega
    exact Nat.le_of_mul_le_mul_right h_mul (by omega)
  -- Step C: Final count on `e(A, S)` giving `|L| < |S|`, contradiction!
  have hEAS_lo : A.card * (2 * k) + Nt.card * k ≤ 4 * edgesBetween G A S := by
    have hANt_split : (A \ Nt) ∪ Nt = A := Finset.sdiff_union_of_subset hNt_sub_A
    have hANt_disj : Disjoint (A \ Nt) Nt := Finset.sdiff_disjoint
    conv_rhs => rw [← hANt_split]
    rw [edgesBetween_union_left G hANt_disj, Nat.mul_add]
    have hA_card : (A \ Nt).card + Nt.card = A.card := Finset.card_sdiff_add_card_eq_card hNt_sub_A
    have h_alg : A.card * (2 * k) + Nt.card * k = (A \ Nt).card * (2 * k) + Nt.card * (3 * k) := by
      rw [← hA_card]; ring
    rw [h_alg]
    refine Nat.add_le_add ?_ ?_
    · calc (A \ Nt).card * (2 * k) = ∑ _a ∈ A \ Nt, 2 * k := by simp
        _ ≤ ∑ a ∈ A \ Nt, 4 * degIn G S a := Finset.sum_le_sum fun a ha => by
            have haA : a ∈ A := (Finset.mem_sdiff.mp ha).1
            have haL : a ∈ L := hA_sub_L haA
            have ha_lt : 2 * degIn G L a < k := (Finset.mem_filter.mp haA).2
            have hsp : G.degree a = degIn G L a + degIn G S a := by
              rw [← degIn_univ G a, ← hLS_union, degIn_union_of_disjoint G hLS_disj]
            have := hL_deg a haL; omega
        _ = 4 * edgesBetween G (A \ Nt) S := (Finset.mul_sum _ _ _).symm
    · calc Nt.card * (3 * k) = ∑ _a ∈ Nt, 3 * k := by simp
        _ ≤ ∑ a ∈ Nt, 4 * degIn G S a := Finset.sum_le_sum fun a ha => by
            have haL : a ∈ L := (Finset.mem_filter.mp ha).1
            have ha_lt : 4 * degIn G L a < k := hNt_degL a ha
            have hsp : G.degree a = degIn G L a + degIn G S a := by
              rw [← degIn_univ G a, ← hLS_union, degIn_union_of_disjoint G hLS_disj]
            have := hL_deg a haL; omega
        _ = 4 * edgesBetween G Nt S := (Finset.mul_sum _ _ _).symm
  have hEAS_up : 4 * edgesBetween G A S < D.card * (2 * k) + C.card * (4 * k) := by
    calc 4 * edgesBetween G A S ≤ 4 * edgesBetween G L S :=
          Nat.mul_le_mul_left 4 (edgesBetween_mono_left G hA_sub_L)
      _ = 4 * edgesBetween G S L := by rw [edgesBetween_symm]
      _ = 4 * edgesBetween G C L + 4 * edgesBetween G D L := by
          rw [← hCD_union, edgesBetween_union_left G hCD_disj, Nat.mul_add]
      _ < C.card * (4 * k) + D.card * (2 * k) := by
          have hCL : 4 * edgesBetween G C L ≤ C.card * (4 * k) := by
            calc 4 * edgesBetween G C L = ∑ c ∈ C, 4 * degIn G L c := by
                  unfold edgesBetween; rw [Finset.mul_sum]
              _ ≤ ∑ _c ∈ C, 4 * k := Finset.sum_le_sum fun c hc => by
                  rw [hS_degL c (hC_sub_S hc)]; have := hS_deg c (hC_sub_S hc); omega
              _ = C.card * (4 * k) := by simp
          have hDL : 4 * edgesBetween G D L < D.card * (2 * k) := by
            calc 4 * edgesBetween G D L = ∑ d ∈ D, 4 * degIn G L d := by
                  unfold edgesBetween; rw [Finset.mul_sum]
              _ < ∑ _d ∈ D, 2 * k := Finset.sum_lt_sum_of_nonempty hDne fun d hd => by
                  have := (Finset.mem_filter.mp hd).2; omega
              _ = D.card * (2 * k) := by simp
          omega
      _ = D.card * (2 * k) + C.card * (4 * k) := Nat.add_comm _ _
  have hL_card : A.card + B.card = L.card := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]
  have hS_card : C.card + D.card = S.card := by
    rw [← Finset.card_union_of_disjoint hCD_disj, hCD_union]
  have h_final : (L.card + C.card) * (2 * k) < (S.card + C.card) * (2 * k) := by
    have h1 : (L.card + C.card) * (2 * k) = A.card * (2 * k) + (2 * B.card + 2 * C.card) * k := by
      rw [← hL_card]; ring
    have h2 : (2 * B.card + 2 * C.card) * k ≤ Nt.card * k := Nat.mul_le_mul_right k h2BC_le_Nt
    have h3 : (S.card + C.card) * (2 * k) = D.card * (2 * k) + C.card * (4 * k) := by
      rw [← hS_card]; ring
    omega
  have h_lt : L.card + C.card < S.card + C.card := Nat.lt_of_mul_lt_mul_right h_final
  omega

end PiguetStein

end LKS_Diam5

namespace OMA.LKSDiam67

open SimpleGraph

/-! ### Part 1: 10-Line Reduction to Independent Small-Degree Set `S` -/

/-- Delete all edges between vertices of degree `< k`. Preserves `L` and makes `S` independent! -/
def trimSS {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ (k ≤ G.degree u ∨ k ≤ G.degree v)
  symm := ⟨fun _ _ ⟨h, hd⟩ => ⟨h.symm, hd.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => G.loopless.irrefl _ h⟩

instance {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    DecidableRel (trimSS k G).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ (k ≤ G.degree u ∨ k ≤ G.degree v)))

lemma trimSS_le {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    trimSS k G ≤ G :=
  fun _ _ h => h.1

lemma trimSS_degree_eq_of_ge {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u : Fin n} (hu : k ≤ G.degree u) :
    (trimSS k G).degree u = G.degree u := by
  simp only [SimpleGraph.degree]
  congr 1
  ext v
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
  simp [trimSS, hu]

lemma trimSS_half_high {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card) :
    n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ (trimSS k G).degree v).card := by
  have hsub : (Finset.univ.filter fun v : Fin n => k ≤ G.degree v) ⊆
      (Finset.univ.filter fun v : Fin n => k ≤ (trimSS k G).degree v) := by
    intro v hv
    rw [Finset.mem_filter] at hv ⊢
    refine ⟨Finset.mem_univ v, ?_⟩
    rw [trimSS_degree_eq_of_ge k G hv.2]
    exact hv.2
  have hle := Finset.card_le_card hsub
  omega

lemma trimSS_S_indep {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (hu : (trimSS k G).degree u < k) (hv : (trimSS k G).degree v < k) :
    ¬ (trimSS k G).Adj u v := by
  intro hadj
  rcases hadj.2 with hGu | hGv
  · rw [trimSS_degree_eq_of_ge k G hGu] at hu; omega
  · rw [trimSS_degree_eq_of_ge k G hGv] at hv; omega

/-! ### Part 2: Embedding Paths and 1-Leaf Caterpillars from a Path of Length `k` -/

/-- A path of length `k` (`k + 1` vertices) in `G`. -/
def HasPath {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ f : Fin (k + 1) → Fin n, Function.Injective f ∧ ∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ)

/-- If `S` is independent and `G` has a path of length `k`, then for any `j : Fin k`,
    `G` contains a path of length `k - 1` (`k` vertices) with a pendant leaf attached at `j`! -/
lemma embed_pendant_of_path {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hInd : ∀ u v, G.degree u < k → G.degree v < k → ¬ G.Adj u v)
    (hP : HasPath G k) (j : Fin k) :
    ∃ g : Fin (k + 1) → Fin n, Function.Injective g ∧
      (∀ i : Fin (k - 1), G.Adj (g ⟨i.1, by omega⟩) (g ⟨i.1 + 1, by omega⟩)) ∧
      G.Adj (g ⟨j.1, by omega⟩) (g ⟨k, by omega⟩) := by
  rcases hP with ⟨f, hfinj, hfadj⟩
  have hshift : ∃ s : Fin 2, k ≤ G.degree (f ⟨j.1 + s.1, by omega⟩) := by
    by_cases h0 : k ≤ G.degree (f ⟨j.1, by omega⟩)
    · exact ⟨0, h0⟩
    · refine ⟨1, ?_⟩
      by_contra h1
      have hadj : G.Adj (f j.castSucc) (f j.succ) := hfadj j
      have h0' : G.degree (f j.castSucc) < k := by
        change G.degree (f ⟨j.1, _⟩) < k; omega
      have h1' : G.degree (f j.succ) < k := by
        have h1'' : ¬ k ≤ G.degree (f j.succ) := by simpa [Fin.succ] using h1
        omega
      exact hInd _ _ h0' h1' hadj
  rcases hshift with ⟨s, hdeg⟩
  let used : Finset (Fin n) := (Finset.univ : Finset (Fin k)).image (fun i => f ⟨i.1 + s.1, by omega⟩)
  have hused_card : used.card = k := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have := hfinj hab
      exact Fin.ext (by simp only [Fin.mk.injEq] at this; omega)
  have hself_mem : f ⟨j.1 + s.1, by omega⟩ ∈ used :=
    Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have hself_not_nb : f ⟨j.1 + s.1, by omega⟩ ∉ G.neighborFinset (f ⟨j.1 + s.1, by omega⟩) := by
    simp [SimpleGraph.mem_neighborFinset]
  have hsub_card : (G.neighborFinset (f ⟨j.1 + s.1, by omega⟩) \ used).card ≥ 1 := by
    have hnb : (G.neighborFinset (f ⟨j.1 + s.1, by omega⟩)).card ≥ k := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg
    have hinter_sub : G.neighborFinset (f ⟨j.1 + s.1, by omega⟩) ∩ used ⊆
        used.erase (f ⟨j.1 + s.1, by omega⟩) := by
      intro x hx
      rw [Finset.mem_inter] at hx
      exact Finset.mem_erase.mpr ⟨fun heq => hself_not_nb (heq ▸ hx.1), hx.2⟩
    have hinter_le : (G.neighborFinset (f ⟨j.1 + s.1, by omega⟩) ∩ used).card ≤ k - 1 := by
      have h1 := Finset.card_le_card hinter_sub
      rw [Finset.card_erase_of_mem hself_mem, hused_card] at h1
      exact h1
    have hk0 : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
    have hsdiff := Finset.card_sdiff_add_card_inter (G.neighborFinset (f ⟨j.1 + s.1, by omega⟩)) used
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hsub_card)
  rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hy
  let g : Fin (k + 1) → Fin n := fun i =>
    if hi : i.1 < k then f ⟨i.1 + s.1, by omega⟩ else y
  refine ⟨g, ?_, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a.1 < k <;> by_cases hb : b.1 < k
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      have := hfinj hab
      exact Fin.ext (by simp only [Fin.mk.injEq] at this; omega)
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      exfalso
      exact hy.2 (hab ▸ Finset.mem_image.mpr ⟨⟨a.1, ha⟩, Finset.mem_univ _, rfl⟩)
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      exfalso
      exact hy.2 (hab.symm ▸ Finset.mem_image.mpr ⟨⟨b.1, hb⟩, Finset.mem_univ _, rfl⟩)
    · exact Fin.ext (by omega)
  · intro i
    have hi1 : i.1 < k := by omega
    have hi2 : i.1 + 1 < k := by omega
    simp only [g, hi1, hi2, ↓reduceDIte]
    have := hfadj ⟨i.1 + s.1, by omega⟩
    simpa [Fin.castSucc, Fin.succ, Nat.add_right_comm] using this
  · have hj : j.1 < k := j.2
    have hk : ¬ k < k := Nat.lt_irrefl k
    simp only [g, hj, hk, ↓reduceDIte]
    exact hy.1

/-! ### Part 3: Tree-Diameter Trichotomy for `4 ≤ k ≤ 7` -/

lemma walk_mem_edges_consec {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    {x y : V} (hmem : s(x, y) ∈ p.edges) :
    ∃ i : ℕ, i < p.length ∧
      ((x = p.getVert i ∧ y = p.getVert (i + 1)) ∨ (y = p.getVert i ∧ x = p.getVert (i + 1))) := by
  induction p with
  | nil => simp at hmem
  | cons hxy q ih =>
    simp only [Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with hhead | htail
    · rw [Sym2.eq_iff] at hhead
      refine ⟨0, by simp, ?_⟩
      rcases hhead with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨rfl, by simp [Walk.getVert_cons_succ]⟩
      · right; exact ⟨rfl, by simp [Walk.getVert_cons_succ]⟩
    · rcases ih htail with ⟨i, hi, hpair⟩
      exact ⟨i + 1, by simp; omega, by simpa [Walk.getVert_cons_succ] using hpair⟩

/-- Every tree `T` on `k + 1` vertices (`4 ≤ k ≤ 7`) either has diameter `≤ 5`,
    OR is a path `P_{k+1}` (when `k = 6, 7`),
    OR has `k = 7` and is `P_7` plus 1 pendant leaf at some `j < 7`! -/
lemma tree_diam_trichotomy_le_7 {k : ℕ} (hk4 : 4 ≤ k) (hk7 : k ≤ 7)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) :
    (∀ u v : Fin (k + 1), T.dist u v ≤ 5) ∨
    (∃ e : Fin (k + 1) ≃ Fin (k + 1),
      ∀ a b : Fin (k + 1), T.Adj (e a) (e b) → a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) ∨
    (k = 7 ∧ ∃ (e : Fin (k + 1) ≃ Fin (k + 1)) (j : Fin k),
      ∀ a b : Fin (k + 1), T.Adj (e a) (e b) →
        (a.1 < k ∧ b.1 < k ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1)) ∨
        (a.1 = j.1 ∧ b.1 = k) ∨ (a.1 = k ∧ b.1 = j.1)) := by
  classical
  by_cases hdiam : ∀ u v : Fin (k + 1), T.dist u v ≤ 5
  · exact Or.inl hdiam
  · right
    push Not at hdiam
    rcases hdiam with ⟨u, v, huv⟩
    obtain ⟨p0, hp0_len⟩ := (hT.connected u v).exists_walk_length_eq_dist
    let p := p0.bypass
    have hp_path : p.IsPath := p0.bypass_isPath
    have hp_len : p.length = T.dist u v :=
      le_antisymm (p0.length_bypass_le_length.trans (le_of_eq hp0_len)) (T.dist_le p)
    have hnd : p.support.Nodup := hp_path.support_nodup
    have hlen_supp : p.support.length = p.length + 1 := Walk.length_support p
    have hcard_le : p.length + 1 ≤ k + 1 := by
      have h1 : p.support.toFinset.card ≤ (Finset.univ : Finset (Fin (k + 1))).card :=
        Finset.card_le_card (Finset.subset_univ _)
      rw [List.toFinset_card_of_nodup hnd, hlen_supp, Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    have hplen_ge : 6 ≤ p.length := by omega
    have hplen_le : p.length ≤ k := by omega
    have hedge_card : T.edgeFinset.card = k := by
      have h := hT.card_edgeFinset
      simp only [Fintype.card_fin] at h
      omega
    have hp_edges_sub : p.edges.toFinset ⊆ T.edgeFinset := by
      intro e he
      rw [List.mem_toFinset] at he
      exact SimpleGraph.mem_edgeFinset.mpr (Walk.edges_subset_edgeSet p he)
    have hp_edges_card : p.edges.toFinset.card = p.length := by
      rw [List.toFinset_card_of_nodup hp_path.edges_nodup, Walk.length_edges]
    by_cases hfull : p.length = k
    · left
      let f : Fin (k + 1) → Fin (k + 1) := fun i => p.getVert i.1
      have hfinj : Function.Injective f := by
        intro a b hab
        have h1 : p.support[a.1]'(by rw [hlen_supp]; omega) =
            p.support[b.1]'(by rw [hlen_supp]; omega) := by
          rw [← Walk.getVert_eq_support_getElem p (by omega),
            ← Walk.getVert_eq_support_getElem p (by omega)]
          exact hab
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1)
      let e : Fin (k + 1) ≃ Fin (k + 1) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
      refine ⟨e, fun a b hadj => ?_⟩
      have heq_edges : p.edges.toFinset = T.edgeFinset :=
        Finset.eq_of_subset_of_card_le hp_edges_sub (by rw [hp_edges_card, hedge_card, hfull])
      have hmem : s(e a, e b) ∈ p.edges := by
        have : s(e a, e b) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
        rwa [← heq_edges, List.mem_toFinset] at this
      rcases walk_mem_edges_consec p hmem with ⟨i, hi, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
      · have ha' : a.1 = i := by
          have := hfinj (show f a = f ⟨i, by omega⟩ from ha)
          simpa using congr_arg Fin.val this
        have hb' : b.1 = i + 1 := by
          have := hfinj (show f b = f ⟨i + 1, by omega⟩ from hb)
          simpa using congr_arg Fin.val this
        left; omega
      · have ha' : a.1 = i + 1 := by
          have := hfinj (show f a = f ⟨i + 1, by omega⟩ from ha)
          simpa using congr_arg Fin.val this
        have hb' : b.1 = i := by
          have := hfinj (show f b = f ⟨i, by omega⟩ from hb)
          simpa using congr_arg Fin.val this
        right; omega
    · right
      have hk_eq : k = 7 := by omega
      have hplen_eq : p.length = 6 := by omega
      have hcomp_card : (Finset.univ \ p.support.toFinset).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          List.toFinset_card_of_nodup hnd, hlen_supp]
        omega
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcomp_card
      have hz_not_mem : z ∉ p.support := by
        have : z ∈ Finset.univ \ p.support.toFinset := by rw [hz_eq]; exact Finset.mem_singleton_self z
        rw [Finset.mem_sdiff, List.mem_toFinset] at this
        exact this.2
      have hmem_or_z : ∀ x : Fin (k + 1), x ∈ p.support ∨ x = z := by
        intro x
        by_cases hx : x ∈ p.support
        · exact Or.inl hx
        · right
          have : x ∈ Finset.univ \ p.support.toFinset :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by rwa [List.mem_toFinset]⟩
          rw [hz_eq, Finset.mem_singleton] at this
          exact this
      have hdeg_z : 1 ≤ T.degree z := by
        obtain ⟨q⟩ := hT.connected z u
        have hne : z ≠ u := fun heq => hz_not_mem (heq ▸ Walk.start_mem_support p)
        have hnil : ¬ q.Nil := Walk.not_nil_of_ne hne
        exact Finset.card_pos.mpr ⟨q.snd, (T.mem_neighborFinset z _).mpr (q.adj_snd hnil)⟩
      obtain ⟨w, hw_nb⟩ := Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega : 0 < (T.neighborFinset z).card)
      have hzw : T.Adj z w := (T.mem_neighborFinset z w).mp hw_nb
      have hw_mem : w ∈ p.support := (hmem_or_z w).resolve_right (T.ne_of_adj hzw).symm
      obtain ⟨j_nat, hj_lt, hj_eq⟩ := List.getElem_of_mem hw_mem
      have hj_lt_k : j_nat < k := by rw [hlen_supp] at hj_lt; omega
      let j : Fin k := ⟨j_nat, hj_lt_k⟩
      have hpw : p.getVert j.1 = w := by
        rw [Walk.getVert_eq_support_getElem p (by omega)]; exact hj_eq
      have hzw_not_p : s(z, w) ∉ p.edges := by
        intro hmem
        exact hz_not_mem (Walk.fst_mem_support_of_mem_edges p hmem)
      have heq_edges : insert s(z, w) p.edges.toFinset = T.edgeFinset := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro e he
          rw [Finset.mem_insert] at he
          rcases he with rfl | he
          · exact SimpleGraph.mem_edgeFinset.mpr hzw
          · exact hp_edges_sub he
        · rw [Finset.card_insert_of_notMem (by rwa [List.mem_toFinset]), hp_edges_card, hedge_card]
          omega
      let f : Fin (k + 1) → Fin (k + 1) := fun i =>
        if hi : i.1 < k then p.getVert i.1 else z
      have hfinj : Function.Injective f := by
        intro a b hab
        by_cases ha : a.1 < k <;> by_cases hb : b.1 < k
        · simp only [f, ha, hb, ↓reduceDIte] at hab
          have h1 : p.support[a.1]'(by rw [hlen_supp]; omega) =
              p.support[b.1]'(by rw [hlen_supp]; omega) := by
            rw [← Walk.getVert_eq_support_getElem p (by omega),
              ← Walk.getVert_eq_support_getElem p (by omega)]
            exact hab
          exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1)
        · simp only [f, ha, hb, ↓reduceDIte] at hab
          exfalso; exact hz_not_mem (hab ▸ Walk.getVert_mem_support p a.1)
        · simp only [f, ha, hb, ↓reduceDIte] at hab
          exfalso; exact hz_not_mem (hab.symm ▸ Walk.getVert_mem_support p b.1)
        · exact Fin.ext (by omega)
      let e : Fin (k + 1) ≃ Fin (k + 1) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
      have he_eq : ∀ x : Fin (k + 1), e x = f x := fun _ => rfl
      refine ⟨hk_eq, e, j, fun a b hadj => ?_⟩
      have hmem : s(e a, e b) ∈ insert s(z, w) p.edges.toFinset := by
        rw [heq_edges]; exact SimpleGraph.mem_edgeFinset.mpr hadj
      rw [Finset.mem_insert, List.mem_toFinset] at hmem
      rcases hmem with hzw_eq | hp_mem
      · rw [Sym2.eq_iff] at hzw_eq
        rcases hzw_eq with ⟨ha_z, hb_w⟩ | ⟨ha_w, hb_z⟩
        · have ha_k : a.1 = k := by
            have := hfinj (show f a = f ⟨k, by omega⟩ by rw [← he_eq, ha_z]; simp [f])
            simpa using congr_arg Fin.val this
          have hb_j : b.1 = j.1 := by
            have := hfinj (show f b = f ⟨j.1, by omega⟩ by rw [← he_eq, hb_w]; simp [f, j.2, hpw])
            simpa using congr_arg Fin.val this
          right; right; exact ⟨ha_k, hb_j⟩
        · have ha_j : a.1 = j.1 := by
            have := hfinj (show f a = f ⟨j.1, by omega⟩ by rw [← he_eq, ha_w]; simp [f, j.2, hpw])
            simpa using congr_arg Fin.val this
          have hb_k : b.1 = k := by
            have := hfinj (show f b = f ⟨k, by omega⟩ by rw [← he_eq, hb_z]; simp [f])
            simpa using congr_arg Fin.val this
          right; left; exact ⟨ha_j, hb_k⟩
      · left
        rcases walk_mem_edges_consec p hp_mem with ⟨i, hi, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
        · have ha' : a.1 = i := by
            have := hfinj (show f a = f ⟨i, by omega⟩ by rw [← he_eq, ha]; simp [f, show i < k by omega])
            simpa using congr_arg Fin.val this
          have hb' : b.1 = i + 1 := by
            have := hfinj (show f b = f ⟨i + 1, by omega⟩ by rw [← he_eq, hb]; simp [f, show i + 1 < k by omega])
            simpa using congr_arg Fin.val this
          exact ⟨by omega, by omega, Or.inl (by omega)⟩
        · have ha' : a.1 = i + 1 := by
            have := hfinj (show f a = f ⟨i + 1, by omega⟩ by rw [← he_eq, ha]; simp [f, show i + 1 < k by omega])
            simpa using congr_arg Fin.val this
          have hb' : b.1 = i := by
            have := hfinj (show f b = f ⟨i, by omega⟩ by rw [← he_eq, hb]; simp [f, show i < k by omega])
            simpa using congr_arg Fin.val this
          exact ⟨by omega, by omega, Or.inr (by omega)⟩

/-! ### Part 4: 2-End Extension Lemma, Erdős–Gallai for `P_5`, and `lks_path_6` -/

lemma fin5_inj {α : Type*} {a b c d e : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    Function.Injective ![a, b, c, d, e] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · exact absurd hij hab
  · exact absurd hij hac
  · exact absurd hij had
  · exact absurd hij hae
  · exact absurd hij.symm hab
  · exact absurd hij hbc
  · exact absurd hij hbd
  · exact absurd hij hbe
  · exact absurd hij.symm hac
  · exact absurd hij.symm hbc
  · exact absurd hij hcd
  · exact absurd hij hce
  · exact absurd hij.symm had
  · exact absurd hij.symm hbd
  · exact absurd hij.symm hcd
  · exact absurd hij hde
  · exact absurd hij.symm hae
  · exact absurd hij.symm hbe
  · exact absurd hij.symm hce
  · exact absurd hij.symm hde

lemma fin4_inj {α : Type*} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Function.Injective ![a, b, c, d] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · exact absurd hij hab
  · exact absurd hij hac
  · exact absurd hij had
  · exact absurd hij.symm hab
  · exact absurd hij hbc
  · exact absurd hij hbd
  · exact absurd hij.symm hac
  · exact absurd hij.symm hbc
  · exact absurd hij hcd
  · exact absurd hij.symm had
  · exact absurd hij.symm hbd
  · exact absurd hij.symm hcd

/-- **2-End Extension Lemma:** If `k ≥ 2` and `G` has a path of length `k - 2` (`k - 1` vertices)
    whose two endpoints both have degree `≥ k`, then `G` has a path of length `k` (`k + 1` vertices). -/
lemma hasPath_of_two_end_ext {n k : ℕ} (hk2 : 2 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin (k - 1) → Fin n) (hfinj : Function.Injective f)
    (hfadj : ∀ i : Fin (k - 2), G.Adj (f ⟨i.1, by omega⟩) (f ⟨i.1 + 1, by omega⟩))
    (hd0 : k ≤ G.degree (f ⟨0, by omega⟩))
    (hd1 : k ≤ G.degree (f ⟨k - 2, by omega⟩)) :
    HasPath G k := by
  let S0 : Finset (Fin n) := Finset.univ.image f
  have hS0_card : S0.card = k - 1 := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have h0_mem : f ⟨0, by omega⟩ ∈ S0 := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  have h0_not_nb : f ⟨0, by omega⟩ ∉ G.neighborFinset (f ⟨0, by omega⟩) := by
    simp [SimpleGraph.mem_neighborFinset]
  have hnb0_pos : 0 < (G.neighborFinset (f ⟨0, by omega⟩) \ S0).card := by
    have hnb : k ≤ (G.neighborFinset (f ⟨0, by omega⟩)).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hd0
    have hinter : (G.neighborFinset (f ⟨0, by omega⟩) ∩ S0).card ≤ k - 2 := by
      have hsub : G.neighborFinset (f ⟨0, by omega⟩) ∩ S0 ⊆ S0.erase (f ⟨0, by omega⟩) := by
        intro x hx; rw [Finset.mem_inter] at hx
        exact Finset.mem_erase.mpr ⟨fun heq => h0_not_nb (heq ▸ hx.1), hx.2⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem h0_mem, hS0_card] at h1; omega
    have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset (f ⟨0, by omega⟩)) S0
    omega
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hnb0_pos
  rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hx0
  let S1 : Finset (Fin n) := insert x0 S0
  have hS1_card : S1.card = k := by
    rw [Finset.card_insert_of_notMem hx0.2, hS0_card]; omega
  have h1_mem : f ⟨k - 2, by omega⟩ ∈ S1 :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨k - 2, by omega⟩, Finset.mem_univ _, rfl⟩)
  have h1_not_nb : f ⟨k - 2, by omega⟩ ∉ G.neighborFinset (f ⟨k - 2, by omega⟩) := by
    simp [SimpleGraph.mem_neighborFinset]
  have hnb1_pos : 0 < (G.neighborFinset (f ⟨k - 2, by omega⟩) \ S1).card := by
    have hnb : k ≤ (G.neighborFinset (f ⟨k - 2, by omega⟩)).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hd1
    have hinter : (G.neighborFinset (f ⟨k - 2, by omega⟩) ∩ S1).card ≤ k - 1 := by
      have hsub : G.neighborFinset (f ⟨k - 2, by omega⟩) ∩ S1 ⊆ S1.erase (f ⟨k - 2, by omega⟩) := by
        intro x hx; rw [Finset.mem_inter] at hx
        exact Finset.mem_erase.mpr ⟨fun heq => h1_not_nb (heq ▸ hx.1), hx.2⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem h1_mem, hS1_card] at h1; exact h1
    have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset (f ⟨k - 2, by omega⟩)) S1
    omega
  obtain ⟨xk, hxk⟩ := Finset.card_pos.mp hnb1_pos
  rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hxk
  let g : Fin (k + 1) → Fin n := fun i =>
    if h0 : i.1 = 0 then x0
    else if hk : i.1 = k then xk
    else f ⟨i.1 - 1, by omega⟩
  refine ⟨g, ?_, ?_⟩
  · intro a b hab
    have hk0 : k ≠ 0 := by omega
    by_cases ha0 : a.1 = 0
    · by_cases hb0 : b.1 = 0
      · exact Fin.ext (by omega)
      · by_cases hbk : b.1 = k
        · simp only [g, ha0, hbk, hk0, ↓reduceDIte] at hab
          exfalso; exact hxk.2 (hab.symm ▸ Finset.mem_insert_self x0 S0)
        · simp only [g, ha0, hb0, hbk, ↓reduceDIte] at hab
          exfalso; exact hx0.2 (hab ▸ Finset.mem_image.mpr ⟨⟨b.1 - 1, by omega⟩, Finset.mem_univ _, rfl⟩)
    · by_cases hak : a.1 = k
      · by_cases hb0 : b.1 = 0
        · simp only [g, hak, hk0, hb0, ↓reduceDIte] at hab
          exfalso; exact hxk.2 (hab ▸ Finset.mem_insert_self x0 S0)
        · by_cases hbk : b.1 = k
          · exact Fin.ext (by omega)
          · simp only [g, hak, hk0, hb0, hbk, ↓reduceDIte] at hab
            exfalso; exact hxk.2 (hab ▸ Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨b.1 - 1, by omega⟩, Finset.mem_univ _, rfl⟩))
      · by_cases hb0 : b.1 = 0
        · simp only [g, ha0, hak, hb0, ↓reduceDIte] at hab
          exfalso; exact hx0.2 (hab.symm ▸ Finset.mem_image.mpr ⟨⟨a.1 - 1, by omega⟩, Finset.mem_univ _, rfl⟩)
        · by_cases hbk : b.1 = k
          · simp only [g, ha0, hak, hbk, hk0, ↓reduceDIte] at hab
            exfalso; exact hxk.2 (hab.symm ▸ Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨a.1 - 1, by omega⟩, Finset.mem_univ _, rfl⟩))
          · simp only [g, ha0, hak, hb0, hbk, ↓reduceDIte] at hab
            have := hfinj hab
            exact Fin.ext (by simp only [Fin.mk.injEq] at this; omega)
  · intro i
    have hk0 : k ≠ 0 := by omega
    have hcs : (i.castSucc : Fin (k + 1)).1 = i.1 := Fin.val_castSucc i
    have hsc : (i.succ : Fin (k + 1)).1 = i.1 + 1 := Fin.val_succ i
    by_cases hi0 : i.1 = 0
    · have h0a : (i.castSucc : Fin (k + 1)).1 = 0 := by omega
      have h0b : ¬ (i.succ : Fin (k + 1)).1 = 0 := by omega
      have hkb : ¬ (i.succ : Fin (k + 1)).1 = k := by omega
      simp only [g, h0a, h0b, hkb, ↓reduceDIte]
      have heq : (⟨(i.succ : Fin (k + 1)).1 - 1, by omega⟩ : Fin (k - 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]; exact hx0.1.symm
    · by_cases hik : i.1 + 1 = k
      · have h0a : ¬ (i.castSucc : Fin (k + 1)).1 = 0 := by omega
        have hka : ¬ (i.castSucc : Fin (k + 1)).1 = k := by omega
        have h0b : ¬ (i.succ : Fin (k + 1)).1 = 0 := by omega
        have hkb : (i.succ : Fin (k + 1)).1 = k := by omega
        simp only [g, h0a, hka, hkb, hk0, ↓reduceDIte]
        have heq : (⟨(i.castSucc : Fin (k + 1)).1 - 1, by omega⟩ : Fin (k - 1)) = ⟨k - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact hxk.1
      · have h0a : ¬ (i.castSucc : Fin (k + 1)).1 = 0 := by omega
        have hka : ¬ (i.castSucc : Fin (k + 1)).1 = k := by omega
        have h0b : ¬ (i.succ : Fin (k + 1)).1 = 0 := by omega
        have hkb : ¬ (i.succ : Fin (k + 1)).1 = k := by omega
        simp only [g, h0a, hka, h0b, hkb, ↓reduceDIte]
        have h1 := hfadj ⟨i.1 - 1, by omega⟩
        have heq1 : (⟨(i.castSucc : Fin (k + 1)).1 - 1, by omega⟩ : Fin (k - 1)) = ⟨i.1 - 1, by omega⟩ := Fin.ext (by dsimp)
        have heq2 : (⟨(i.succ : Fin (k + 1)).1 - 1, by omega⟩ : Fin (k - 1)) = ⟨i.1 - 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq1, heq2]; exact h1

/-- **Erdős–Gallai for `P_5` (connected case):** Any connected graph `H` on `m` vertices
    with no path of length `4` satisfies `∑ v, H.degree v ≤ 3 * m`. -/
lemma erdos_gallai_P5_connected {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (hconn : H.Connected) (hno4 : ¬ HasPath H 4) :
    ∑ v : Fin m, H.degree v ≤ 3 * m := by
  by_cases hm : m ≤ 4
  · calc ∑ v : Fin m, H.degree v
        ≤ ∑ _v : Fin m, 3 := Finset.sum_le_sum fun v _ => by
          have := OMA.R_aist_loebl_komlos_sos_conjecture_R1.lks_degree_lt H v
          omega
      _ = 3 * m := by simp [mul_comm]
  · push Not at hm
    -- Case split on whether `H` has a path of length `3`.
    by_cases h3 : HasPath H 3
    · rcases h3 with ⟨p, hpinj, hpadj⟩
      let Pset : Finset (Fin m) := Finset.univ.image p
      have hPset_card : Pset.card = 4 := by
        rw [Finset.card_image_of_injective _ hpinj, Finset.card_univ, Fintype.card_fin]
      -- Helper: build a 4-path from 5 distinct vertices.
      have mkP4 : ∀ a b c d e : Fin m,
          a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
          H.Adj a b → H.Adj b c → H.Adj c d → H.Adj d e → False := by
        intro a b c d e hab hac had hae hbc hbd hbe hcd hce hde e1 e2 e3 e4
        apply hno4
        let g : Fin 5 → Fin m := ![a, b, c, d, e]
        refine ⟨g, fin5_inj hab hac had hae hbc hbd hbe hcd hce hde, ?_⟩
        intro i; fin_cases i <;> simpa [g]
      have hp01 : p 0 ≠ p 1 := fun h => by have := hpinj h; simp at this
      have hp02 : p 0 ≠ p 2 := fun h => by have := hpinj h; simp at this
      have hp03 : p 0 ≠ p 3 := fun h => by have := hpinj h; simp at this
      have hp12 : p 1 ≠ p 2 := fun h => by have := hpinj h; simp at this
      have hp13 : p 1 ≠ p 3 := fun h => by have := hpinj h; simp at this
      have hp23 : p 2 ≠ p 3 := fun h => by have := hpinj h; simp at this
      have he01 : H.Adj (p 0) (p 1) := hpadj 0
      have he12 : H.Adj (p 1) (p 2) := hpadj 1
      have he23 : H.Adj (p 2) (p 3) := hpadj 2
      have hneP : ∀ {w : Fin m}, w ∉ Pset → ∀ i : Fin 4, w ≠ p i := fun hw i heq =>
        hw (heq ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      -- No vertex outside `Pset` is adjacent to `p 0` or `p 3`.
      have hno_w0 : ∀ w ∉ Pset, ¬ H.Adj w (p 0) := fun w hw hadj =>
        mkP4 w (p 0) (p 1) (p 2) (p 3) (hneP hw 0) (hneP hw 1) (hneP hw 2) (hneP hw 3)
          hp01 hp02 hp03 hp12 hp13 hp23 hadj he01 he12 he23
      have hno_w3 : ∀ w ∉ Pset, ¬ H.Adj w (p 3) := fun w hw hadj =>
        mkP4 (p 0) (p 1) (p 2) (p 3) w hp01 hp02 hp03 (hneP hw 0).symm
          hp12 hp13 (hneP hw 1).symm hp23 (hneP hw 2).symm (hneP hw 3).symm
          he01 he12 he23 hadj.symm
      -- No vertex outside `Pset` is adjacent to both `p 1` and `p 2`.
      have hno_w12 : ∀ w ∉ Pset, ¬ (H.Adj w (p 1) ∧ H.Adj w (p 2)) := fun w hw ⟨h1, h2⟩ =>
        mkP4 (p 0) (p 1) w (p 2) (p 3) hp01 (hneP hw 0).symm hp02 hp03
          (hneP hw 1).symm hp12 hp13 (hneP hw 2) (hneP hw 3) hp23
          he01 h1.symm h2 he23
      -- No two vertices outside `Pset` are adjacent!
      have hno_ww : ∀ u ∉ Pset, ∀ v ∉ Pset, ¬ H.Adj u v := by
        intro u hu v hv huv
        -- Since `H` is connected, there is a shortest walk from `u` to `Pset`...
        -- Actually, any walk from `u` to `p 0` has a first vertex in `Pset`!
        obtain ⟨q⟩ := hconn u (p 0)
        -- Find an edge between `Psetᶜ` and `Pset` reachable from `{u, v}`?
        -- Even simpler: if `u` is adjacent to `p 1`, `(v, u, p 1, p 2, p 3)` is a `P_5`!
        -- In general, take a walk from `u` to `Pset` of minimal length!
        have hex_edge : ∃ w1 w2 : Fin m, w1 ∉ Pset ∧ w2 ∉ Pset ∧ H.Adj w1 w2 ∧
            (H.Adj w2 (p 1) ∨ H.Adj w2 (p 2)) := by
          -- Induct on a path from `u` to `p 0` avoiding `v`? No, walk from `u` to `p 0` directly:
          -- If `v` is on the walk, take suffix from `v`; look at first vertex in `Pset`!
          have hstep : ∀ {x y : Fin m} (w : H.Walk x y), x ∉ Pset → y ∈ Pset →
              ∀ z ∉ Pset, H.Adj z x →
              ∃ w1 w2 : Fin m, w1 ∉ Pset ∧ w2 ∉ Pset ∧ H.Adj w1 w2 ∧
                (H.Adj w2 (p 1) ∨ H.Adj w2 (p 2)) := by
            intro x y w
            induction w with
            | nil => intro hx hy; exact absurd hy hx
            | @cons a b c hab q ih =>
              intro ha hc z hz hza
              by_cases hb : b ∈ Pset
              · refine ⟨z, a, hz, ha, hza, ?_⟩
                rw [Finset.mem_image] at hb
                rcases hb with ⟨i, _, rfl⟩
                fin_cases i
                · exact absurd hab (hno_w0 a ha)
                · exact Or.inl hab
                · exact Or.inr hab
                · exact absurd hab (hno_w3 a ha)
              · exact ih hb hc a ha hab
          exact hstep q hu (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩) v hv huv.symm
        rcases hex_edge with ⟨w1, w2, hw1, hw2, h12, h2p | h2p⟩
        · exact mkP4 w1 w2 (p 1) (p 2) (p 3) (H.ne_of_adj h12) (hneP hw1 1) (hneP hw1 2) (hneP hw1 3)
            (hneP hw2 1) (hneP hw2 2) (hneP hw2 3) hp12 hp13 hp23 h12 h2p he12 he23
        · exact mkP4 w1 w2 (p 2) (p 1) (p 0) (H.ne_of_adj h12) (hneP hw1 2) (hneP hw1 1) (hneP hw1 0)
            (hneP hw2 2) (hneP hw2 1) (hneP hw2 0) hp12.symm hp02.symm hp01.symm h12 h2p he12.symm he01.symm
      -- Every `w ∉ Pset` has `H.degree w ≤ 1`!
      have hdeg_out : ∀ w ∉ Pset, H.degree w ≤ 1 := by
        intro w hw
        have hsub : H.neighborFinset w ⊆ {p 1, p 2} := by
          intro x hx
          rw [SimpleGraph.mem_neighborFinset] at hx
          by_cases hxP : x ∈ Pset
          · rw [Finset.mem_image] at hxP
            rcases hxP with ⟨i, _, rfl⟩
            fin_cases i
            · exact absurd hx (hno_w0 w hw)
            · simp
            · simp
            · exact absurd hx (hno_w3 w hw)
          · exact absurd hx (hno_ww w hw x hxP)
        have hle2 := Finset.card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hle2
        by_contra hgt
        have h1 : p 1 ∈ H.neighborFinset w := by
          by_contra hnot
          have hsub' : H.neighborFinset w ⊆ {p 2} := fun x hx => by
            have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            exact this.resolve_left (fun heq => hnot (heq ▸ hx))
          have := Finset.card_le_card hsub'
          rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_singleton] at this; omega
        have h2 : p 2 ∈ H.neighborFinset w := by
          by_contra hnot
          have hsub' : H.neighborFinset w ⊆ {p 1} := fun x hx => by
            have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            exact this.resolve_right (fun heq => hnot (heq ▸ hx))
          have := Finset.card_le_card hsub'
          rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_singleton] at this; omega
        exact hno_w12 w hw ⟨(H.mem_neighborFinset w _).mp h1, (H.mem_neighborFinset w _).mp h2⟩
      -- Also `¬ H.Adj (p 0) (p 3)` (since `m ≥ 5`, there is some `w ∉ Pset` adjacent to `p 1` or `p 2`).
      have hno_03 : ¬ H.Adj (p 0) (p 3) := by
        intro h03
        have hout_ne : (Finset.univ \ Pset).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
            Fintype.card_fin, hPset_card]
          omega
        obtain ⟨w, hw_mem⟩ := hout_ne
        have hw : w ∉ Pset := (Finset.mem_sdiff.mp hw_mem).2
        obtain ⟨q⟩ := hconn w (p 0)
        have hnil : ¬ q.Nil := Walk.not_nil_of_ne (hneP hw 0)
        have hadj_w : H.Adj w q.snd := q.adj_snd hnil
        have hqP : q.snd ∈ Pset := by
          by_contra hnot; exact hno_ww w hw q.snd hnot hadj_w
        rw [Finset.mem_image] at hqP
        rcases hqP with ⟨i, _, hi⟩
        rw [← hi] at hadj_w
        fin_cases i
        · exact hno_w0 w hw hadj_w
        · exact mkP4 w (p 1) (p 2) (p 3) (p 0) (hneP hw 1) (hneP hw 2) (hneP hw 3) (hneP hw 0)
            hp12 hp13 hp01.symm hp23 hp02.symm hp03.symm hadj_w he12 he23 h03.symm
        · exact mkP4 w (p 2) (p 1) (p 0) (p 3) (hneP hw 2) (hneP hw 1) (hneP hw 0) (hneP hw 3)
            hp12.symm hp02.symm hp23 hp01.symm hp13 hp03 hadj_w he12.symm he01.symm h03
        · exact hno_w3 w hw hadj_w
      -- Now count `∑ v, H.degree v = ∑_{v ∈ Pset} deg_P(v) + 2 * ∑_{w ∉ Pset} deg(w)`!
      have hsplit : ∑ v : Fin m, H.degree v =
          (∑ v ∈ Pset, (H.neighborFinset v ∩ Pset).card) +
          (∑ v ∈ Pset, (H.neighborFinset v \ Pset).card) +
          (∑ w ∈ Finset.univ \ Pset, H.degree w) := by
        have h1 : ∑ v : Fin m, H.degree v =
            (∑ v ∈ Pset, H.degree v) + (∑ w ∈ Finset.univ \ Pset, H.degree w) := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff)]
          congr 1; ext x; simp [or_comm]
        rw [h1, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          add_comm, Finset.card_sdiff_add_card_inter]
      -- `∑_{v ∈ Pset} (N(v) \ Pset).card = ∑_{w ∉ Pset} H.degree w` (since no edges outside `Pset`)!
      have hcross : ∑ v ∈ Pset, (H.neighborFinset v \ Pset).card =
          ∑ w ∈ Finset.univ \ Pset, H.degree w := by
        have hL : ∑ v ∈ Pset, (H.neighborFinset v \ Pset).card =
            ∑ v ∈ Pset, ∑ w ∈ Finset.univ \ Pset, if H.Adj v w then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1; ext w
          simp [SimpleGraph.mem_neighborFinset, and_comm]
        have hR : ∑ w ∈ Finset.univ \ Pset, H.degree w =
            ∑ w ∈ Finset.univ \ Pset, ∑ v ∈ Pset, if H.Adj v w then 1 else 0 := by
          refine Finset.sum_congr rfl fun w hw => ?_
          have hw' : w ∉ Pset := (Finset.mem_sdiff.mp hw).2
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
          congr 1; ext v
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
          constructor
          · intro hadj
            have hvP : v ∈ Pset := by by_contra hnot; exact hno_ww w hw' v hnot hadj
            exact ⟨hvP, hadj.symm⟩
          · rintro ⟨_, hadj⟩; exact hadj.symm
        rw [hL, hR, Finset.sum_comm]
      -- `∑_{v ∈ Pset} (N(v) ∩ Pset).card ≤ 10` (since `p 0` and `p 3` are not adjacent).
      have hinner : ∑ v ∈ Pset, (H.neighborFinset v ∩ Pset).card ≤ 10 := by
        rw [Finset.sum_image (fun a _ b _ h => hpinj h), Fin.sum_univ_four]
        have hle2_0 : (H.neighborFinset (p 0) ∩ Pset).card ≤ 2 := by
          have hsub : H.neighborFinset (p 0) ∩ Pset ⊆ {p 1, p 2} := by
            intro x hx
            rcases Finset.mem_inter.mp hx with ⟨hnb, hxP⟩
            rw [SimpleGraph.mem_neighborFinset] at hnb
            rw [Finset.mem_image] at hxP; rcases hxP with ⟨i, _, rfl⟩
            fin_cases i
            · exact absurd hnb (H.loopless.irrefl _)
            · simp
            · simp
            · exact absurd hnb hno_03
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
        have hle2_3 : (H.neighborFinset (p 3) ∩ Pset).card ≤ 2 := by
          have hsub : H.neighborFinset (p 3) ∩ Pset ⊆ {p 1, p 2} := by
            intro x hx
            rcases Finset.mem_inter.mp hx with ⟨hnb, hxP⟩
            rw [SimpleGraph.mem_neighborFinset] at hnb
            rw [Finset.mem_image] at hxP; rcases hxP with ⟨i, _, rfl⟩
            fin_cases i
            · exact absurd hnb.symm hno_03
            · simp
            · simp
            · exact absurd hnb (H.loopless.irrefl _)
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
        have hle3 : ∀ i : Fin 4, (H.neighborFinset (p i) ∩ Pset).card ≤ 3 := fun i => by
          have hsub : H.neighborFinset (p i) ∩ Pset ⊆ Pset.erase (p i) := by
            intro x hx
            rcases Finset.mem_inter.mp hx with ⟨hnb, hxP⟩
            exact Finset.mem_erase.mpr ⟨(H.ne_of_adj ((H.mem_neighborFinset _ _).mp hnb)).symm, hxP⟩
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩), hPset_card] at h1
          exact h1
        have := hle3 1; have := hle3 2; omega
      have hout_sum : ∑ w ∈ Finset.univ \ Pset, H.degree w ≤ m - 4 := by
        calc ∑ w ∈ Finset.univ \ Pset, H.degree w
            ≤ ∑ _w ∈ Finset.univ \ Pset, 1 := Finset.sum_le_sum fun w hw => hdeg_out w (Finset.mem_sdiff.mp hw).2
          _ = (Finset.univ \ Pset).card := by simp
          _ = m - 4 := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hPset_card]
      omega
    · -- No path of length `3` in connected `H` on `m ≥ 5` vertices: `H` must be a star (or `≤ 2(m-1)`)!
      -- Even simpler: every vertex `v` either has `deg v ≤ 1` or is the UNIQUE vertex of `deg ≥ 2`!
      have huniq : ∀ u v : Fin m, 2 ≤ H.degree u → 2 ≤ H.degree v → u = v := by
        intro u v hu hv
        by_contra hne
        -- Take a shortest path `q` from `u` to `v`. Its length is `1` or `2` (if `≥ 3`, we get `HasPath H 3`!).
        obtain ⟨q0⟩ := hconn u v
        let q := q0.bypass
        have hqp : q.IsPath := q0.bypass_isPath
        have hqlen_pos : 1 ≤ q.length := by
          cases q with
          | nil => exact absurd rfl hne
          | cons _ _ => simp
        have hqlen_le : q.length ≤ 2 := by
          by_contra hge
          apply h3
          let g : Fin 4 → Fin m := fun i => q.getVert i.1
          refine ⟨g, ?_, ?_⟩
          · intro a b hab
            have h1 : q.support[a.1]'(by rw [Walk.length_support]; omega) =
                q.support[b.1]'(by rw [Walk.length_support]; omega) := by
              rw [← Walk.getVert_eq_support_getElem q (by omega),
                ← Walk.getVert_eq_support_getElem q (by omega)]
              exact hab
            exact Fin.ext ((List.Nodup.getElem_inj_iff hqp.support_nodup).mp h1)
          · intro i
            change H.Adj (q.getVert i.1) (q.getVert (i.1 + 1))
            exact Walk.adj_getVert_succ q (by omega)
        -- If `q.length = 2`, `q = (u, w, v)` and `u` has a neighbor `x ≠ w`!
        -- If `x ≠ v`, `(x, u, w, v)` is a 3-path! If `x = v`, then `u - v` is an edge and `m ≥ 5` gives a 3-path!
        -- So we can handle both `q.length = 1` and `q.length = 2` cleanly!
        have hex3 : ∀ a b c : Fin m, a ≠ b → a ≠ c → b ≠ c → H.Adj a b → H.Adj b c →
            ∀ x : Fin m, x ≠ a → x ≠ b → x ≠ c → H.Adj x a → False := by
          intro a b c hab hac hbc e1 e2 x hxa hxb hxc exa
          apply h3
          let g : Fin 4 → Fin m := ![x, a, b, c]
          refine ⟨g, fin4_inj hxa hxb hxc hab hac hbc, ?_⟩
          intro i; fin_cases i <;> simpa [g]
        by_cases h1 : q.length = 1
        · have huv : H.Adj u v := by
            have := Walk.adj_getVert_succ q (show 0 < q.length by omega)
            simpa [Walk.getVert_zero, show q.getVert 1 = v by rw [← h1, Walk.getVert_length]] using this
          -- `u` has a neighbor `x ≠ v`, and `v` has a neighbor `y ≠ u`.
          have hu_nb : 0 < ((H.neighborFinset u).erase v).card := by
            have h2 := Finset.card_erase_of_mem ((H.mem_neighborFinset u v).mpr huv)
            rw [SimpleGraph.card_neighborFinset_eq_degree] at h2; omega
          obtain ⟨x, hx⟩ := Finset.card_pos.mp hu_nb
          rcases Finset.mem_erase.mp hx with ⟨hxv, hxu⟩
          have hx_adj : H.Adj u x := (H.mem_neighborFinset u x).mp hxu
          have hxu_ne : x ≠ u := (H.ne_of_adj hx_adj).symm
          have hv_nb : 0 < ((H.neighborFinset v).erase u).card := by
            have h2 := Finset.card_erase_of_mem ((H.mem_neighborFinset v u).mpr huv.symm)
            rw [SimpleGraph.card_neighborFinset_eq_degree] at h2; omega
          obtain ⟨y, hy⟩ := Finset.card_pos.mp hv_nb
          rcases Finset.mem_erase.mp hy with ⟨hyu, hyv⟩
          have hy_adj : H.Adj v y := (H.mem_neighborFinset v y).mp hyv
          have hyv_ne : y ≠ v := (H.ne_of_adj hy_adj).symm
          by_cases hxy : x = y
          · -- `{u, v, x}` is a triangle; since `m ≥ 5`, there is `z ∉ {u, v, x}` adjacent to `{u, v, x}`!
            subst hxy
            have htri : ({u, v, x} : Finset (Fin m)).card ≤ 3 :=
              (Finset.card_insert_le _ _).trans (by exact Nat.succ_le_succ Finset.card_le_two)
            have hex_out : ∃ z : Fin m, z ∉ ({u, v, x} : Finset (Fin m)) := by
              have : 0 < (Finset.univ \ ({u, v, x} : Finset (Fin m))).card := by
                rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
              obtain ⟨z, hz⟩ := Finset.card_pos.mp this
              exact ⟨z, (Finset.mem_sdiff.mp hz).2⟩
            obtain ⟨z0, hz0⟩ := hex_out
            obtain ⟨r⟩ := hconn z0 u
            have hfirst : ∀ {a b : Fin m} (w : H.Walk a b), a ∉ ({u, v, x} : Finset (Fin m)) →
                b ∈ ({u, v, x} : Finset (Fin m)) →
                ∃ z t : Fin m, z ∉ ({u, v, x} : Finset (Fin m)) ∧ t ∈ ({u, v, x} : Finset (Fin m)) ∧ H.Adj z t := by
              intro a b w
              induction w with
              | nil => intro ha hb; exact absurd hb ha
              | @cons c d e hcd r' ih =>
                intro hc he
                by_cases hd : d ∈ ({u, v, x} : Finset (Fin m))
                · exact ⟨c, d, hc, hd, hcd⟩
                · exact ih hd he
            rcases hfirst r hz0 (by simp) with ⟨z, t, hz, ht, hzt⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz ht
            push Not at hz
            rcases ht with htu | htv | htx
            · rw [htu] at hzt; exact hex3 u v x hne hxu_ne.symm hxv.symm huv hy_adj z hz.1 hz.2.1 hz.2.2 hzt
            · rw [htv] at hzt; exact hex3 v u x (Ne.symm hne) hxv.symm hxu_ne.symm huv.symm hx_adj z hz.2.1 hz.1 hz.2.2 hzt
            · rw [htx] at hzt; exact hex3 x u v hxu_ne hxv hne hx_adj.symm huv z hz.2.2 hz.1 hz.2.1 hzt
          · exact hex3 u v y hne hyu.symm hyv_ne.symm huv hy_adj x hxu_ne hxv hxy hx_adj.symm
        · -- `q.length = 2`: `q = (u, w, v)`!
          have h2 : q.length = 2 := by omega
          let w := q.getVert 1
          have huw : H.Adj u w := by
            have := Walk.adj_getVert_succ q (show 0 < q.length by omega)
            simpa [Walk.getVert_zero, w] using this
          have hwv : H.Adj w v := by
            have := Walk.adj_getVert_succ q (show 1 < q.length by omega)
            simpa [w, show q.getVert 2 = v by rw [← h2, Walk.getVert_length]] using this
          have huw_ne : u ≠ w := H.ne_of_adj huw
          have hwv_ne : w ≠ v := H.ne_of_adj hwv
          have hu_nb : 0 < ((H.neighborFinset u).erase w).card := by
            have he := Finset.card_erase_of_mem ((H.mem_neighborFinset u w).mpr huw)
            rw [SimpleGraph.card_neighborFinset_eq_degree] at he; omega
          obtain ⟨x, hx⟩ := Finset.card_pos.mp hu_nb
          rcases Finset.mem_erase.mp hx with ⟨hxw, hxu⟩
          have hx_adj : H.Adj u x := (H.mem_neighborFinset u x).mp hxu
          have hxu_ne : x ≠ u := (H.ne_of_adj hx_adj).symm
          by_cases hxv : x = v
          · -- `{u, w, v}` is a triangle; same `m ≥ 5` outside-vertex argument!
            subst hxv
            have htri : ({u, w, x} : Finset (Fin m)).card ≤ 3 :=
              (Finset.card_insert_le _ _).trans (by exact Nat.succ_le_succ Finset.card_le_two)
            have hex_out : ∃ z : Fin m, z ∉ ({u, w, x} : Finset (Fin m)) := by
              have : 0 < (Finset.univ \ ({u, w, x} : Finset (Fin m))).card := by
                rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
              obtain ⟨z, hz⟩ := Finset.card_pos.mp this
              exact ⟨z, (Finset.mem_sdiff.mp hz).2⟩
            obtain ⟨z0, hz0⟩ := hex_out
            obtain ⟨r⟩ := hconn z0 u
            have hfirst : ∀ {a b : Fin m} (w' : H.Walk a b), a ∉ ({u, w, x} : Finset (Fin m)) →
                b ∈ ({u, w, x} : Finset (Fin m)) →
                ∃ z t : Fin m, z ∉ ({u, w, x} : Finset (Fin m)) ∧ t ∈ ({u, w, x} : Finset (Fin m)) ∧ H.Adj z t := by
              intro a b w'
              induction w' with
              | nil => intro ha hb; exact absurd hb ha
              | @cons c d e hcd r' ih =>
                intro hc he
                by_cases hd : d ∈ ({u, w, x} : Finset (Fin m))
                · exact ⟨c, d, hc, hd, hcd⟩
                · exact ih hd he
            rcases hfirst r hz0 (by simp) with ⟨z, t, hz, ht, hzt⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz ht
            push Not at hz
            rcases ht with htu | htw | htx
            · rw [htu] at hzt; exact hex3 u w x huw_ne hxu_ne.symm hwv_ne huw hwv z hz.1 hz.2.1 hz.2.2 hzt
            · rw [htw] at hzt; exact hex3 w u x huw_ne.symm hwv_ne hxu_ne.symm huw.symm hx_adj z hz.2.1 hz.1 hz.2.2 hzt
            · rw [htx] at hzt; exact hex3 x u w hxu_ne hxw huw_ne hx_adj.symm huw z hz.2.2 hz.1 hz.2.1 hzt
          · exact hex3 u w v huw_ne hne hwv_ne huw hwv x hxu_ne hxw hxv hx_adj.symm
      -- Now at most 1 vertex has degree `≥ 2`, so `∑ v, H.degree v ≤ (m - 1) + (m - 1) ≤ 3 * m`!
      by_cases hex2 : ∃ u : Fin m, 2 ≤ H.degree u
      · rcases hex2 with ⟨u, _⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        have hu_lt := OMA.R_aist_loebl_komlos_sos_conjecture_R1.lks_degree_lt H u
        have hrest : ∑ v ∈ Finset.univ.erase u, H.degree v ≤ m - 1 := by
          calc ∑ v ∈ Finset.univ.erase u, H.degree v
              ≤ ∑ _v ∈ Finset.univ.erase u, 1 := Finset.sum_le_sum fun v hv => by
                have hne : v ≠ u := (Finset.mem_erase.mp hv).1
                by_contra hgt; exact hne (huniq v u (by omega) ‹2 ≤ H.degree u›)
            _ = (Finset.univ.erase u).card := by simp
            _ = m - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
        omega
      · push Not at hex2
        calc ∑ v : Fin m, H.degree v
            ≤ ∑ _v : Fin m, 1 := Finset.sum_le_sum fun v _ => by have := hex2 v; omega
          _ = m := by simp
          _ ≤ 3 * m := by omega

/-- **Erdős–Gallai for `P_5` (general graph):** Any graph `H` on `m` vertices with no path
    of length `4` satisfies `∑ v, H.degree v ≤ 3 * m`. -/
lemma erdos_gallai_P5 {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (hno4 : ¬ HasPath H 4) :
    ∑ v : Fin m, H.degree v ≤ 3 * m := by
  classical
  -- Sum over connected components of `H`!
  have hpart : ∑ v : Fin m, H.degree v =
      ∑ c : H.ConnectedComponent, ∑ v ∈ Finset.univ.filter (fun x : Fin m => H.connectedComponentMk x = c), H.degree v := by
    rw [Finset.sum_fiberwise_of_maps_to (g := H.connectedComponentMk) (fun _ _ => Finset.mem_univ _)]
  have hcard : ∑ c : H.ConnectedComponent,
      (Finset.univ.filter (fun x : Fin m => H.connectedComponentMk x = c)).card = m := by
    have := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin m)) Finset.univ H.connectedComponentMk
    simpa [Finset.card_univ, Fintype.card_fin] using this
  rw [hpart]
  conv_rhs => rw [← hcard, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  let mc : ℕ := Fintype.card c.supp
  let ec : c.supp ≃ Fin mc := Fintype.equivFin c.supp
  let Hc : SimpleGraph (Fin mc) := c.toSimpleGraph.comap ec.symm
  have hconn_c : Hc.Connected := by
    obtain ⟨v0, hv0⟩ := c.nonempty_supp
    have : Nonempty (Fin mc) := ⟨ec ⟨v0, hv0⟩⟩
    refine Connected.mk fun x y => ?_
    have hreach := c.connected_toSimpleGraph (ec.symm x) (ec.symm y)
    let hhom : c.toSimpleGraph →g Hc := ⟨ec, fun {a b} h => by simpa [Hc, Equiv.symm_apply_apply] using h⟩
    have hm := hreach.map hhom
    change Hc.Reachable (ec (ec.symm x)) (ec (ec.symm y)) at hm
    rwa [ec.apply_symm_apply, ec.apply_symm_apply] at hm
  have hno4_c : ¬ HasPath Hc 4 := by
    rintro ⟨f, hfinj, hfadj⟩
    apply hno4
    refine ⟨fun i => (ec.symm (f i)).1, ?_, ?_⟩
    · intro a b hab; exact hfinj (ec.symm.injective (Subtype.ext hab))
    · intro i; exact hfadj i
  have hdeg_c : ∀ u : Fin mc, Hc.degree u = H.degree (ec.symm u).1 := by
    intro u
    refine Finset.card_bij (fun w _ => (ec.symm w).1) ?_ ?_ ?_
    · intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw
    · intro a _ b _ hab; exact ec.symm.injective (Subtype.ext hab)
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      have hwc : w ∈ c.supp := by
        rw [ConnectedComponent.mem_supp_iff]
        have huc : H.connectedComponentMk (ec.symm u).1 = c := (ConnectedComponent.mem_supp_iff _ _).mp (ec.symm u).2
        rw [← huc]; exact (ConnectedComponent.sound hw.reachable).symm
      refine ⟨ec ⟨w, hwc⟩, ?_, by simp⟩
      rw [SimpleGraph.mem_neighborFinset]
      change c.toSimpleGraph.Adj (ec.symm u) (ec.symm (ec ⟨w, hwc⟩))
      rw [ec.symm_apply_apply]; exact hw
  have hsum_eq : ∑ v ∈ Finset.univ.filter (fun x : Fin m => H.connectedComponentMk x = c), H.degree v =
      ∑ u : Fin mc, Hc.degree u := by
    refine (Finset.sum_bij (fun u _ => (ec.symm u).1) ?_ ?_ ?_ ?_).symm
    · intro u _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ConnectedComponent.mem_supp_iff _ _).mp (ec.symm u).2⟩
    · intro a _ b _ hab; exact ec.symm.injective (Subtype.ext hab)
    · intro v hv
      have hvc : v ∈ c.supp := (ConnectedComponent.mem_supp_iff _ _).mpr (Finset.mem_filter.mp hv).2
      exact ⟨ec ⟨v, hvc⟩, Finset.mem_univ _, by simp⟩
    · intro u _; exact hdeg_c u
  have hcard_eq : (Finset.univ.filter (fun x : Fin m => H.connectedComponentMk x = c)).card = mc := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr ⟨fun v => ⟨v.1, (ConnectedComponent.mem_supp_iff _ _).mpr v.2⟩,
      fun v => ⟨v.1, (ConnectedComponent.mem_supp_iff _ _).mp v.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [hsum_eq, hcard_eq]
  exact erdos_gallai_P5_connected Hc hconn_c hno4_c

/-- **Bazgan–Li–Woźniak Path Theorem for `k = 6` (`P_7`):** Every nonempty graph on `n` vertices
    with at least `n / 2` vertices of degree `≥ 6` contains a path of length `6` (`7` vertices). -/
theorem lks_path_6 {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => 6 ≤ G.degree v).card) :
    HasPath G 6 := by
  classical
  -- Pass to `G' := trimSS 6 G` so `S` is independent!
  suffices h' : HasPath (trimSS 6 G) 6 by
    rcases h' with ⟨f, hfinj, hfadj⟩
    exact ⟨f, hfinj, fun i => trimSS_le 6 G (hfadj i)⟩
  let G' := trimSS 6 G
  let L : Finset (Fin n) := Finset.univ.filter fun v : Fin n => 6 ≤ G'.degree v
  let S : Finset (Fin n) := Finset.univ \ L
  have hS' : n ≤ 2 * L.card := trimSS_half_high 6 G hS
  have hInd : ∀ u v, G'.degree u < 6 → G'.degree v < 6 → ¬ G'.Adj u v := fun _ _ => trimSS_S_indep 6 G
  by_contra hno6
  have hL_pos : 1 ≤ L.card := by omega
  have hSL : S.card ≤ L.card := by
    have hcard : S.card + L.card = n := by
      have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) L
      rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at this
      exact this
    omega
  -- By `hasPath_of_two_end_ext`, `G'` has NO path of length `4` whose endpoints are both in `L`!
  have hno4_L : ∀ f : Fin 5 → Fin n, Function.Injective f →
      (∀ i : Fin 4, G'.Adj (f ⟨i.1, by omega⟩) (f ⟨i.1 + 1, by omega⟩)) →
      f 0 ∈ L → f 4 ∈ L → False := fun f hfinj hfadj hf0 hf4 =>
    hno6 (hasPath_of_two_end_ext (k := 6) (by decide) G' f hfinj hfadj
      (Finset.mem_filter.mp hf0).2 (Finset.mem_filter.mp hf4).2)
  -- Step 1: `G'[L]` has no `P_5`, so `∑_{v ∈ L} deg_L(v) ≤ 3 * |L|`!
  let mL := L.card
  let eL : Fin mL ≃ L := (Fintype.equivFinOfCardEq (Fintype.card_coe L)).symm
  let G_L : SimpleGraph (Fin mL) := G'.comap (fun i => (eL i).1)
  have hno4_GL : ¬ HasPath G_L 4 := by
    rintro ⟨f, hfinj, hfadj⟩
    refine hno4_L (fun i => (eL (f i)).1) ?_ ?_ (eL (f 0)).2 (eL (f 4)).2
    · intro a b hab; exact hfinj (eL.injective (Subtype.ext hab))
    · intro i; exact hfadj i
  have hLL_le : ∑ v ∈ L, (G'.neighborFinset v ∩ L).card ≤ 3 * L.card := by
    have hsum_eq : ∑ v ∈ L, (G'.neighborFinset v ∩ L).card = ∑ i : Fin mL, G_L.degree i := by
      refine (Finset.sum_bij (fun i _ => (eL i).1) (fun i _ => (eL i).2)
        (fun a _ b _ h => eL.injective (Subtype.ext h))
        (fun v hv => ⟨eL.symm ⟨v, hv⟩, Finset.mem_univ _, by simp⟩)
        (fun i _ => ?_)).symm
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun j _ => (eL j).1) ?_ ?_ ?_
      · intro j hj
        rw [SimpleGraph.mem_neighborFinset] at hj
        exact Finset.mem_inter.mpr ⟨(G'.mem_neighborFinset _ _).mpr hj, (eL j).2⟩
      · intro a _ b _ h; exact eL.injective (Subtype.ext h)
      · intro w hw
        rcases Finset.mem_inter.mp hw with ⟨hnb, hwL⟩
        refine ⟨eL.symm ⟨w, hwL⟩, ?_, by simp⟩
        rw [SimpleGraph.mem_neighborFinset]
        simpa [G_L] using (G'.mem_neighborFinset _ _).mp hnb
    rw [hsum_eq]
    exact erdos_gallai_P5 G_L hno4_GL
  -- Step 2: Therefore `e(L, S) ≥ 3 * |L|`!
  have hLS_ge : 3 * L.card ≤ ∑ v ∈ L, (G'.neighborFinset v ∩ S).card := by
    have htot : 6 * L.card ≤ ∑ v ∈ L, G'.degree v := by
      calc 6 * L.card = ∑ _v ∈ L, 6 := by simp [mul_comm]
        _ ≤ ∑ v ∈ L, G'.degree v := Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
    have hsplit : ∑ v ∈ L, G'.degree v =
        (∑ v ∈ L, (G'.neighborFinset v ∩ L).card) + (∑ v ∈ L, (G'.neighborFinset v ∩ S).card) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree, add_comm]
      have h1 : G'.neighborFinset v ∩ S = G'.neighborFinset v \ L := by
        ext x; simp [S]
      rw [h1, Finset.card_sdiff_add_card_inter]
    omega
  -- Step 3: Upper bound `e(L, S) < 3 * |L|` using `S₁, S₂*, S₂'`!
  have hLS_eq_S : ∑ v ∈ L, (G'.neighborFinset v ∩ S).card = ∑ u ∈ S, (G'.neighborFinset u ∩ L).card := by
    have hL : ∑ v ∈ L, (G'.neighborFinset v ∩ S).card =
        ∑ v ∈ L, ∑ u ∈ S, if G'.Adj v u then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext u
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    have hR : ∑ u ∈ S, (G'.neighborFinset u ∩ L).card =
        ∑ u ∈ S, ∑ v ∈ L, if G'.Adj v u then 1 else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext v
      simp [SimpleGraph.mem_neighborFinset, and_comm, adj_comm]
    rw [hL, hR, Finset.sum_comm]
  let S2 : Finset (Fin n) := S.filter fun u => 2 ≤ (G'.neighborFinset u ∩ L).card
  let S1 : Finset (Fin n) := S \ S2
  by_cases hS2_empty : S2 = ∅
  · have hle : ∑ u ∈ S, (G'.neighborFinset u ∩ L).card ≤ S.card := by
      calc ∑ u ∈ S, (G'.neighborFinset u ∩ L).card
          ≤ ∑ _u ∈ S, 1 := Finset.sum_le_sum fun u hu => by
            by_contra hgt
            have : u ∈ S2 := Finset.mem_filter.mpr ⟨hu, by omega⟩
            rw [hS2_empty] at this; exact Finset.notMem_empty u this
        _ = S.card := by simp
    omega
  · -- `S2` is nonempty! Split `L` into `Lmulti` (`deg_{S2} ≥ 2`) and `Lone` (`deg_{S2} ≤ 1`).
    let Lmulti : Finset (Fin n) := L.filter fun v => 2 ≤ (G'.neighborFinset v ∩ S2).card
    let Lone : Finset (Fin n) := L \ Lmulti
    let S2star : Finset (Fin n) := S2.filter fun u => (G'.neighborFinset u ∩ Lmulti).Nonempty
    let S2prime : Finset (Fin n) := S2 \ S2star
    -- Key: every `u ∈ S2star` has `(N(u) ∩ L).card = 2`!
    have hstar_deg2 : ∀ u ∈ S2star, (G'.neighborFinset u ∩ L).card = 2 := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huS2, v, hv_inter⟩
      rcases Finset.mem_inter.mp hv_inter with ⟨huv_nb, hvM⟩
      rcases Finset.mem_filter.mp hvM with ⟨hvL, hv_deg⟩
      have huv : G'.Adj u v := (G'.mem_neighborFinset u v).mp huv_nb
      have huS : u ∈ S := (Finset.mem_filter.mp huS2).1
      have hu_deg2 : 2 ≤ (G'.neighborFinset u ∩ L).card := (Finset.mem_filter.mp huS2).2
      -- `v` has another neighbor `u' ∈ S2` (`u' ≠ u`).
      have hex_u' : ∃ u' ∈ G'.neighborFinset v ∩ S2, u' ≠ u := by
        have hpos : 0 < ((G'.neighborFinset v ∩ S2).erase u).card := by
          have he := Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(G'.mem_neighborFinset v u).mpr huv.symm, huS2⟩)
          omega
        obtain ⟨u', hu'⟩ := Finset.card_pos.mp hpos
        exact ⟨u', (Finset.mem_erase.mp hu').2, (Finset.mem_erase.mp hu').1⟩
      rcases hex_u' with ⟨u', hu'_inter, hu'_ne⟩
      rcases Finset.mem_inter.mp hu'_inter with ⟨hvu'_nb, hu'S2⟩
      have hvu' : G'.Adj v u' := (G'.mem_neighborFinset v u').mp hvu'_nb
      have hu'S : u' ∈ S := (Finset.mem_filter.mp hu'S2).1
      have hu'_deg2 : 2 ≤ (G'.neighborFinset u' ∩ L).card := (Finset.mem_filter.mp hu'S2).2
      -- `u'` has a neighbor `w ∈ L` with `w ≠ v`.
      have hex_w : ∃ w ∈ G'.neighborFinset u' ∩ L, w ≠ v := by
        have hpos : 0 < ((G'.neighborFinset u' ∩ L).erase v).card := by
          have he := Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(G'.mem_neighborFinset u' v).mpr hvu'.symm, hvL⟩)
          omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        exact ⟨w, (Finset.mem_erase.mp hw).2, (Finset.mem_erase.mp hw).1⟩
      rcases hex_w with ⟨w, hw_inter, hw_ne⟩
      rcases Finset.mem_inter.mp hw_inter with ⟨hu'w_nb, hwL⟩
      have hu'w : G'.Adj u' w := (G'.mem_neighborFinset u' w).mp hu'w_nb
      -- Every `x ∈ (N(u) ∩ L).erase v` must equal `w`, else `(x, u, v, u', w)` is an `L-S-L-S-L` 4-path!
      have hsub : G'.neighborFinset u ∩ L ⊆ {v, w} := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hux_nb, hxL⟩
        have hux : G'.Adj u x := (G'.mem_neighborFinset u x).mp hux_nb
        by_cases hxv : x = v
        · simp [hxv]
        · by_cases hxw : x = w
          · simp [hxw]
          · exfalso
            have hdisj : ∀ a ∈ L, ∀ b ∈ S, a ≠ b := fun a ha b hb heq =>
              (Finset.mem_sdiff.mp hb).2 (heq ▸ ha)
            let g : Fin 5 → Fin n := ![x, u, v, u', w]
            refine hno4_L g (fin5_inj (hdisj x hxL u huS) hxv (hdisj x hxL u' hu'S) hxw
              (hdisj v hvL u huS).symm hu'_ne.symm (hdisj w hwL u huS).symm
              (hdisj v hvL u' hu'S) hw_ne.symm (hdisj w hwL u' hu'S).symm)
              ?_ (by simpa [g] using hxL) (by simpa [g] using hwL)
            intro i; fin_cases i
            · exact hux.symm
            · exact huv
            · exact hvu'
            · exact hu'w
      have hle2 := (Finset.card_le_card hsub).trans Finset.card_le_two
      omega
    -- Also if `S2star.Nonempty`, then `2 ≤ Lmulti.card`!
    have hLmulti_ge2 : S2star.Nonempty → 2 ≤ Lmulti.card := by
      rintro ⟨u, hu⟩
      rcases Finset.mem_filter.mp hu with ⟨huS2, v, hv_inter⟩
      rcases Finset.mem_inter.mp hv_inter with ⟨huv_nb, hvM⟩
      rcases Finset.mem_filter.mp hvM with ⟨hvL, hv_deg⟩
      have huv : G'.Adj u v := (G'.mem_neighborFinset u v).mp huv_nb
      have huS : u ∈ S := (Finset.mem_filter.mp huS2).1
      -- `v` has another neighbor `u' ∈ S2` (`u' ≠ u`), and `u'` has a neighbor `w ∈ L` (`w ≠ v`).
      have hpos_u' : 0 < ((G'.neighborFinset v ∩ S2).erase u).card := by
        have he := Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(G'.mem_neighborFinset v u).mpr huv.symm, huS2⟩)
        omega
      obtain ⟨u', hu'⟩ := Finset.card_pos.mp hpos_u'
      rcases Finset.mem_erase.mp hu' with ⟨hu'_ne, hu'_inter⟩
      rcases Finset.mem_inter.mp hu'_inter with ⟨hvu'_nb, hu'S2⟩
      have hvu' : G'.Adj v u' := (G'.mem_neighborFinset v u').mp hvu'_nb
      have hu'S : u' ∈ S := (Finset.mem_filter.mp hu'S2).1
      have hu'_deg2 : 2 ≤ (G'.neighborFinset u' ∩ L).card := (Finset.mem_filter.mp hu'S2).2
      have hpos_w : 0 < ((G'.neighborFinset u' ∩ L).erase v).card := by
        have he := Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(G'.mem_neighborFinset u' v).mpr hvu'.symm, hvL⟩)
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos_w
      rcases Finset.mem_erase.mp hw with ⟨hw_ne, hw_inter⟩
      rcases Finset.mem_inter.mp hw_inter with ⟨hu'w_nb, hwL⟩
      have hu'w : G'.Adj u' w := (G'.mem_neighborFinset u' w).mp hu'w_nb
      -- `u` must also be adjacent to `w` (since `u` has a neighbor `x ∈ L \ {v}`, which must equal `w`!).
      have hu_deg2 : 2 ≤ (G'.neighborFinset u ∩ L).card := (Finset.mem_filter.mp huS2).2
      have hpos_x : 0 < ((G'.neighborFinset u ∩ L).erase v).card := by
        have he := Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(G'.mem_neighborFinset u v).mpr huv, hvL⟩)
        omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos_x
      rcases Finset.mem_erase.mp hx with ⟨hxv, hx_inter⟩
      rcases Finset.mem_inter.mp hx_inter with ⟨hux_nb, hxL⟩
      have hux : G'.Adj u x := (G'.mem_neighborFinset u x).mp hux_nb
      have hxw : x = w := by
        by_contra hne
        have hdisj : ∀ a ∈ L, ∀ b ∈ S, a ≠ b := fun a ha b hb heq =>
          (Finset.mem_sdiff.mp hb).2 (heq ▸ ha)
        let g : Fin 5 → Fin n := ![x, u, v, u', w]
        refine hno4_L g (fin5_inj (hdisj x hxL u huS) hxv (hdisj x hxL u' hu'S) hne
          (hdisj v hvL u huS).symm hu'_ne.symm (hdisj w hwL u huS).symm
          (hdisj v hvL u' hu'S) hw_ne.symm (hdisj w hwL u' hu'S).symm)
          ?_ (by simpa [g] using hxL) (by simpa [g] using hwL)
        intro i; fin_cases i
        · exact hux.symm
        · exact huv
        · exact hvu'
        · exact hu'w
      rw [hxw] at hux
      -- So `w ∈ Lmulti` (`u, u' ∈ N(w) ∩ S2`), and `w ≠ v`, giving `{v, w} ⊆ Lmulti`!
      have hwM : w ∈ Lmulti := by
        refine Finset.mem_filter.mpr ⟨hwL, ?_⟩
        have hsub : ({u, u'} : Finset (Fin n)) ⊆ G'.neighborFinset w ∩ S2 := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with ht1 | ht2
          · rw [ht1]; exact Finset.mem_inter.mpr ⟨(G'.mem_neighborFinset w u).mpr hux.symm, huS2⟩
          · rw [ht2]; exact Finset.mem_inter.mpr ⟨(G'.mem_neighborFinset w u').mpr hu'w.symm, hu'S2⟩
        have h1 := Finset.card_le_card hsub
        rwa [Finset.card_pair hu'_ne.symm] at h1
      have hsub : ({v, w} : Finset (Fin n)) ⊆ Lmulti := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact hvM
        · exact hwM
      have h1 := Finset.card_le_card hsub
      rwa [Finset.card_pair hw_ne.symm] at h1
    -- Sum `e(L, S) = e(L, S1) + e(L, S2star) + e(L, S2prime)`!
    have hS_part : ∑ u ∈ S, (G'.neighborFinset u ∩ L).card =
        (∑ u ∈ S1, (G'.neighborFinset u ∩ L).card) +
        (∑ u ∈ S2star, (G'.neighborFinset u ∩ L).card) +
        (∑ u ∈ S2prime, (G'.neighborFinset u ∩ L).card) := by
      have h1 : S = S1 ∪ S2 := by
        ext u; simp only [S1, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · intro hu; by_cases h : u ∈ S2 <;> simp [hu, h]
        · rintro (⟨hu, _⟩ | hu); exact hu; exact (Finset.mem_filter.mp hu).1
      have h2 : S2 = S2prime ∪ S2star := by
        ext u; simp only [S2prime, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · intro hu; by_cases h : u ∈ S2star <;> simp [hu, h]
        · rintro (⟨hu, _⟩ | hu); exact hu; exact (Finset.mem_filter.mp hu).1
      conv_lhs => rw [h1]
      rw [Finset.sum_union Finset.sdiff_disjoint]
      conv_lhs => rhs; rw [h2]
      rw [Finset.sum_union Finset.sdiff_disjoint]; ring
    have hS1_le : ∑ u ∈ S1, (G'.neighborFinset u ∩ L).card ≤ S1.card := by
      calc ∑ u ∈ S1, (G'.neighborFinset u ∩ L).card
          ≤ ∑ _u ∈ S1, 1 := Finset.sum_le_sum fun u hu => by
            rcases Finset.mem_sdiff.mp hu with ⟨huS, huNot⟩
            by_contra hgt; exact huNot (Finset.mem_filter.mpr ⟨huS, by omega⟩)
        _ = S1.card := by simp
    have hS2star_eq : ∑ u ∈ S2star, (G'.neighborFinset u ∩ L).card = 2 * S2star.card := by
      calc ∑ u ∈ S2star, (G'.neighborFinset u ∩ L).card
          = ∑ _u ∈ S2star, 2 := Finset.sum_congr rfl fun u hu => hstar_deg2 u hu
        _ = 2 * S2star.card := by simp [mul_comm]
    have hS2prime_le : ∑ u ∈ S2prime, (G'.neighborFinset u ∩ L).card ≤ Lone.card := by
      have hL : ∑ u ∈ S2prime, (G'.neighborFinset u ∩ L).card =
          ∑ v ∈ Lone, (G'.neighborFinset v ∩ S2prime).card := by
        have h1 : ∑ u ∈ S2prime, (G'.neighborFinset u ∩ L).card =
            ∑ u ∈ S2prime, ∑ v ∈ Lone, if G'.Adj u v then 1 else 0 := by
          refine Finset.sum_congr rfl fun u hu => ?_
          rcases Finset.mem_sdiff.mp hu with ⟨huS2, huNot⟩
          rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext v
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter, Lone, Finset.mem_sdiff]
          constructor
          · rintro ⟨hadj, hvL⟩
            refine ⟨⟨hvL, fun hvM => huNot (Finset.mem_filter.mpr ⟨huS2, v,
              Finset.mem_inter.mpr ⟨(G'.mem_neighborFinset u v).mpr hadj, hvM⟩⟩)⟩, hadj⟩
          · rintro ⟨⟨hvL, _⟩, hadj⟩; exact ⟨hadj, hvL⟩
        have h2 : ∑ v ∈ Lone, (G'.neighborFinset v ∩ S2prime).card =
            ∑ v ∈ Lone, ∑ u ∈ S2prime, if G'.Adj u v then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext u
          simp [SimpleGraph.mem_neighborFinset, and_comm, adj_comm]
        rw [h1, h2, Finset.sum_comm]
      rw [hL]
      calc ∑ v ∈ Lone, (G'.neighborFinset v ∩ S2prime).card
          ≤ ∑ _v ∈ Lone, 1 := Finset.sum_le_sum fun v hv => by
            rcases Finset.mem_sdiff.mp hv with ⟨hvL, hvNot⟩
            have hsub : G'.neighborFinset v ∩ S2prime ⊆ G'.neighborFinset v ∩ S2 :=
              Finset.inter_subset_inter_left Finset.sdiff_subset
            have hle := Finset.card_le_card hsub
            by_contra hgt; exact hvNot (Finset.mem_filter.mpr ⟨hvL, by omega⟩)
        _ = Lone.card := by simp
    -- Card identities: `S.card = S1.card + S2star.card + S2prime.card`, `L.card = Lone.card + Lmulti.card`!
    have hS_card : S.card = S1.card + S2star.card + S2prime.card := by
      have h1 : S1.card + S2.card = S.card := by
        have := Finset.card_sdiff_add_card_inter S S2
        rwa [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at this
      have h2 : S2prime.card + S2star.card = S2.card := by
        have := Finset.card_sdiff_add_card_inter S2 S2star
        rwa [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at this
      omega
    have hL_card : L.card = Lone.card + Lmulti.card := by
      have := Finset.card_sdiff_add_card_inter L Lmulti
      rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at this
      change Lone.card + Lmulti.card = L.card at this
      omega
    have hS2_ne : 1 ≤ S2star.card + S2prime.card := by
      have h2 : S2prime.card + S2star.card = S2.card := by
        have := Finset.card_sdiff_add_card_inter S2 S2star
        rwa [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at this
      have hpos : 0 < S2.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS2_empty)
      omega
    by_cases hst : S2star.Nonempty
    · have := hLmulti_ge2 hst; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hst
      have hst0 : S2star.card = 0 := by rw [hst, Finset.card_empty]
      omega

/-! ### Part 5: `lks_path_7` (`P_8`) via `lks_path_6` and Components of `G - P` -/

lemma fin8_inj {α : Type*} {a b c d e f g h : α}
    (h12 : a ≠ b) (h13 : a ≠ c) (h14 : a ≠ d) (h15 : a ≠ e) (h16 : a ≠ f) (h17 : a ≠ g) (h18 : a ≠ h)
    (h23 : b ≠ c) (h24 : b ≠ d) (h25 : b ≠ e) (h26 : b ≠ f) (h27 : b ≠ g) (h28 : b ≠ h)
    (h34 : c ≠ d) (h35 : c ≠ e) (h36 : c ≠ f) (h37 : c ≠ g) (h38 : c ≠ h)
    (h45 : d ≠ e) (h46 : d ≠ f) (h47 : d ≠ g) (h48 : d ≠ h)
    (h56 : e ≠ f) (h57 : e ≠ g) (h58 : e ≠ h)
    (h67 : f ≠ g) (h68 : f ≠ h) (h78 : g ≠ h) :
    Function.Injective ![a, b, c, d, e, f, g, h] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  all_goals first
    | exact absurd hij h12 | exact absurd hij h13 | exact absurd hij h14 | exact absurd hij h15
    | exact absurd hij h16 | exact absurd hij h17 | exact absurd hij h18
    | exact absurd hij h23 | exact absurd hij h24 | exact absurd hij h25 | exact absurd hij h26
    | exact absurd hij h27 | exact absurd hij h28
    | exact absurd hij h34 | exact absurd hij h35 | exact absurd hij h36 | exact absurd hij h37
    | exact absurd hij h38
    | exact absurd hij h45 | exact absurd hij h46 | exact absurd hij h47 | exact absurd hij h48
    | exact absurd hij h56 | exact absurd hij h57 | exact absurd hij h58
    | exact absurd hij h67 | exact absurd hij h68 | exact absurd hij h78
    | exact absurd hij.symm h12 | exact absurd hij.symm h13 | exact absurd hij.symm h14 | exact absurd hij.symm h15
    | exact absurd hij.symm h16 | exact absurd hij.symm h17 | exact absurd hij.symm h18
    | exact absurd hij.symm h23 | exact absurd hij.symm h24 | exact absurd hij.symm h25 | exact absurd hij.symm h26
    | exact absurd hij.symm h27 | exact absurd hij.symm h28
    | exact absurd hij.symm h34 | exact absurd hij.symm h35 | exact absurd hij.symm h36 | exact absurd hij.symm h37
    | exact absurd hij.symm h38
    | exact absurd hij.symm h45 | exact absurd hij.symm h46 | exact absurd hij.symm h47 | exact absurd hij.symm h48
    | exact absurd hij.symm h56 | exact absurd hij.symm h57 | exact absurd hij.symm h58
    | exact absurd hij.symm h67 | exact absurd hij.symm h68 | exact absurd hij.symm h78

set_option maxHeartbeats 1600000 in
/-- **Path Theorem for `k = 7` (`P_8`, connected + `S` independent):** Every connected graph on `n ≥ 1`
    vertices with `S = V \ L` independent and `n ≤ 2 * |L|` contains a path of length `7` (`8` vertices). -/
theorem lks_path_7_indep {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hInd : ∀ u v : Fin n, G.degree u < 7 → G.degree v < 7 → ¬ G.Adj u v)
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => 7 ≤ G.degree v).card) :
    HasPath G 7 := by
  classical
  by_contra hno7
  let L : Finset (Fin n) := Finset.univ.filter fun v : Fin n => 7 ≤ G.degree v
  let S : Finset (Fin n) := Finset.univ \ L
  have hS_L : n ≤ 2 * L.card := hS
  have hS_card_le : S.card ≤ L.card := by
    have hcard : S.card + L.card = n := by
      have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) L
      rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at this
      exact this
    omega
  have hn_ge8 : 8 ≤ n := by
    have hL_pos : 0 < L.card := by omega
    obtain ⟨v0, hv0⟩ := Finset.card_pos.mp hL_pos
    have hdeg := (Finset.mem_filter.mp hv0).2
    have hlt := OMA.R_aist_loebl_komlos_sos_conjecture_R1.lks_degree_lt G v0
    omega
  -- By `lks_path_6`, `G` contains a path `p : Fin 7 → Fin n` of length `6`!
  have hP6 : HasPath G 6 := by
    refine lks_path_6 hn G ?_
    have hsub : L ⊆ Finset.univ.filter fun v : Fin n => 6 ≤ G.degree v := by
      intro v hv; rw [Finset.mem_filter] at hv ⊢; exact ⟨Finset.mem_univ v, by omega⟩
    have := Finset.card_le_card hsub; omega
  rcases hP6 with ⟨p, hpinj, hpadj⟩
  let Pset : Finset (Fin n) := Finset.univ.image p
  have hPset_card : Pset.card = 7 := by
    rw [Finset.card_image_of_injective _ hpinj, Finset.card_univ, Fintype.card_fin]
  have hp_ne : ∀ i j : Fin 7, i ≠ j → p i ≠ p j := fun i j hij h => hij (hpinj h)
  have hneP : ∀ {w : Fin n}, w ∉ Pset → ∀ i : Fin 7, w ≠ p i := fun hw i h =>
    hw (h ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  -- Helper: prepend a 1-vertex, 2-vertex, or 3-vertex path outside `Pset` to a suffix of `p`!
  have hno_ext1_0 : ∀ x ∉ Pset, ¬ G.Adj x (p 0) := by
    intro x hx hadj
    apply hno7
    refine ⟨![x, p 0, p 1, p 2, p 3, p 4, p 5, p 6],
      fin8_inj (hneP hx 0) (hneP hx 1) (hneP hx 2) (hneP hx 3) (hneP hx 4) (hneP hx 5) (hneP hx 6)
        (hp_ne 0 1 (by decide)) (hp_ne 0 2 (by decide)) (hp_ne 0 3 (by decide)) (hp_ne 0 4 (by decide)) (hp_ne 0 5 (by decide)) (hp_ne 0 6 (by decide))
        (hp_ne 1 2 (by decide)) (hp_ne 1 3 (by decide)) (hp_ne 1 4 (by decide)) (hp_ne 1 5 (by decide)) (hp_ne 1 6 (by decide))
        (hp_ne 2 3 (by decide)) (hp_ne 2 4 (by decide)) (hp_ne 2 5 (by decide)) (hp_ne 2 6 (by decide))
        (hp_ne 3 4 (by decide)) (hp_ne 3 5 (by decide)) (hp_ne 3 6 (by decide))
        (hp_ne 4 5 (by decide)) (hp_ne 4 6 (by decide)) (hp_ne 5 6 (by decide)), ?_⟩
    intro i; fin_cases i
    · exact hadj
    · exact hpadj 0
    · exact hpadj 1
    · exact hpadj 2
    · exact hpadj 3
    · exact hpadj 4
    · exact hpadj 5
  have hno_ext1_6 : ∀ x ∉ Pset, ¬ G.Adj x (p 6) := by
    intro x hx hadj
    apply hno7
    refine ⟨![p 0, p 1, p 2, p 3, p 4, p 5, p 6, x],
      fin8_inj (hp_ne 0 1 (by decide)) (hp_ne 0 2 (by decide)) (hp_ne 0 3 (by decide)) (hp_ne 0 4 (by decide)) (hp_ne 0 5 (by decide)) (hp_ne 0 6 (by decide)) (hneP hx 0).symm
        (hp_ne 1 2 (by decide)) (hp_ne 1 3 (by decide)) (hp_ne 1 4 (by decide)) (hp_ne 1 5 (by decide)) (hp_ne 1 6 (by decide)) (hneP hx 1).symm
        (hp_ne 2 3 (by decide)) (hp_ne 2 4 (by decide)) (hp_ne 2 5 (by decide)) (hp_ne 2 6 (by decide)) (hneP hx 2).symm
        (hp_ne 3 4 (by decide)) (hp_ne 3 5 (by decide)) (hp_ne 3 6 (by decide)) (hneP hx 3).symm
        (hp_ne 4 5 (by decide)) (hp_ne 4 6 (by decide)) (hneP hx 4).symm
        (hp_ne 5 6 (by decide)) (hneP hx 5).symm (hneP hx 6).symm, ?_⟩
    intro i; fin_cases i
    · exact hpadj 0
    · exact hpadj 1
    · exact hpadj 2
    · exact hpadj 3
    · exact hpadj 4
    · exact hpadj 5
    · exact hadj.symm
  have hno_ext2_1 : ∀ x y : Fin n, x ∉ Pset → y ∉ Pset → x ≠ y → G.Adj x y → ¬ G.Adj y (p 1) := by
    intro x y hx hy hxy exy eyp
    apply hno7
    refine ⟨![x, y, p 1, p 2, p 3, p 4, p 5, p 6],
      fin8_inj hxy (hneP hx 1) (hneP hx 2) (hneP hx 3) (hneP hx 4) (hneP hx 5) (hneP hx 6)
        (hneP hy 1) (hneP hy 2) (hneP hy 3) (hneP hy 4) (hneP hy 5) (hneP hy 6)
        (hp_ne 1 2 (by decide)) (hp_ne 1 3 (by decide)) (hp_ne 1 4 (by decide)) (hp_ne 1 5 (by decide)) (hp_ne 1 6 (by decide))
        (hp_ne 2 3 (by decide)) (hp_ne 2 4 (by decide)) (hp_ne 2 5 (by decide)) (hp_ne 2 6 (by decide))
        (hp_ne 3 4 (by decide)) (hp_ne 3 5 (by decide)) (hp_ne 3 6 (by decide))
        (hp_ne 4 5 (by decide)) (hp_ne 4 6 (by decide)) (hp_ne 5 6 (by decide)), ?_⟩
    intro i; fin_cases i
    · exact exy
    · exact eyp
    · exact hpadj 1
    · exact hpadj 2
    · exact hpadj 3
    · exact hpadj 4
    · exact hpadj 5
  have hno_ext2_5 : ∀ x y : Fin n, x ∉ Pset → y ∉ Pset → x ≠ y → G.Adj x y → ¬ G.Adj y (p 5) := by
    intro x y hx hy hxy exy eyp
    apply hno7
    refine ⟨![p 0, p 1, p 2, p 3, p 4, p 5, y, x],
      fin8_inj (hp_ne 0 1 (by decide)) (hp_ne 0 2 (by decide)) (hp_ne 0 3 (by decide)) (hp_ne 0 4 (by decide)) (hp_ne 0 5 (by decide)) (hneP hy 0).symm (hneP hx 0).symm
        (hp_ne 1 2 (by decide)) (hp_ne 1 3 (by decide)) (hp_ne 1 4 (by decide)) (hp_ne 1 5 (by decide)) (hneP hy 1).symm (hneP hx 1).symm
        (hp_ne 2 3 (by decide)) (hp_ne 2 4 (by decide)) (hp_ne 2 5 (by decide)) (hneP hy 2).symm (hneP hx 2).symm
        (hp_ne 3 4 (by decide)) (hp_ne 3 5 (by decide)) (hneP hy 3).symm (hneP hx 3).symm
        (hp_ne 4 5 (by decide)) (hneP hy 4).symm (hneP hx 4).symm
        (hneP hy 5).symm (hneP hx 5).symm hxy.symm, ?_⟩
    intro i; fin_cases i
    · exact hpadj 0
    · exact hpadj 1
    · exact hpadj 2
    · exact hpadj 3
    · exact hpadj 4
    · exact eyp.symm
    · exact exy.symm
  have hno_ext3_2 : ∀ x y z : Fin n, x ∉ Pset → y ∉ Pset → z ∉ Pset →
      x ≠ y → x ≠ z → y ≠ z → G.Adj x y → G.Adj y z → ¬ G.Adj z (p 2) := by
    intro x y z hx hy hz hxy hxz hyz exy eyz ezp
    apply hno7
    refine ⟨![x, y, z, p 2, p 3, p 4, p 5, p 6],
      fin8_inj hxy hxz (hneP hx 2) (hneP hx 3) (hneP hx 4) (hneP hx 5) (hneP hx 6)
        hyz (hneP hy 2) (hneP hy 3) (hneP hy 4) (hneP hy 5) (hneP hy 6)
        (hneP hz 2) (hneP hz 3) (hneP hz 4) (hneP hz 5) (hneP hz 6)
        (hp_ne 2 3 (by decide)) (hp_ne 2 4 (by decide)) (hp_ne 2 5 (by decide)) (hp_ne 2 6 (by decide))
        (hp_ne 3 4 (by decide)) (hp_ne 3 5 (by decide)) (hp_ne 3 6 (by decide))
        (hp_ne 4 5 (by decide)) (hp_ne 4 6 (by decide)) (hp_ne 5 6 (by decide)), ?_⟩
    intro i; fin_cases i
    · exact exy
    · exact eyz
    · exact ezp
    · exact hpadj 2
    · exact hpadj 3
    · exact hpadj 4
    · exact hpadj 5
  have hno_ext3_4 : ∀ x y z : Fin n, x ∉ Pset → y ∉ Pset → z ∉ Pset →
      x ≠ y → x ≠ z → y ≠ z → G.Adj x y → G.Adj y z → ¬ G.Adj z (p 4) := by
    intro x y z hx hy hz hxy hxz hyz exy eyz ezp
    apply hno7
    refine ⟨![p 0, p 1, p 2, p 3, p 4, z, y, x],
      fin8_inj (hp_ne 0 1 (by decide)) (hp_ne 0 2 (by decide)) (hp_ne 0 3 (by decide)) (hp_ne 0 4 (by decide)) (hneP hz 0).symm (hneP hy 0).symm (hneP hx 0).symm
        (hp_ne 1 2 (by decide)) (hp_ne 1 3 (by decide)) (hp_ne 1 4 (by decide)) (hneP hz 1).symm (hneP hy 1).symm (hneP hx 1).symm
        (hp_ne 2 3 (by decide)) (hp_ne 2 4 (by decide)) (hneP hz 2).symm (hneP hy 2).symm (hneP hx 2).symm
        (hp_ne 3 4 (by decide)) (hneP hz 3).symm (hneP hy 3).symm (hneP hx 3).symm
        (hneP hz 4).symm (hneP hy 4).symm (hneP hx 4).symm
        hyz.symm hxz.symm hxy.symm, ?_⟩
    intro i; fin_cases i
    · exact hpadj 0
    · exact hpadj 1
    · exact hpadj 2
    · exact hpadj 3
    · exact ezp.symm
    · exact eyz.symm
    · exact exy.symm
  have hno_ext4_3 : ∀ w x y z : Fin n, w ∉ Pset → x ∉ Pset → y ∉ Pset → z ∉ Pset →
      w ≠ x → w ≠ y → w ≠ z → x ≠ y → x ≠ z → y ≠ z →
      G.Adj w x → G.Adj x y → G.Adj y z → ¬ G.Adj z (p 3) := by
    intro w x y z hw hx hy hz hwx hwy hwz hxy hxz hyz ewx exy eyz ezp
    apply hno7
    refine ⟨![w, x, y, z, p 3, p 4, p 5, p 6],
      fin8_inj hwx hwy hwz (hneP hw 3) (hneP hw 4) (hneP hw 5) (hneP hw 6)
        hxy hxz (hneP hx 3) (hneP hx 4) (hneP hx 5) (hneP hx 6)
        hyz (hneP hy 3) (hneP hy 4) (hneP hy 5) (hneP hy 6)
        (hneP hz 3) (hneP hz 4) (hneP hz 5) (hneP hz 6)
        (hp_ne 3 4 (by decide)) (hp_ne 3 5 (by decide)) (hp_ne 3 6 (by decide))
        (hp_ne 4 5 (by decide)) (hp_ne 4 6 (by decide)) (hp_ne 5 6 (by decide)), ?_⟩
    intro i; fin_cases i
    · exact ewx
    · exact exy
    · exact eyz
    · exact ezp
    · exact hpadj 3
    · exact hpadj 4
    · exact hpadj 5
  -- Endpoints `p 0, p 6` are in `S` (since `N(p 0) ⊆ Pset \ {p 0}` has size `≤ 6 < 7`)!
  have hp0_S : p 0 ∈ S := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hL => ?_⟩
    have hdeg := (Finset.mem_filter.mp hL).2
    have hsub : G.neighborFinset (p 0) ⊆ Pset.erase (p 0) := by
      intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
      refine Finset.mem_erase.mpr ⟨(G.ne_of_adj hx).symm, ?_⟩
      by_contra hnot; exact hno_ext1_0 x hnot hx.symm
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree,
      Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩), hPset_card] at hle
    omega
  have hp6_S : p 6 ∈ S := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hL => ?_⟩
    have hdeg := (Finset.mem_filter.mp hL).2
    have hsub : G.neighborFinset (p 6) ⊆ Pset.erase (p 6) := by
      intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
      refine Finset.mem_erase.mpr ⟨(G.ne_of_adj hx).symm, ?_⟩
      by_contra hnot; exact hno_ext1_6 x hnot hx.symm
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree,
      Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨6, Finset.mem_univ _, rfl⟩), hPset_card] at hle
    omega
  -- Therefore `|Pset ∩ S| ≥ 2` and `|Pset ∩ L| ≤ 5`, so `|L \ Pset| ≥ 3`!
  have hPS_ge2 : 2 ≤ (Pset ∩ S).card := by
    have hsub : ({p 0, p 6} : Finset (Fin n)) ⊆ Pset ∩ S := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with ht1 | ht2
      · rw [ht1]; exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hp0_S⟩
      · rw [ht2]; exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨6, Finset.mem_univ _, rfl⟩, hp6_S⟩
    have h1 := Finset.card_le_card hsub
    rwa [Finset.card_pair (hp_ne 0 6 (by decide))] at h1
  have hPL_le5 : (Pset ∩ L).card ≤ 5 := by
    have h1 : (Pset ∩ L).card + (Pset ∩ S).card = 7 := by
      have : Pset ∩ S = Pset \ L := by ext x; simp [S]
      rw [this, add_comm, Finset.card_sdiff_add_card_inter, hPset_card]
    omega
  -- Consider the induced subgraph `Gout` on `Out := Finset.univ \ Pset`!
  let Out : Finset (Fin n) := Finset.univ \ Pset
  let Gout : SimpleGraph Out := G.induce (Out : Set (Fin n))
  -- For any connected component `c` of `Gout`, define its vertex set `Hc : Finset (Fin n)`!
  let Hc (c : Gout.ConnectedComponent) : Finset (Fin n) :=
    (Finset.univ.filter fun x : Out => Gout.connectedComponentMk x = c).image Subtype.val
  have hHc_sub_Out : ∀ c, Hc c ⊆ Out := fun c x hx => by
    rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; exact y.2
  have hHc_disj_P : ∀ c, ∀ x ∈ Hc c, x ∉ Pset := fun c x hx =>
    (Finset.mem_sdiff.mp (hHc_sub_Out c hx)).2
  have hHc_closed : ∀ c, ∀ x ∈ Hc c, ∀ y ∉ Pset, G.Adj x y → y ∈ Hc c := by
    intro c x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨⟨x', hx'⟩, hxF, rfl⟩
    have hyO : y ∈ Out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
    have hadj_out : Gout.Adj ⟨x', hx'⟩ ⟨y, hyO⟩ := hxy
    refine Finset.mem_image.mpr ⟨⟨y, hyO⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    have hxc : Gout.connectedComponentMk ⟨x', hx'⟩ = c := (Finset.mem_filter.mp hxF).2
    rw [← hxc]; exact (ConnectedComponent.sound hadj_out.reachable).symm
  -- Every component `c` of `Gout` with `Hc c ∩ L` nonempty satisfies:
  -- (a) `3 + (Hc c ∩ L).card ≤ (Hc c ∩ S).card`, AND
  -- (b) if `3 ≤ (Hc c ∩ L).card`, then `7 + (Hc c ∩ L).card ≤ (Hc c ∩ S).card`!
  have hcomp_bound : ∀ c : Gout.ConnectedComponent, (Hc c ∩ L).Nonempty →
      3 + (Hc c ∩ L).card ≤ (Hc c ∩ S).card ∧
      (3 ≤ (Hc c ∩ L).card → 7 + (Hc c ∩ L).card ≤ (Hc c ∩ S).card) := by
    intro c ⟨x0, hx0_inter⟩
    rcases Finset.mem_inter.mp hx0_inter with ⟨hx0H, hx0L⟩
    have hx0P : x0 ∉ Pset := hHc_disj_P c x0 hx0H
    have hx0_deg : 7 ≤ G.degree x0 := (Finset.mem_filter.mp hx0L).2
    -- `x0` has a neighbor in `Hc c` (since `|N(x0) ∩ Pset| ≤ 5`, in fact `≤ 3`, wait: `p 0, p 6` forbidden so `≤ 5` → `deg_{Hc} ≥ 2`!).
    have hHc_ge2 : 2 ≤ (Hc c).card := by
      have hsub : G.neighborFinset x0 \ Hc c ⊆ Pset \ {p 0, p 6} := by
        intro y hy
        rcases Finset.mem_sdiff.mp hy with ⟨hnb, hyNotH⟩
        have hxy : G.Adj x0 y := (G.mem_neighborFinset x0 y).mp hnb
        have hyP : y ∈ Pset := by by_contra hnot; exact hyNotH (hHc_closed c x0 hx0H y hnot hxy)
        refine Finset.mem_sdiff.mpr ⟨hyP, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl)
        · exact hno_ext1_0 x0 hx0P hxy
        · exact hno_ext1_6 x0 hx0P hxy
      have hle5 : (G.neighborFinset x0 \ Hc c).card ≤ 5 := by
        have h1 := Finset.card_le_card hsub
        have h2 : (Pset \ {p 0, p 6}).card = 5 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl <;> exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩),
            hPset_card, Finset.card_pair (hp_ne 0 6 (by decide))]
        omega
      have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset x0) (Hc c)
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hs
      have hnb_in : 2 ≤ (G.neighborFinset x0 ∩ Hc c).card := by omega
      have hle_H := Finset.card_le_card (Finset.inter_subset_right : G.neighborFinset x0 ∩ Hc c ⊆ Hc c)
      omega
    -- Every vertex `w ∈ Hc c` has a neighbor `w' ∈ Hc c` (since `c` is connected and `|Hc c| ≥ 2`)!
    have hHc_has_nb : ∀ w ∈ Hc c, ∃ w' ∈ Hc c, G.Adj w w' := by
      intro w hw
      have hpos : 0 < ((Hc c).erase w).card := by rw [Finset.card_erase_of_mem hw]; omega
      obtain ⟨w1, hw1⟩ := Finset.card_pos.mp hpos
      rcases Finset.mem_erase.mp hw1 with ⟨hw1_ne, hw1H⟩
      rcases Finset.mem_image.mp hw with ⟨wO, hwF, rfl⟩
      rcases Finset.mem_image.mp hw1H with ⟨w1O, hw1F, rfl⟩
      have hreach : Gout.Reachable wO w1O := by
        have h1 : Gout.connectedComponentMk wO = Gout.connectedComponentMk w1O := by
          rw [(Finset.mem_filter.mp hwF).2, (Finset.mem_filter.mp hw1F).2]
        exact ConnectedComponent.exact h1
      obtain ⟨q⟩ := hreach
      have hnil : ¬ q.Nil := Walk.not_nil_of_ne (fun heq => hw1_ne (congr_arg Subtype.val heq).symm)
      have hadj : G.Adj wO.1 q.snd.1 := q.adj_snd hnil
      exact ⟨q.snd.1, hHc_closed c wO.1 (Finset.mem_image.mpr ⟨wO, hwF, rfl⟩) q.snd.1
        (Finset.mem_sdiff.mp q.snd.2).2 hadj, hadj⟩
    -- Therefore NO vertex in `Hc c` can be adjacent to `p 0, p 1, p 5, p 6`!
    have hHc_P_sub : ∀ w ∈ Hc c, G.neighborFinset w ∩ Pset ⊆ {p 2, p 3, p 4} := by
      intro w hw z hz
      rcases Finset.mem_inter.mp hz with ⟨hnb, hzP⟩
      have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp hnb
      have hwP : w ∉ Pset := hHc_disj_P c w hw
      rcases hHc_has_nb w hw with ⟨w', hw'H, hww'⟩
      have hw'P : w' ∉ Pset := hHc_disj_P c w' hw'H
      rw [Finset.mem_image] at hzP; rcases hzP with ⟨i, _, rfl⟩
      fin_cases i
      · exact absurd hwz (hno_ext1_0 w hwP)
      · exact absurd hwz (hno_ext2_1 w' w hw'P hwP (G.ne_of_adj hww').symm hww'.symm)
      · simp
      · simp
      · simp
      · exact absurd hwz (hno_ext2_5 w' w hw'P hwP (G.ne_of_adj hww').symm hww'.symm)
      · exact absurd hwz (hno_ext1_6 w hwP)
    -- Every `w ∈ Hc c` has `(N(w) ∩ Pset).card ≤ 3`!
    have hHc_P_le3 : ∀ w ∈ Hc c, (G.neighborFinset w ∩ Pset).card ≤ 3 := fun w hw =>
      (Finset.card_le_card (hHc_P_sub w hw)).trans
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))
    -- Since `G` is connected, `Hc c` has at least one edge to `Pset`!
    have hex_attach : ∃ u ∈ Hc c, G.Adj u (p 2) ∨ G.Adj u (p 3) ∨ G.Adj u (p 4) := by
      obtain ⟨q⟩ := hconn x0 (p 0)
      have hfirst : ∀ {a b : Fin n} (w : G.Walk a b), a ∈ Hc c → b ∈ Pset →
          ∃ u ∈ Hc c, ∃ z ∈ Pset, G.Adj u z := by
        intro a b w
        induction w with
        | @nil x => intro ha hb; exact absurd hb (hHc_disj_P c x ha)
        | @cons x y z hxy r ih =>
          intro hx hz
          by_cases hyP : y ∈ Pset
          · exact ⟨x, hx, y, hyP, hxy⟩
          · exact ih (hHc_closed c x hx y hyP hxy) hz
      rcases hfirst q hx0H (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩) with ⟨u, huH, z, hzP, huz⟩
      have hz_in := hHc_P_sub u huH (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u z).mpr huz, hzP⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
      rcases hz_in with rfl | rfl | rfl
      · exact ⟨u, huH, Or.inl huz⟩
      · exact ⟨u, huH, Or.inr (Or.inl huz)⟩
      · exact ⟨u, huH, Or.inr (Or.inr huz)⟩
    -- Case split: does `Hc c` attach to `p 2` or `p 4` (Case 1), or ONLY to `p 3` (Case 2)?
    by_cases hCase1 : ∃ u ∈ Hc c, G.Adj u (p 2) ∨ G.Adj u (p 4)
    · -- **CASE 1:** `u ∈ Hc c` is adjacent to `p 2` or `p 4`!
      rcases hCase1 with ⟨u, huH, hu24⟩
      have huP : u ∉ Pset := hHc_disj_P c u huH
      -- No path of length 2 in `Hc c` starting at `u`!
      have hno2 : ∀ a b : Fin n, a ∈ Hc c → b ∈ Hc c → a ≠ u → b ≠ u → a ≠ b →
          G.Adj u a → ¬ G.Adj a b := by
        intro a b haH hbH hau hbu hab eua eab
        rcases hu24 with hu2 | hu4
        · exact hno_ext3_2 b a u (hHc_disj_P c b hbH) (hHc_disj_P c a haH) huP
            hab.symm hbu hau eab.symm eua.symm hu2
        · exact hno_ext3_4 b a u (hHc_disj_P c b hbH) (hHc_disj_P c a haH) huP
            hab.symm hbu hau eab.symm eua.symm hu4
      -- Every `w ∈ Hc c` with `w ≠ u` is adjacent to `u`, and has NO other neighbor in `Hc c`!
      have hall_S : ∀ w ∈ Hc c, w ≠ u → w ∈ S := by
        intro w hwH hwu
        -- Shortest path in `Gout` from `u` to `w` has length `1`!
        rcases Finset.mem_image.mp huH with ⟨uO, huF, huEq⟩
        rcases Finset.mem_image.mp hwH with ⟨wO, hwF, hwEq⟩
        have hreach : Gout.Reachable uO wO := ConnectedComponent.exact (by
          rw [(Finset.mem_filter.mp huF).2, (Finset.mem_filter.mp hwF).2])
        obtain ⟨q0⟩ := hreach
        let q := q0.bypass
        have hqp : q.IsPath := q0.bypass_isPath
        have huw : G.Adj u w := by
          have hqpos : 1 ≤ q.length := by
            cases q with
            | nil => exact absurd (huEq.symm.trans hwEq) hwu.symm
            | cons _ _ => simp
          have hqle1 : q.length ≤ 1 := by
            by_contra hgt
            let a := (q.getVert 1).1
            let b := (q.getVert 2).1
            have eua : G.Adj u a := by
              have h1 : Gout.Adj (q.getVert 0) (q.getVert 1) := Walk.adj_getVert_succ q (show 0 < q.length by omega)
              change G.Adj (q.getVert 0).1 (q.getVert 1).1 at h1
              simpa [Walk.getVert_zero, huEq, a] using h1
            have haH : a ∈ Hc c := hHc_closed c u huH a (Finset.mem_sdiff.mp (q.getVert 1).2).2 eua
            have eab : G.Adj a b := Walk.adj_getVert_succ q (show 1 < q.length by omega)
            have hbH : b ∈ Hc c := hHc_closed c a haH b (Finset.mem_sdiff.mp (q.getVert 2).2).2 eab
            have hne01 : q.getVert 0 ≠ q.getVert 1 := fun h => by
              have h1 : q.support[0]'(by rw [Walk.length_support]; omega) =
                  q.support[1]'(by rw [Walk.length_support]; omega) := by
                rw [← Walk.getVert_eq_support_getElem q (by omega),
                  ← Walk.getVert_eq_support_getElem q (by omega)]; exact h
              have := (List.Nodup.getElem_inj_iff hqp.support_nodup).mp h1; omega
            have hne02 : q.getVert 0 ≠ q.getVert 2 := fun h => by
              have h1 : q.support[0]'(by rw [Walk.length_support]; omega) =
                  q.support[2]'(by rw [Walk.length_support]; omega) := by
                rw [← Walk.getVert_eq_support_getElem q (by omega),
                  ← Walk.getVert_eq_support_getElem q (by omega)]; exact h
              have := (List.Nodup.getElem_inj_iff hqp.support_nodup).mp h1; omega
            have hne12 : q.getVert 1 ≠ q.getVert 2 := fun h => by
              have h1 : q.support[1]'(by rw [Walk.length_support]; omega) =
                  q.support[2]'(by rw [Walk.length_support]; omega) := by
                rw [← Walk.getVert_eq_support_getElem q (by omega),
                  ← Walk.getVert_eq_support_getElem q (by omega)]; exact h
              have := (List.Nodup.getElem_inj_iff hqp.support_nodup).mp h1; omega
            have hau : a ≠ u := fun h => hne01 (Subtype.ext (by simpa [Walk.getVert_zero, huEq, a] using h.symm))
            have hbu : b ≠ u := fun h => hne02 (Subtype.ext (by simpa [Walk.getVert_zero, huEq, b] using h.symm))
            have hab : a ≠ b := fun h => hne12 (Subtype.ext h)
            exact hno2 a b haH hbH hau hbu hab eua eab
          have hq1 : q.length = 1 := by omega
          have h1 : Gout.Adj (q.getVert 0) (q.getVert 1) := Walk.adj_getVert_succ q (show 0 < q.length by omega)
          change G.Adj (q.getVert 0).1 (q.getVert 1).1 at h1
          simpa [Walk.getVert_zero, huEq, show q.getVert 1 = wO by rw [← hq1, Walk.getVert_length], hwEq] using h1
        -- Therefore `N(w) ∩ Hc c ⊆ {u}` (size `≤ 1`), and `(N(w) ∩ Pset).card ≤ 3`, so `deg(w) ≤ 4 < 7`!
        have hnbH_le1 : (G.neighborFinset w ∩ Hc c).card ≤ 1 := by
          have hsub : G.neighborFinset w ∩ Hc c ⊆ {u} := by
            intro b hb
            rcases Finset.mem_inter.mp hb with ⟨hnb, hbH⟩
            have hwb : G.Adj w b := (G.mem_neighborFinset w b).mp hnb
            rw [Finset.mem_singleton]
            by_contra hbu
            exact hno2 w b hwH hbH hwu hbu (G.ne_of_adj hwb) huw hwb
          exact (Finset.card_le_card hsub).trans (by simp)
        have hnb_split : G.degree w = (G.neighborFinset w ∩ Hc c).card + (G.neighborFinset w ∩ Pset).card := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint]
          · congr 1; ext z
            simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
            constructor
            · intro hadj
              by_cases hzP : z ∈ Pset
              · exact Or.inr ⟨hadj, hzP⟩
              · exact Or.inl ⟨hadj, hHc_closed c w hwH z hzP hadj⟩
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · rw [Finset.disjoint_left]; intro z hz1 hz2
            exact hHc_disj_P c z (Finset.mem_inter.mp hz1).2 (Finset.mem_inter.mp hz2).2
        have hP3 := hHc_P_le3 w hwH
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwL => by
          have := (Finset.mem_filter.mp hwL).2; omega⟩
      -- So `Hc c ∩ L = {u}`, hence `x0 = u`, `(Hc c ∩ L).card = 1`, and `deg_{Hc}(u) ≥ 4` gives `(Hc c ∩ S).card ≥ 4`!
      have hx0_eq_u : x0 = u := by
        by_contra hne
        exact (Finset.mem_sdiff.mp (hall_S x0 hx0H hne)).2 hx0L
      subst hx0_eq_u
      have hHL_le1 : (Hc c ∩ L).card ≤ 1 := by
        have hsub : Hc c ∩ L ⊆ {x0} := by
          intro w hw; rw [Finset.mem_singleton]
          by_contra hne
          exact (Finset.mem_sdiff.mp (hall_S w (Finset.mem_inter.mp hw).1 hne)).2 (Finset.mem_inter.mp hw).2
        exact (Finset.card_le_card hsub).trans (by simp)
      have hHS_ge4 : 4 ≤ (Hc c ∩ S).card := by
        have hnb_split : G.degree x0 = (G.neighborFinset x0 ∩ Hc c).card + (G.neighborFinset x0 ∩ Pset).card := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint]
          · congr 1; ext z
            simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
            constructor
            · intro hadj
              by_cases hzP : z ∈ Pset
              · exact Or.inr ⟨hadj, hzP⟩
              · exact Or.inl ⟨hadj, hHc_closed c x0 hx0H z hzP hadj⟩
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · rw [Finset.disjoint_left]; intro z hz1 hz2
            exact hHc_disj_P c z (Finset.mem_inter.mp hz1).2 (Finset.mem_inter.mp hz2).2
        have hsub : G.neighborFinset x0 ∩ Hc c ⊆ Hc c ∩ S := by
          intro w hw
          rcases Finset.mem_inter.mp hw with ⟨hnb, hwH⟩
          have hne : w ≠ x0 := (G.ne_of_adj ((G.mem_neighborFinset x0 w).mp hnb)).symm
          exact Finset.mem_inter.mpr ⟨hwH, hall_S w hwH hne⟩
        have h1 := Finset.card_le_card hsub
        have hP3 := hHc_P_le3 x0 hx0H
        omega
      exact ⟨by omega, fun h3 => by omega⟩
    · -- **CASE 2:** `Hc c` attaches ONLY to `p 3`!
      push Not at hCase1
      have hHc_P_sub3 : ∀ w ∈ Hc c, G.neighborFinset w ∩ Pset ⊆ {p 3} := by
        intro w hw z hz
        have h1 := hHc_P_sub w hw hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
        rcases Finset.mem_inter.mp hz with ⟨hnb, _⟩
        have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp hnb
        rcases h1 with rfl | rfl | rfl
        · exact absurd hwz (hCase1 w hw).1
        · rfl
        · exact absurd hwz (hCase1 w hw).2
      have hHc_P_le1 : ∀ w ∈ Hc c, (G.neighborFinset w ∩ Pset).card ≤ 1 := fun w hw =>
        (Finset.card_le_card (hHc_P_sub3 w hw)).trans (by simp)
      have hdeg_split : ∀ w ∈ Hc c, G.degree w = (G.neighborFinset w ∩ Hc c).card + (G.neighborFinset w ∩ Pset).card := by
        intro w hw
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint]
        · congr 1; ext z
          simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
          constructor
          · intro hadj
            by_cases hzP : z ∈ Pset
            · exact Or.inr ⟨hadj, hzP⟩
            · exact Or.inl ⟨hadj, hHc_closed c w hw z hzP hadj⟩
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · rw [Finset.disjoint_left]; intro z hz1 hz2
          exact hHc_disj_P c z (Finset.mem_inter.mp hz1).2 (Finset.mem_inter.mp hz2).2
      -- Pick `u ∈ Hc c` adjacent to `p 3`!
      rcases hex_attach with ⟨u, huH, hu2 | hu3 | hu4⟩
      · exact absurd hu2 (hCase1 u huH).1
      · have huP : u ∉ Pset := hHc_disj_P c u huH
        -- `Hc c` has NO path of length `3` starting at `u`!
        have hno3 : ∀ a b d : Fin n, a ∈ Hc c → b ∈ Hc c → d ∈ Hc c →
            u ≠ a → u ≠ b → u ≠ d → a ≠ b → a ≠ d → b ≠ d →
            G.Adj u a → G.Adj a b → ¬ G.Adj b d := fun a b d haH hbH hdH hua hub hud hab had hbd eua eab ebd =>
          hno_ext4_3 d b a u (hHc_disj_P c d hdH) (hHc_disj_P c b hbH) (hHc_disj_P c a haH) huP
            hbd.symm had.symm hud.symm hab.symm hub.symm hua.symm ebd.symm eab.symm eua.symm hu3
        let W : Finset (Fin n) := (Hc c ∩ L).erase u
        -- Every `w ∈ W` is adjacent to `u`, and its neighbor set `A(w) := (N(w) ∩ Hc c).erase u` has size `≥ 5`!
        have hW_adj_u : ∀ w ∈ W, G.Adj u w := by
          intro w hw
          rcases Finset.mem_erase.mp hw with ⟨hwu, hwHL⟩
          rcases Finset.mem_inter.mp hwHL with ⟨hwH, hwL⟩
          have hw_deg : 7 ≤ G.degree w := (Finset.mem_filter.mp hwL).2
          have hw_degH : 6 ≤ (G.neighborFinset w ∩ Hc c).card := by
            have := hdeg_split w hwH; have := hHc_P_le1 w hwH; omega
          rcases Finset.mem_image.mp huH with ⟨uO, huF, huEq⟩
          rcases Finset.mem_image.mp hwH with ⟨wO, hwF, hwEq⟩
          have hreach : Gout.Reachable uO wO := ConnectedComponent.exact (by
            rw [(Finset.mem_filter.mp huF).2, (Finset.mem_filter.mp hwF).2])
          obtain ⟨q0⟩ := hreach
          let q := q0.bypass
          have hqp : q.IsPath := q0.bypass_isPath
          have hqpos : 1 ≤ q.length := by
            cases q with
            | nil => exact absurd (huEq.symm.trans hwEq) hwu.symm
            | cons _ _ => simp
          have hqle1 : q.length ≤ 1 := by
            by_contra hgt
            by_cases hq2 : q.length = 2
            · -- `q = (u, a, w)`: pick `b ∈ (N(w) ∩ Hc c) \ {u, a}` → 3-path `(u, a, w, b)`!
              let a := (q.getVert 1).1
              have eua : G.Adj u a := by
                have h1 : Gout.Adj (q.getVert 0) (q.getVert 1) := Walk.adj_getVert_succ q (show 0 < q.length by omega)
                change G.Adj (q.getVert 0).1 (q.getVert 1).1 at h1
                simpa [Walk.getVert_zero, huEq, a] using h1
              have eaw : G.Adj a w := by
                have h1 : Gout.Adj (q.getVert 1) (q.getVert 2) := Walk.adj_getVert_succ q (show 1 < q.length by omega)
                change G.Adj (q.getVert 1).1 (q.getVert 2).1 at h1
                simpa [a, show q.getVert 2 = wO by rw [← hq2, Walk.getVert_length], hwEq] using h1
              have haH : a ∈ Hc c := hHc_closed c u huH a (Finset.mem_sdiff.mp (q.getVert 1).2).2 eua
              have hpos : 0 < ((G.neighborFinset w ∩ Hc c) \ {u, a}).card := by
                have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset w ∩ Hc c) ({u, a} : Finset (Fin n))
                have hle2 : ((G.neighborFinset w ∩ Hc c) ∩ {u, a}).card ≤ 2 :=
                  (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
                omega
              obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
              rcases Finset.mem_sdiff.mp hb with ⟨hb_nbH, hb_not⟩
              rcases Finset.mem_inter.mp hb_nbH with ⟨hb_nb, hbH⟩
              have ewb : G.Adj w b := (G.mem_neighborFinset w b).mp hb_nb
              simp only [Finset.mem_insert, Finset.mem_singleton] at hb_not
              push Not at hb_not
              exact hno3 a w b haH hwH hbH (G.ne_of_adj eua) hwu.symm hb_not.1.symm
                (G.ne_of_adj eaw) hb_not.2.symm (G.ne_of_adj ewb) eua eaw ewb
            · -- `q.length ≥ 3`: `(u, q.getVert 1, q.getVert 2, q.getVert 3)` is a 3-path!
              have hq3 : 3 ≤ q.length := by omega
              let a := (q.getVert 1).1
              let b := (q.getVert 2).1
              let d := (q.getVert 3).1
              have eua : G.Adj u a := by
                have h1 : Gout.Adj (q.getVert 0) (q.getVert 1) := Walk.adj_getVert_succ q (show 0 < q.length by omega)
                change G.Adj (q.getVert 0).1 (q.getVert 1).1 at h1
                simpa [Walk.getVert_zero, huEq, a] using h1
              have eab : G.Adj a b := Walk.adj_getVert_succ q (show 1 < q.length by omega)
              have ebd : G.Adj b d := Walk.adj_getVert_succ q (show 2 < q.length by omega)
              have haH : a ∈ Hc c := hHc_closed c u huH a (Finset.mem_sdiff.mp (q.getVert 1).2).2 eua
              have hbH : b ∈ Hc c := hHc_closed c a haH b (Finset.mem_sdiff.mp (q.getVert 2).2).2 eab
              have hdH : d ∈ Hc c := hHc_closed c b hbH d (Finset.mem_sdiff.mp (q.getVert 3).2).2 ebd
              have hqne : ∀ i j : ℕ, i ≤ 3 → j ≤ 3 → i ≠ j → (q.getVert i).1 ≠ (q.getVert j).1 := fun i j hi hj hij heq => by
                have h1 : q.support[i]'(by rw [Walk.length_support]; omega) =
                    q.support[j]'(by rw [Walk.length_support]; omega) := by
                  rw [← Walk.getVert_eq_support_getElem q (by omega),
                    ← Walk.getVert_eq_support_getElem q (by omega)]
                  exact Subtype.ext heq
                exact hij ((List.Nodup.getElem_inj_iff hqp.support_nodup).mp h1)
              have hu0 : (q.getVert 0).1 = u := by simpa [Walk.getVert_zero] using huEq
              exact hno3 a b d haH hbH hdH
                (hu0 ▸ hqne 0 1 (by omega) (by omega) (by omega))
                (hu0 ▸ hqne 0 2 (by omega) (by omega) (by omega))
                (hu0 ▸ hqne 0 3 (by omega) (by omega) (by omega))
                (hqne 1 2 (by omega) (by omega) (by omega))
                (hqne 1 3 (by omega) (by omega) (by omega))
                (hqne 2 3 (by omega) (by omega) (by omega))
                eua eab ebd
          have hq1 : q.length = 1 := by omega
          have h1 : Gout.Adj (q.getVert 0) (q.getVert 1) := Walk.adj_getVert_succ q (show 0 < q.length by omega)
          change G.Adj (q.getVert 0).1 (q.getVert 1).1 at h1
          simpa [Walk.getVert_zero, huEq, show q.getVert 1 = wO by rw [← hq1, Walk.getVert_length], hwEq] using h1
        let Aw (w : Fin n) : Finset (Fin n) := (G.neighborFinset w ∩ Hc c).erase u
        have hAw_card : ∀ w ∈ W, 5 ≤ (Aw w).card := by
          intro w hw
          rcases Finset.mem_erase.mp hw with ⟨_, hwHL⟩
          rcases Finset.mem_inter.mp hwHL with ⟨hwH, hwL⟩
          have hw_deg : 7 ≤ G.degree w := (Finset.mem_filter.mp hwL).2
          have hw_degH : 6 ≤ (G.neighborFinset w ∩ Hc c).card := by
            have := hdeg_split w hwH; have := hHc_P_le1 w hwH; omega
          have he := Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w u).mpr (hW_adj_u w hw).symm, huH⟩)
          change (Aw w).card = (G.neighborFinset w ∩ Hc c).card - 1 at he
          omega
        have hAw_sub_S : ∀ w ∈ W, Aw w ⊆ Hc c ∩ S := by
          intro w hw a ha
          rcases Finset.mem_erase.mp ha with ⟨hau, ha_nbH⟩
          rcases Finset.mem_inter.mp ha_nbH with ⟨ha_nb, haH⟩
          have ewa : G.Adj w a := (G.mem_neighborFinset w a).mp ha_nb
          have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
          have hwH : w ∈ Hc c := (Finset.mem_inter.mp (Finset.mem_erase.mp hw).2).1
          have euw : G.Adj u w := hW_adj_u w hw
          -- `N(a) ∩ Hc c ⊆ {u, w}` (else 3-path `(u, w, a, b)`)!
          have hsub : G.neighborFinset a ∩ Hc c ⊆ {u, w} := by
            intro b hb
            rcases Finset.mem_inter.mp hb with ⟨hb_nb, hbH⟩
            have eab : G.Adj a b := (G.mem_neighborFinset a b).mp hb_nb
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_contra hnot; push Not at hnot
            exact hno3 w a b hwH haH hbH hwu.symm hau.symm hnot.1.symm
              (G.ne_of_adj ewa) hnot.2.symm (G.ne_of_adj eab) euw ewa eab
          have hle2 : (G.neighborFinset a ∩ Hc c).card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
          have ha_deg : G.degree a ≤ 3 := by
            have := hdeg_split a haH; have := hHc_P_le1 a haH; omega
          exact Finset.mem_inter.mpr ⟨haH, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, fun haL => by
            have := (Finset.mem_filter.mp haL).2; omega⟩⟩
        have hAw_disj : Set.PairwiseDisjoint (W : Set (Fin n)) Aw := by
          intro w1 hw1 w2 hw2 hne
          change Disjoint (Aw w1) (Aw w2)
          rw [Finset.disjoint_left]
          intro a ha1 ha2
          rcases Finset.mem_erase.mp ha1 with ⟨hau, ha1_nbH⟩
          rcases Finset.mem_inter.mp ha1_nbH with ⟨ha1_nb, haH⟩
          rcases Finset.mem_inter.mp (Finset.mem_erase.mp ha2).2 with ⟨ha2_nb, _⟩
          have ew1a : G.Adj w1 a := (G.mem_neighborFinset w1 a).mp ha1_nb
          have ew2a : G.Adj w2 a := (G.mem_neighborFinset w2 a).mp ha2_nb
          have hw1H : w1 ∈ Hc c := (Finset.mem_inter.mp (Finset.mem_erase.mp hw1).2).1
          have hw2H : w2 ∈ Hc c := (Finset.mem_inter.mp (Finset.mem_erase.mp hw2).2).1
          exact hno3 w1 a w2 hw1H haH hw2H (Finset.mem_erase.mp hw1).1.symm hau.symm
            (Finset.mem_erase.mp hw2).1.symm (G.ne_of_adj ew1a) hne (G.ne_of_adj ew2a).symm
            (hW_adj_u w1 hw1) ew1a ew2a.symm
        -- Case 2a: `W = ∅`, so `Hc c ∩ L = {u}` and `(Hc c ∩ S).card ≥ 6`!
        by_cases hW_empty : W = ∅
        · have hHL_le1 : (Hc c ∩ L).card ≤ 1 := by
            have hsub : Hc c ∩ L ⊆ {u} := fun w hw => by
              rw [Finset.mem_singleton]; by_contra hne
              have : w ∈ W := Finset.mem_erase.mpr ⟨hne, hw⟩
              rw [hW_empty] at this; exact Finset.notMem_empty w this
            exact (Finset.card_le_card hsub).trans (by simp)
          have hx0_eq_u : x0 = u := by
            by_contra hne
            have : x0 ∈ W := Finset.mem_erase.mpr ⟨hne, hx0_inter⟩
            rw [hW_empty] at this; exact Finset.notMem_empty x0 this
          subst hx0_eq_u
          have hHS_ge6 : 6 ≤ (Hc c ∩ S).card := by
            have hsub : G.neighborFinset x0 ∩ Hc c ⊆ Hc c ∩ S := by
              intro w hw
              rcases Finset.mem_inter.mp hw with ⟨hnb, hwH⟩
              have hne : w ≠ x0 := (G.ne_of_adj ((G.mem_neighborFinset x0 w).mp hnb)).symm
              refine Finset.mem_inter.mpr ⟨hwH, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwL => ?_⟩⟩
              have : w ∈ W := Finset.mem_erase.mpr ⟨hne, Finset.mem_inter.mpr ⟨hwH, hwL⟩⟩
              rw [hW_empty] at this; exact Finset.notMem_empty w this
            have h1 := Finset.card_le_card hsub
            have := hdeg_split x0 hx0H; have := hHc_P_le1 x0 hx0H
            omega
          exact ⟨by omega, fun h3 => by omega⟩
        · -- Case 2b: `W` is nonempty, `|Hc c ∩ S| ≥ 5 * |W|` and `|Hc c ∩ L| ≤ |W| + 1`!
          have hW_pos : 1 ≤ W.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hW_empty)
          have hHL_le : (Hc c ∩ L).card ≤ W.card + 1 := by
            by_cases huL : u ∈ Hc c ∩ L
            · have h1 := Finset.card_erase_of_mem huL
              change W.card = (Hc c ∩ L).card - 1 at h1
              omega
            · have h1 : W = Hc c ∩ L := Finset.erase_eq_of_notMem huL
              rw [h1]; omega
          have hHS_ge : 5 * W.card ≤ (Hc c ∩ S).card := by
            have hsub : W.biUnion Aw ⊆ Hc c ∩ S := Finset.biUnion_subset.mpr hAw_sub_S
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_biUnion hAw_disj] at h1
            have h2 : 5 * W.card ≤ ∑ w ∈ W, (Aw w).card := by
              calc 5 * W.card = ∑ _w ∈ W, 5 := by simp [mul_comm]
                _ ≤ ∑ w ∈ W, (Aw w).card := Finset.sum_le_sum hAw_card
            omega
          exact ⟨by omega, fun h3 => by omega⟩
      · exact absurd hu4 (hCase1 u huH).2
  -- Finally, sum `|Hc c ∩ L|` and `|Hc c ∩ S|` over all components `c` of `Gout`!
  have hsum_L : ∑ c : Gout.ConnectedComponent, (Hc c ∩ L).card = (L \ Pset).card := by
    have hbij : (L \ Pset).card = (Finset.univ.filter fun x : Out => x.1 ∈ L).card := by
      refine Finset.card_bij (fun x hx => ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩⟩) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).1⟩
      · intro a _ b _ h; exact congr_arg Subtype.val h
      · intro x hx
        exact ⟨x.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hx).2, (Finset.mem_sdiff.mp x.2).2⟩, rfl⟩
    have hfib := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ.filter fun x : Out => x.1 ∈ L)
      Finset.univ Gout.connectedComponentMk
    simp only [Finset.mem_univ, Finset.filter_true] at hfib
    rw [hbij, ← hfib]
    refine Finset.sum_congr rfl fun c _ => ?_
    refine (Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_).symm
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxL, hxc⟩
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxc⟩, rfl⟩,
        (Finset.mem_filter.mp hxL).2⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hyH, hyL⟩
      rcases Finset.mem_image.mp hyH with ⟨x, hxF, rfl⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyL⟩, (Finset.mem_filter.mp hxF).2⟩, rfl⟩
  have hsum_S : ∑ c : Gout.ConnectedComponent, (Hc c ∩ S).card = (S \ Pset).card := by
    have hbij : (S \ Pset).card = (Finset.univ.filter fun x : Out => x.1 ∈ S).card := by
      refine Finset.card_bij (fun x hx => ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩⟩) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).1⟩
      · intro a _ b _ h; exact congr_arg Subtype.val h
      · intro x hx
        exact ⟨x.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hx).2, (Finset.mem_sdiff.mp x.2).2⟩, rfl⟩
    have hfib := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ.filter fun x : Out => x.1 ∈ S)
      Finset.univ Gout.connectedComponentMk
    simp only [Finset.mem_univ, Finset.filter_true] at hfib
    rw [hbij, ← hfib]
    refine Finset.sum_congr rfl fun c _ => ?_
    refine (Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_).symm
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxS, hxc⟩
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxc⟩, rfl⟩,
        (Finset.mem_filter.mp hxS).2⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hyH, hyS⟩
      rcases Finset.mem_image.mp hyH with ⟨x, hxF, rfl⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyS⟩, (Finset.mem_filter.mp hxF).2⟩, rfl⟩
  let Act : Finset Gout.ConnectedComponent := Finset.univ.filter fun c => (Hc c ∩ L).Nonempty
  have hAct_sumL : ∑ c ∈ Act, (Hc c ∩ L).card = (L \ Pset).card := by
    rw [← hsum_L]
    refine Finset.sum_subset (Finset.subset_univ _) fun c _ hcNot => ?_
    have hnot : ¬ (Hc c ∩ L).Nonempty := fun h => hcNot (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩)
    rw [Finset.not_nonempty_iff_eq_empty] at hnot
    rw [hnot, Finset.card_empty]
  have hL_split : (L \ Pset).card + (Pset ∩ L).card = L.card := by
    have := Finset.card_sdiff_add_card_inter L Pset; rwa [Finset.inter_comm] at this
  have hS_split : (S \ Pset).card + (Pset ∩ S).card = S.card := by
    have := Finset.card_sdiff_add_card_inter S Pset; rwa [Finset.inter_comm] at this
  have hPS_PL : (Pset ∩ L).card + (Pset ∩ S).card = 7 := by
    have : Pset ∩ S = Pset \ L := by ext x; simp [S]
    rw [this, add_comm, Finset.card_sdiff_add_card_inter, hPset_card]
  by_cases hAct_ne : Act.Nonempty
  · -- **SUBCASE A:** `Act` is nonempty (`|L \ Pset| ≥ 1`)!
    have hAct_pos : 1 ≤ Act.card := Finset.card_pos.mpr hAct_ne
    have hAct_ge3 : 3 * Act.card + ∑ c ∈ Act, (Hc c ∩ L).card ≤ ∑ c ∈ Act, (Hc c ∩ S).card := by
      calc 3 * Act.card + ∑ c ∈ Act, (Hc c ∩ L).card
          = ∑ c ∈ Act, (3 + (Hc c ∩ L).card) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ c ∈ Act, (Hc c ∩ S).card := Finset.sum_le_sum fun c hc =>
              (hcomp_bound c (Finset.mem_filter.mp hc).2).1
    have hAct_sumS : ∑ c ∈ Act, (Hc c ∩ S).card ≤ (S \ Pset).card := by
      rw [← hsum_S]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    by_cases hPL5 : (Pset ∩ L).card = 5
    · -- Then `p 1 ∈ L` (since `p 0, p 6 ∈ S` and `|Pset| = 7`), so `p 1` has a neighbor `w ∉ Pset`!
      have hp1_L : p 1 ∈ L := by
        by_contra hnot
        have hp1_S : p 1 ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
        have hsub : ({p 0, p 1, p 6} : Finset (Fin n)) ⊆ Pset ∩ S := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with ht1 | ht2 | ht3
          · rw [ht1]; exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hp0_S⟩
          · rw [ht2]; exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩, hp1_S⟩
          · rw [ht3]; exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨6, Finset.mem_univ _, rfl⟩, hp6_S⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hp_ne 0 1 (by decide), hp_ne 0 6 (by decide)]),
          Finset.card_pair (hp_ne 1 6 (by decide))] at h1
        omega
      have hp1_deg : 7 ≤ G.degree (p 1) := (Finset.mem_filter.mp hp1_L).2
      have hex_w : (G.neighborFinset (p 1) \ Pset).Nonempty := by
        rw [← Finset.card_pos]
        have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset (p 1)) Pset
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hs
        have hinter : (G.neighborFinset (p 1) ∩ Pset).card ≤ 6 := by
          have hsub : G.neighborFinset (p 1) ∩ Pset ⊆ Pset.erase (p 1) := by
            intro x hx; rcases Finset.mem_inter.mp hx with ⟨hnb, hxP⟩
            exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset _ _).mp hnb)).symm, hxP⟩
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩), hPset_card] at h1
          exact h1
        omega
      obtain ⟨w, hw_mem⟩ := hex_w
      rcases Finset.mem_sdiff.mp hw_mem with ⟨hw_nb, hwP⟩
      have hp1w : G.Adj (p 1) w := (G.mem_neighborFinset (p 1) w).mp hw_nb
      have hwO : w ∈ Out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwP⟩
      let cw := Gout.connectedComponentMk ⟨w, hwO⟩
      have hw_in_cw : w ∈ Hc cw :=
        Finset.mem_image.mpr ⟨⟨w, hwO⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      -- `cw ∉ Act`: if `cw ∈ Act`, then `|Hc cw| ≥ 2` so `w` has a neighbor `w' ∈ Hc cw`, contradicting `hno_ext2_1`!
      have hcw_not_Act : cw ∉ Act := by
        intro hcw_in
        rcases (Finset.mem_filter.mp hcw_in).2 with ⟨y0, hy0⟩
        rcases Finset.mem_inter.mp hy0 with ⟨hy0H, hy0L⟩
        have hy0_deg : 7 ≤ G.degree y0 := (Finset.mem_filter.mp hy0L).2
        have hcw_ge2 : 2 ≤ (Hc cw).card := by
          have hsub : G.neighborFinset y0 \ Hc cw ⊆ Pset \ {p 0, p 6} := by
            intro z hz; rcases Finset.mem_sdiff.mp hz with ⟨hnb, hzNot⟩
            have hyz : G.Adj y0 z := (G.mem_neighborFinset y0 z).mp hnb
            have hzP : z ∈ Pset := by by_contra hnot; exact hzNot (hHc_closed cw y0 hy0H z hnot hyz)
            refine Finset.mem_sdiff.mpr ⟨hzP, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl)
            · exact hno_ext1_0 y0 (hHc_disj_P cw y0 hy0H) hyz
            · exact hno_ext1_6 y0 (hHc_disj_P cw y0 hy0H) hyz
          have hle5 : (G.neighborFinset y0 \ Hc cw).card ≤ 5 := by
            have h1 := Finset.card_le_card hsub
            have h2 : (Pset \ {p 0, p 6}).card = 5 := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (by
                intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl <;> exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩),
                hPset_card, Finset.card_pair (hp_ne 0 6 (by decide))]
            omega
          have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset y0) (Hc cw)
          rw [SimpleGraph.card_neighborFinset_eq_degree] at hs
          have hle_H := Finset.card_le_card (Finset.inter_subset_right : G.neighborFinset y0 ∩ Hc cw ⊆ Hc cw)
          omega
        have hpos : 0 < ((Hc cw).erase w).card := by rw [Finset.card_erase_of_mem hw_in_cw]; omega
        obtain ⟨w1, hw1⟩ := Finset.card_pos.mp hpos
        rcases Finset.mem_erase.mp hw1 with ⟨hw1_ne, hw1H⟩
        rcases Finset.mem_image.mp hw1H with ⟨w1O, hw1F, rfl⟩
        have hreach : Gout.Reachable ⟨w, hwO⟩ w1O := ConnectedComponent.exact (Finset.mem_filter.mp hw1F).2.symm
        obtain ⟨q⟩ := hreach
        have hnil : ¬ q.Nil := Walk.not_nil_of_ne (fun heq => hw1_ne (congr_arg Subtype.val heq).symm)
        have hadj : G.Adj w q.snd.1 := q.adj_snd hnil
        exact hno_ext2_1 q.snd.1 w (Finset.mem_sdiff.mp q.snd.2).2 hwP (G.ne_of_adj hadj).symm hadj.symm hp1w.symm
      -- Since `cw ∉ Act`, `w ∈ Hc cw ∩ S`, so `∑_{c ∈ Act} |Hc c ∩ S| + 1 ≤ (S \ Pset).card`!
      have hwS : w ∈ S := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwL => hcw_not_Act ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ cw, ⟨w, Finset.mem_inter.mpr ⟨hw_in_cw, hwL⟩⟩⟩
      have hcw_S_pos : 1 ≤ (Hc cw ∩ S).card := Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hw_in_cw, hwS⟩⟩
      have hAct_sumS_plus : ∑ c ∈ Act, (Hc c ∩ S).card + 1 ≤ (S \ Pset).card := by
        rw [← hsum_S]
        have hsub : insert cw Act ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset (f := fun c => (Hc c ∩ S).card) hsub
        rw [Finset.sum_insert hcw_not_Act] at hle
        omega
      omega
    · -- `(Pset ∩ L).card ≤ 4` so `(Pset ∩ L).card ≤ (Pset ∩ S).card + 1`, immediate contradiction!
      omega
  · -- **SUBCASE B:** `Act = ∅`, i.e., `L ⊆ Pset`, so `L.card ≤ 5`!
    rw [Finset.not_nonempty_iff_eq_empty] at hAct_ne
    rw [hAct_ne, Finset.sum_empty] at hAct_sumL
    have hL_le5 : L.card ≤ 5 := by omega
    have hL_ge4 : 4 ≤ L.card := by omega
    have hLS_sum : L.card + S.card = n := by
      have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) L
      simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h1
      change S.card + L.card = n at h1
      omega
    by_cases hL4 : L.card = 4
    · -- `L.card = 4, S.card = 4, n = 8`: every `v ∈ L` has `deg v = 7 = n - 1`, so `K_{4,4} ⊆ G` → `P_8`!
      have hS4 : S.card = 4 := by omega
      have hn8 : n = 8 := by omega
      let eL : Fin 4 ≃ L := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hL4])).symm
      let eS : Fin 4 ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS4])).symm
      have hadj_all : ∀ i j : Fin 4, G.Adj (eL i).1 (eS j).1 := by
        intro i j
        have hdeg : 7 ≤ G.degree (eL i).1 := (Finset.mem_filter.mp (eL i).2).2
        have hsub : G.neighborFinset (eL i).1 ⊆ Finset.univ.erase (eL i).1 := by
          intro x hx; exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset _ _).mp hx)).symm, Finset.mem_univ _⟩
        have heq : G.neighborFinset (eL i).1 = Finset.univ.erase (eL i).1 :=
          Finset.eq_of_subset_of_card_le hsub (by
            rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin]; omega)
        have hne : (eS j).1 ≠ (eL i).1 := fun h => (Finset.mem_sdiff.mp (eS j).2).2 (h ▸ (eL i).2)
        have hmem : (eS j).1 ∈ G.neighborFinset (eL i).1 := by rw [heq]; exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
        exact (G.mem_neighborFinset _ _).mp hmem
      have hdisj : ∀ i j : Fin 4, (eL i).1 ≠ (eS j).1 := fun i j h =>
        (Finset.mem_sdiff.mp (eS j).2).2 (h ▸ (eL i).2)
      have hLne : ∀ i j : Fin 4, i ≠ j → (eL i).1 ≠ (eL j).1 := fun i j hij h => hij (eL.injective (Subtype.ext h))
      have hSne : ∀ i j : Fin 4, i ≠ j → (eS i).1 ≠ (eS j).1 := fun i j hij h => hij (eS.injective (Subtype.ext h))
      apply hno7
      refine ⟨![(eS 0).1, (eL 0).1, (eS 1).1, (eL 1).1, (eS 2).1, (eL 2).1, (eS 3).1, (eL 3).1],
        fin8_inj (hdisj 0 0).symm (hSne 0 1 (by decide)) (hdisj 1 0).symm (hSne 0 2 (by decide)) (hdisj 2 0).symm (hSne 0 3 (by decide)) (hdisj 3 0).symm
          (hdisj 0 1) (hLne 0 1 (by decide)) (hdisj 0 2) (hLne 0 2 (by decide)) (hdisj 0 3) (hLne 0 3 (by decide))
          (hdisj 1 1).symm (hSne 1 2 (by decide)) (hdisj 2 1).symm (hSne 1 3 (by decide)) (hdisj 3 1).symm
          (hdisj 1 2) (hLne 1 2 (by decide)) (hdisj 1 3) (hLne 1 3 (by decide))
          (hdisj 2 2).symm (hSne 2 3 (by decide)) (hdisj 3 2).symm
          (hdisj 2 3) (hLne 2 3 (by decide)) (hdisj 3 3).symm, ?_⟩
      intro i; fin_cases i
      · exact (hadj_all 0 0).symm
      · exact hadj_all 0 1
      · exact (hadj_all 1 1).symm
      · exact hadj_all 1 2
      · exact (hadj_all 2 2).symm
      · exact hadj_all 2 3
      · exact (hadj_all 3 3).symm
    · -- `L.card = 5`: `L = {p 1, p 2, p 3, p 4, p 5}`, `|S \ Pset| ≤ 3`, count `e(L, S)`!
      have hL5 : L.card = 5 := by omega
      have hS_out_le3 : (S \ Pset).card ≤ 3 := by omega
      have hP_in_L : ∀ i : Fin 7, i ≠ 0 → i ≠ 6 → p i ∈ L := by
        intro i hi0 hi6
        by_contra hnot
        have hiS : p i ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
        have hsub : ({p 0, p i, p 6} : Finset (Fin n)) ⊆ Pset ∩ S := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with ht1 | ht2 | ht3
          · rw [ht1]; exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hp0_S⟩
          · rw [ht2]; exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hiS⟩
          · rw [ht3]; exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨6, Finset.mem_univ _, rfl⟩, hp6_S⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hp_ne 0 i hi0.symm, hp_ne 0 6 (by decide)]),
          Finset.card_pair (hp_ne i 6 hi6)] at h1
        omega
      -- Every `u ∈ S` has `N(u) ⊆ L` (since `S` is independent!).
      have hS_nb_L : ∀ u ∈ S, G.neighborFinset u ⊆ L := by
        intro u hu v hv
        have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv
        by_contra hvNot
        have hu_lt : G.degree u < 7 := by
          have := (Finset.mem_sdiff.mp hu).2; by_contra h; exact this (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        have hv_lt : G.degree v < 7 := by
          by_contra h; exact hvNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        exact hInd u v hu_lt hv_lt huv
      -- Step 1: `15 ≤ ∑ u ∈ S, G.degree u` (since each of the 5 vertices in `L` has `deg_L ≤ 4`, so `deg_S ≥ 3`)!
      have hsumS_ge15 : 15 ≤ ∑ u ∈ S, G.degree u := by
        have hLS_eq : ∑ v ∈ L, (G.neighborFinset v ∩ S).card = ∑ u ∈ S, G.degree u := by
          have h1 : ∑ v ∈ L, (G.neighborFinset v ∩ S).card = ∑ v ∈ L, ∑ u ∈ S, if G.Adj v u then 1 else 0 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            have heq : G.neighborFinset v ∩ S = S.filter (fun u => G.Adj v u) := by
              ext u; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]; exact and_comm
            rw [heq, Finset.card_eq_sum_ones, Finset.sum_filter]
          have h2 : ∑ u ∈ S, G.degree u = ∑ u ∈ S, ∑ v ∈ L, if G.Adj v u then 1 else 0 := by
            refine Finset.sum_congr rfl fun u hu => ?_
            have heq : G.neighborFinset u = L.filter (fun v => G.Adj v u) := by
              ext v; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
              exact ⟨fun h => ⟨hS_nb_L u hu ((G.mem_neighborFinset u v).mpr h), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
            rw [← SimpleGraph.card_neighborFinset_eq_degree, heq, Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [h1, h2, Finset.sum_comm]
        rw [← hLS_eq]
        calc 15 = ∑ _v ∈ L, 3 := by simp [hL5]
          _ ≤ ∑ v ∈ L, (G.neighborFinset v ∩ S).card := Finset.sum_le_sum fun v hv => by
            have hdeg : 7 ≤ G.degree v := (Finset.mem_filter.mp hv).2
            have hLL : (G.neighborFinset v ∩ L).card ≤ 4 := by
              have hsub : G.neighborFinset v ∩ L ⊆ L.erase v := fun x hx =>
                Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hx).1)).symm,
                  (Finset.mem_inter.mp hx).2⟩
              have h1 := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem hv, hL5] at h1; exact h1
            have hsp : (G.neighborFinset v ∩ S).card + (G.neighborFinset v ∩ L).card = G.degree v := by
              have : G.neighborFinset v ∩ S = G.neighborFinset v \ L := by ext x; simp [S]
              rw [this, Finset.card_sdiff_add_card_inter, SimpleGraph.card_neighborFinset_eq_degree]
            omega
      -- Step 2: `G.degree (p 0) + G.degree (p 6) ≤ 6` (in fact `≤ 5`, since `N(p 0) ⊆ {p 1..p 5}` and `N(p 6) ⊆ {p 1..p 5}` cannot create a 7-cycle!).
      -- Actually, even simpler: `p 0 ∈ S` and `p 6 ∈ S`, and `N(p 0) ⊆ L = {p 1, p 2, p 3, p 4, p 5}`,
      -- so `deg(p 0) ≤ 5`, `deg(p 6) ≤ 5` — AND if `p 0 ~ p (i+1)` and `p i ~ p 6` (`i ∈ {1,2,3,4}`),
      -- we get a 7-cycle on `Pset`, which extends to `P_8` via any vertex `w ∉ Pset` (since `n ≥ 8` and `G.Connected`)!
      have hno_7cyc : ∀ i : Fin 5, ¬ (G.Adj (p 0) (p ⟨i.1 + 1, by omega⟩) ∧ G.Adj (p ⟨i.1, by omega⟩) (p 6)) := by
        intro i ⟨h0i, hi6⟩
        -- Build a 7-cycle `c : Fin 7 → Fin n` on `Pset`: `p i, p (i-1), ..., p 0, p (i+1), ..., p 6`!
        let c : Fin 7 → Fin n := fun j =>
          if hj : j.1 ≤ i.1 then p ⟨i.1 - j.1, by omega⟩
          else p j
        have hcinj : Function.Injective c := by
          intro a b hab
          by_cases ha : a.1 ≤ i.1 <;> by_cases hb : b.1 ≤ i.1
          · simp only [c, ha, hb, ↓reduceDIte] at hab
            have := hpinj hab; exact Fin.ext (by simp only [Fin.mk.injEq] at this; omega)
          · simp only [c, ha, hb, ↓reduceDIte] at hab
            have := hpinj hab; have := congr_arg Fin.val this; dsimp at this; omega
          · simp only [c, ha, hb, ↓reduceDIte] at hab
            have := hpinj hab; have := congr_arg Fin.val this; dsimp at this; omega
          · simp only [c, ha, hb, ↓reduceDIte] at hab
            exact hpinj hab
        have hcadj : ∀ j : Fin 7, G.Adj (c j) (c ⟨(j.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩) := by
          intro j
          fin_cases i <;> fin_cases j <;> simp only [c] <;> dsimp at h0i hi6 ⊢ <;>
            (first
              | exact h0i | exact h0i.symm | exact hi6 | exact hi6.symm
              | exact hpadj 0 | exact (hpadj 0).symm | exact hpadj 1 | exact (hpadj 1).symm
              | exact hpadj 2 | exact (hpadj 2).symm | exact hpadj 3 | exact (hpadj 3).symm
              | exact hpadj 4 | exact (hpadj 4).symm | exact hpadj 5)
        -- Since `n ≥ 8 > 7`, `Out` is nonempty, and `G` is connected, so some `w ∉ Pset` is adjacent to `c j0`!
        have hout_ne : Out.Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hPset_card]
          omega
        obtain ⟨w0, hw0⟩ := hout_ne
        obtain ⟨q⟩ := hconn w0 (p 0)
        have hfirst : ∀ {a b : Fin n} (walk : G.Walk a b), a ∉ Pset → b ∈ Pset →
            ∃ w ∉ Pset, ∃ z ∈ Pset, G.Adj w z := by
          intro a b walk
          induction walk with
          | nil => intro ha hb; exact absurd hb ha
          | @cons x y z hxy r ih =>
            intro hx hz
            by_cases hyP : y ∈ Pset
            · exact ⟨x, hx, y, hyP, hxy⟩
            · exact ih hyP hz
        rcases hfirst q (Finset.mem_sdiff.mp hw0).2 (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩) with ⟨w, hwP, z, hzP, hwz⟩
        -- `c` maps onto `Pset`!
        have hz_im : ∃ j0 : Fin 7, c j0 = z := by
          have him : Finset.univ.image c = Pset := by
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
              by_cases hj : j.1 ≤ i.1 <;> simp only [c, hj, ↓reduceDIte] <;>
                exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
            · rw [Finset.card_image_of_injective _ hcinj, Finset.card_univ, Fintype.card_fin, hPset_card]
          rw [← him] at hzP; rcases Finset.mem_image.mp hzP with ⟨j0, _, hj0⟩; exact ⟨j0, hj0⟩
        rcases hz_im with ⟨j0, rfl⟩
        apply hno7
        let g : Fin 8 → Fin n := fun t =>
          if ht : t.1 = 0 then w else c ⟨(j0.1 + t.1 - 1) % 7, Nat.mod_lt _ (by decide)⟩
        refine ⟨g, ?_, ?_⟩
        · intro a b hab
          by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
          · exact Fin.ext (by omega)
          · simp only [g, ha, hb, ↓reduceDIte] at hab
            exfalso; apply hwP; rw [hab]
            by_cases hj : (j0.1 + b.1 - 1) % 7 ≤ i.1 <;> simp only [c, hj, ↓reduceDIte] <;>
              exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
          · simp only [g, ha, hb, ↓reduceDIte] at hab
            exfalso; apply hwP; rw [← hab]
            by_cases hj : (j0.1 + a.1 - 1) % 7 ≤ i.1 <;> simp only [c, hj, ↓reduceDIte] <;>
              exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
          · simp only [g, ha, hb, ↓reduceDIte] at hab
            have := hcinj hab
            simp only [Fin.mk.injEq] at this
            exact Fin.ext (by omega)
        · intro t
          by_cases ht : t.1 = 0
          · simp only [g, Fin.val_castSucc, Fin.val_succ, ht, ↓reduceDIte, Nat.succ_ne_zero]
            have heq : (⟨(j0.1 + (0 + 1) - 1) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = j0 :=
              Fin.ext (by dsimp; omega)
            rw [heq]; exact hwz
          · simp only [g, Fin.val_castSucc, Fin.val_succ, ht, ↓reduceDIte, Nat.succ_ne_zero]
            have h1 := hcadj ⟨(j0.1 + t.1 - 1) % 7, Nat.mod_lt _ (by decide)⟩
            have heq : (⟨((j0.1 + t.1 - 1) % 7 + 1) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) =
                ⟨(j0.1 + (t.1 + 1) - 1) % 7, Nat.mod_lt _ (by decide)⟩ := Fin.ext (by dsimp; omega)
            rwa [heq] at h1
      have hdeg06_le6 : G.degree (p 0) + G.degree (p 6) ≤ 6 := by
        let A0 : Finset (Fin 6) := Finset.univ.filter fun j => G.Adj (p 0) (p ⟨j.1 + 1, by omega⟩)
        let A6 : Finset (Fin 6) := Finset.univ.filter fun j => G.Adj (p ⟨j.1, by omega⟩) (p 6)
        have hdisj : Disjoint A0 A6 := by
          rw [Finset.disjoint_left]; intro j hj0 hj6
          have h0 := (Finset.mem_filter.mp hj0).2
          have h6 := (Finset.mem_filter.mp hj6).2
          by_cases hj5 : j.1 < 5
          · exact hno_7cyc ⟨j.1, hj5⟩ ⟨h0, h6⟩
          · -- `j.1 = 5`: `G.Adj (p 0) (p 6)`, impossible since `p 0, p 6 ∈ S` and `S` is independent!
            have h06 : G.Adj (p 0) (p 6) := by
              have : (⟨j.1 + 1, by omega⟩ : Fin 7) = 6 := Fin.ext (by dsimp; omega)
              rwa [this] at h0
            exact (Finset.mem_sdiff.mp hp6_S).2 (hS_nb_L (p 0) hp0_S ((G.mem_neighborFinset _ _).mpr h06))
        have hA0_eq : A0.card = G.degree (p 0) := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun j _ => p ⟨j.1 + 1, by omega⟩) ?_ ?_ ?_
          · intro j hj; exact (G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hj).2
          · intro a _ b _ h; have := hpinj h; exact Fin.ext (by simp only [Fin.mk.injEq] at this; omega)
          · intro x hx
            have hxL : x ∈ L := hS_nb_L (p 0) hp0_S hx
            have hxP : x ∈ Pset := by
              by_contra hnot; exact hno_ext1_0 x hnot ((G.mem_neighborFinset _ _).mp hx).symm
            rw [Finset.mem_image] at hxP; rcases hxP with ⟨r, _, rfl⟩
            have hr0 : r.1 ≠ 0 := fun h0 => G.loopless.irrefl (p 0) (by
              have : r = 0 := Fin.ext h0; rw [this] at hx; exact (G.mem_neighborFinset _ _).mp hx)
            refine ⟨⟨r.1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · have : (⟨r.1 - 1 + 1, by omega⟩ : Fin 7) = r := Fin.ext (by dsimp; omega)
              rw [this]; exact (G.mem_neighborFinset _ _).mp hx
            · congr 1; exact Fin.ext (by dsimp; omega)
        have hA6_eq : A6.card = G.degree (p 6) := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun j _ => p ⟨j.1, by omega⟩) ?_ ?_ ?_
          · intro j hj; exact (G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hj).2.symm
          · intro a _ b _ h; have := hpinj h; exact Fin.ext (by simp only [Fin.mk.injEq] at this; omega)
          · intro x hx
            have hxP : x ∈ Pset := by
              by_contra hnot; exact hno_ext1_6 x hnot ((G.mem_neighborFinset _ _).mp hx).symm
            rw [Finset.mem_image] at hxP; rcases hxP with ⟨r, _, rfl⟩
            have hr6 : r.1 ≠ 6 := fun h6 => G.loopless.irrefl (p 6) (by
              have : r = 6 := Fin.ext h6; rw [this] at hx; exact (G.mem_neighborFinset _ _).mp hx)
            refine ⟨⟨r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            exact ((G.mem_neighborFinset _ _).mp hx).symm
        have hle := Finset.card_le_card (Finset.subset_univ (A0 ∪ A6))
        rw [Finset.card_union_of_disjoint hdisj, hA0_eq, hA6_eq, Finset.card_univ, Fintype.card_fin] at hle
        exact hle
      -- Step 3: For every `w ∈ S \ Pset`, `N(w) ⊆ {p 1..p 5}` has no two consecutive `p i, p (i+1)`!
      have hno_consec : ∀ w ∈ S \ Pset, ∀ i : Fin 4,
          ¬ (G.Adj w (p ⟨i.1 + 1, by omega⟩) ∧ G.Adj w (p ⟨i.1 + 2, by omega⟩)) := by
        intro w hw i ⟨h1, h2⟩
        have hwP : w ∉ Pset := (Finset.mem_sdiff.mp hw).2
        apply hno7
        let g : Fin 8 → Fin n := fun t =>
          if hlt : t.1 ≤ i.1 + 1 then p ⟨t.1, by omega⟩
          else if heq : t.1 = i.1 + 2 then w
          else p ⟨t.1 - 1, by omega⟩
        refine ⟨g, ?_, ?_⟩
        · intro a b hab
          by_cases ha1 : a.1 ≤ i.1 + 1
          · by_cases hb1 : b.1 ≤ i.1 + 1
            · simp only [g, ha1, hb1, ↓reduceDIte] at hab
              have := hpinj hab; exact Fin.ext (by simp only [Fin.mk.injEq] at this; omega)
            · by_cases hb2 : b.1 = i.1 + 2
              · simp only [g, ha1, hb1, ↓reduceDIte] at hab; simp only [hb2, ↓reduceDIte] at hab
                exact absurd hab.symm (hneP hwP _)
              · simp only [g, ha1, hb1, hb2, ↓reduceDIte] at hab
                have := hpinj hab; simp only [Fin.mk.injEq] at this; omega
          · by_cases ha2 : a.1 = i.1 + 2
            · by_cases hb1 : b.1 ≤ i.1 + 1
              · simp only [g, ha1, hb1, ↓reduceDIte] at hab; simp only [ha2, ↓reduceDIte] at hab
                exact absurd hab (hneP hwP _)
              · by_cases hb2 : b.1 = i.1 + 2
                · exact Fin.ext (by omega)
                · simp only [g, ha1, hb1, hb2, ↓reduceDIte] at hab; simp only [ha2, ↓reduceDIte] at hab
                  exact absurd hab (hneP hwP _)
            · by_cases hb1 : b.1 ≤ i.1 + 1
              · simp only [g, ha1, ha2, hb1, ↓reduceDIte] at hab
                have := hpinj hab; simp only [Fin.mk.injEq] at this; omega
              · by_cases hb2 : b.1 = i.1 + 2
                · simp only [g, ha1, ha2, hb1, ↓reduceDIte] at hab; simp only [hb2, ↓reduceDIte] at hab
                  exact absurd hab.symm (hneP hwP _)
                · simp only [g, ha1, ha2, hb1, hb2, ↓reduceDIte] at hab
                  have := hpinj hab; exact Fin.ext (by simp only [Fin.mk.injEq] at this; omega)
        · intro t
          fin_cases i <;> fin_cases t <;> simp only [g] <;> dsimp at h1 h2 ⊢ <;>
            (first
              | exact h1 | exact h1.symm | exact h2 | exact h2.symm
              | exact hpadj 0 | exact hpadj 1 | exact hpadj 2 | exact hpadj 3 | exact hpadj 4 | exact hpadj 5)
      have hw_bound : ∀ w ∈ S \ Pset, G.degree w + (if G.Adj w (p 2) then 1 else 0) ≤ 3 := by
        intro w hw
        have hwS : w ∈ S := (Finset.mem_sdiff.mp hw).1
        have hwP : w ∉ Pset := (Finset.mem_sdiff.mp hw).2
        have hsub : G.neighborFinset w ⊆ {p 1, p 2, p 3, p 4, p 5} := by
          intro x hx
          have hxL : x ∈ L := hS_nb_L w hwS hx
          have hxP : x ∈ Pset := by
            by_contra hnot
            have : x ∈ L \ Pset := Finset.mem_sdiff.mpr ⟨hxL, hnot⟩
            have h0 : (L \ Pset).card = 0 := by omega
            rw [Finset.card_eq_zero] at h0; rw [h0] at this; exact Finset.notMem_empty x this
          rw [Finset.mem_image] at hxP; rcases hxP with ⟨r, _, rfl⟩
          fin_cases r
          · exact absurd ((G.mem_neighborFinset _ _).mp hx) (hno_ext1_0 w hwP)
          · simp
          · simp
          · simp
          · simp
          · simp
          · exact absurd ((G.mem_neighborFinset _ _).mp hx) (hno_ext1_6 w hwP)
        have hc0 := hno_consec w hw 0
        have hc1 := hno_consec w hw 1
        have hc2 := hno_consec w hw 2
        have hc3 := hno_consec w hw 3
        have hdeg_eq : G.degree w =
            (if G.Adj w (p 1) then 1 else 0) + (if G.Adj w (p 2) then 1 else 0) +
            (if G.Adj w (p 3) then 1 else 0) + (if G.Adj w (p 4) then 1 else 0) +
            (if G.Adj w (p 5) then 1 else 0) := by
          have h1 : G.neighborFinset w = ({p 1, p 2, p 3, p 4, p 5} : Finset (Fin n)).filter (fun x => G.Adj w x) := by
            ext x; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
            exact ⟨fun h => ⟨hsub ((G.mem_neighborFinset _ _).mpr h), h⟩, fun h => h.2⟩
          rw [← SimpleGraph.card_neighborFinset_eq_degree, h1, Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [Finset.sum_insert (by simp [hp_ne 1 2 (by decide), hp_ne 1 3 (by decide), hp_ne 1 4 (by decide), hp_ne 1 5 (by decide)]),
            Finset.sum_insert (by simp [hp_ne 2 3 (by decide), hp_ne 2 4 (by decide), hp_ne 2 5 (by decide)]),
            Finset.sum_insert (by simp [hp_ne 3 4 (by decide), hp_ne 3 5 (by decide)]),
            Finset.sum_insert (by simp [hp_ne 4 5 (by decide)]),
            Finset.sum_singleton]
          ring
        rw [hdeg_eq]
        dsimp at hc0 hc1 hc2 hc3
        by_cases a1 : G.Adj w (p 1) <;> by_cases a2 : G.Adj w (p 2) <;>
          by_cases a3 : G.Adj w (p 3) <;> by_cases a4 : G.Adj w (p 4) <;>
          by_cases a5 : G.Adj w (p 5) <;>
          simp only [a1, a2, a3, a4, a5, ↓reduceIte] <;>
          (first
            | omega
            | exact absurd ⟨by assumption, by assumption⟩ hc0
            | exact absurd ⟨by assumption, by assumption⟩ hc1
            | exact absurd ⟨by assumption, by assumption⟩ hc2
            | exact absurd ⟨by assumption, by assumption⟩ hc3)
      -- `p 2 ∈ L` has `deg(p 2) ≥ 7`, so `p 2` has at least 1 neighbor in `S \ Pset`!
      have hp2_out : 1 ≤ ∑ w ∈ S \ Pset, if G.Adj w (p 2) then 1 else 0 := by
        have hp2_L : p 2 ∈ L := hP_in_L 2 (by decide) (by decide)
        have hp2_deg : 7 ≤ G.degree (p 2) := (Finset.mem_filter.mp hp2_L).2
        have hpos : 0 < (G.neighborFinset (p 2) \ Pset).card := by
          have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset (p 2)) Pset
          rw [SimpleGraph.card_neighborFinset_eq_degree] at hs
          have hinter : (G.neighborFinset (p 2) ∩ Pset).card ≤ 6 := by
            have hsub : G.neighborFinset (p 2) ∩ Pset ⊆ Pset.erase (p 2) := fun x hx =>
              Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hx).1)).symm,
                (Finset.mem_inter.mp hx).2⟩
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩), hPset_card] at h1
            exact h1
          omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        rcases Finset.mem_sdiff.mp hw with ⟨hnb, hwP⟩
        have hwS : w ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwL => by
          have : w ∈ L \ Pset := Finset.mem_sdiff.mpr ⟨hwL, hwP⟩
          have h0 : (L \ Pset).card = 0 := by omega
          rw [Finset.card_eq_zero] at h0; rw [h0] at this; exact Finset.notMem_empty w this⟩
        have hw_in : w ∈ S \ Pset := Finset.mem_sdiff.mpr ⟨hwS, hwP⟩
        have h1 : (if G.Adj w (p 2) then 1 else 0) = 1 := by simp [((G.mem_neighborFinset _ _).mp hnb).symm]
        rw [← Finset.add_sum_erase _ _ hw_in, h1]; omega
      have hsum_Sout_le8 : ∑ w ∈ S \ Pset, G.degree w ≤ 8 := by
        have h1 : (∑ w ∈ S \ Pset, G.degree w) + (∑ w ∈ S \ Pset, if G.Adj w (p 2) then 1 else 0) ≤ 3 * (S \ Pset).card := by
          rw [← Finset.sum_add_distrib]
          calc ∑ w ∈ S \ Pset, (G.degree w + if G.Adj w (p 2) then 1 else 0)
              ≤ ∑ _w ∈ S \ Pset, 3 := Finset.sum_le_sum hw_bound
            _ = 3 * (S \ Pset).card := by simp [mul_comm]
        omega
      -- Finally, `S = (S \ Pset) ∪ {p 0, p 6}` (disjoint!), so `∑_{u ∈ S} deg u ≤ 8 + 6 = 14 < 15`!
      have hS_eq : S = (S \ Pset) ∪ {p 0, p 6} := by
        ext u
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hu
          by_cases huP : u ∈ Pset
          · right
            rw [Finset.mem_image] at huP; rcases huP with ⟨r, _, rfl⟩
            by_cases hr0 : r = 0
            · left; rw [hr0]
            · by_cases hr6 : r = 6
              · right; rw [hr6]
              · exact absurd (hP_in_L r hr0 hr6) (Finset.mem_sdiff.mp hu).2
          · left; exact ⟨hu, huP⟩
        · rintro (⟨hu, _⟩ | rfl | rfl)
          · exact hu
          · exact hp0_S
          · exact hp6_S
      have hdisj_S : Disjoint (S \ Pset) {p 0, p 6} := by
        rw [Finset.disjoint_left]; intro u hu1 hu2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu2
        rcases hu2 with rfl | rfl
        · exact (Finset.mem_sdiff.mp hu1).2 (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
        · exact (Finset.mem_sdiff.mp hu1).2 (Finset.mem_image.mpr ⟨6, Finset.mem_univ _, rfl⟩)
      have hsumS_le14 : ∑ u ∈ S, G.degree u ≤ 14 := by
        rw [hS_eq, Finset.sum_union hdisj_S, Finset.sum_pair (hp_ne 0 6 (by decide))]
        omega
      omega

/-- **Universal Path Theorem for `k = 7` (`P_8`):** Works on ANY graph `G` with `1 ≤ n`, `n ≤ 2 * |L|`,
    returning a 7-path inside `trimSS 7 G` (so `S` is independent!). -/
theorem lks_path_7_trimSS {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => 7 ≤ G.degree v).card) :
    HasPath (trimSS 7 G) 7 := by
  classical
  let G' := trimSS 7 G
  let L' : Finset (Fin n) := Finset.univ.filter fun v : Fin n => 7 ≤ G'.degree v
  have hS' : n ≤ 2 * L'.card := trimSS_half_high 7 G hS
  have hsum_univ :
      ∑ c : G'.ConnectedComponent,
        (Finset.univ.filter fun v : Fin n => G'.connectedComponentMk v = c).card = n := by
    have h1 := Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ G'.connectedComponentMk
    simpa [Finset.card_univ, Fintype.card_fin] using h1
  have hsum_L :
      ∑ c : G'.ConnectedComponent,
        (L'.filter fun v : Fin n => G'.connectedComponentMk v = c).card = L'.card := by
    have h1 := Finset.sum_card_fiberwise_eq_card_filter L' Finset.univ G'.connectedComponentMk
    simpa using h1
  have hex_c : ∃ c : G'.ConnectedComponent,
      (Finset.univ.filter fun v : Fin n => G'.connectedComponentMk v = c).card ≤
        2 * (L'.filter fun v : Fin n => G'.connectedComponentMk v = c).card := by
    by_contra hno
    push Not at hno
    have hlt_sum :
        ∑ c : G'.ConnectedComponent,
          2 * (L'.filter fun v : Fin n => G'.connectedComponentMk v = c).card <
        ∑ c : G'.ConnectedComponent,
          (Finset.univ.filter fun v : Fin n => G'.connectedComponentMk v = c).card := by
      have : Nonempty G'.ConnectedComponent := ⟨G'.connectedComponentMk ⟨0, hn⟩⟩
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ => hno c
    rw [← Finset.mul_sum, hsum_L, hsum_univ] at hlt_sum
    omega
  rcases hex_c with ⟨c₀, hc₀⟩
  let m : ℕ := Fintype.card c₀.supp
  let e : c₀.supp ≃ Fin m := Fintype.equivFin c₀.supp
  let Gc : SimpleGraph (Fin m) := c₀.toSimpleGraph.comap e.symm
  have hm1 : 1 ≤ m := by
    obtain ⟨v₀, hv₀⟩ := c₀.nonempty_supp
    exact Fintype.card_pos_iff.mpr ⟨⟨v₀, hv₀⟩⟩
  have hm_ne : Nonempty (Fin m) := ⟨⟨0, hm1⟩⟩
  have hconn_c : Gc.Connected := by
    refine Connected.mk fun x y => ?_
    have hreach := c₀.connected_toSimpleGraph (e.symm x) (e.symm y)
    let hhom : c₀.toSimpleGraph →g Gc :=
      ⟨e, fun {u v} h => by simpa [Gc, Equiv.symm_apply_apply] using h⟩
    have hmapped := hreach.map hhom
    dsimp only [hhom] at hmapped
    change Gc.Reachable (e (e.symm x)) (e (e.symm y)) at hmapped
    rwa [e.apply_symm_apply, e.apply_symm_apply] at hmapped
  have hdeg_supp : ∀ v : c₀.supp, c₀.toSimpleGraph.degree v = G'.degree v.1 := by
    intro v
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw; rw [mem_neighborFinset] at hw ⊢; exact hw
    · intro a _ b _ hab; exact Subtype.ext hab
    · intro w hw
      rw [mem_neighborFinset] at hw
      have hwc : w ∈ c₀.supp := by
        rw [ConnectedComponent.mem_supp_iff]
        have hvc : G'.connectedComponentMk v.1 = c₀ := (ConnectedComponent.mem_supp_iff _ _).mp v.2
        rw [← hvc]; exact (ConnectedComponent.sound hw.reachable).symm
      exact ⟨⟨w, hwc⟩, (mem_neighborFinset _ _ _).mpr hw, rfl⟩
  have hdeg_c : ∀ u : Fin m, Gc.degree u = G'.degree (e.symm u).1 := by
    intro u
    have h1 : Gc.degree u = c₀.toSimpleGraph.degree (e.symm u) := by
      refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
      · intro w hw; rw [mem_neighborFinset] at hw ⊢; exact hw
      · intro a _ b _ hab; exact e.symm.injective hab
      · intro w hw
        rw [mem_neighborFinset] at hw
        refine ⟨e w, ?_, e.symm_apply_apply w⟩
        rw [mem_neighborFinset]
        simpa [Gc, Equiv.symm_apply_apply] using hw
    rw [h1, hdeg_supp]
  have hm_card : m = (Finset.univ.filter fun v : Fin n => G'.connectedComponentMk v = c₀).card := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr
      ⟨fun v => ⟨v.1, (ConnectedComponent.mem_supp_iff _ _).mp v.2⟩,
        fun v => ⟨v.1, (ConnectedComponent.mem_supp_iff _ _).mpr v.2⟩,
        fun _ => rfl, fun _ => rfl⟩
  have hLc_card :
      (Finset.univ.filter fun u : Fin m => 7 ≤ Gc.degree u).card =
        (L'.filter fun v : Fin n => G'.connectedComponentMk v = c₀).card := by
    refine Finset.card_bij (fun u _ => (e.symm u).1) ?_ ?_ ?_
    · intro u hu
      have hku : 7 ≤ G'.degree (e.symm u).1 := by rw [← hdeg_c]; exact (Finset.mem_filter.mp hu).2
      have hcu : G'.connectedComponentMk (e.symm u).1 = c₀ :=
        (ConnectedComponent.mem_supp_iff _ _).mp (e.symm u).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hku⟩, hcu⟩
    · intro a _ b _ hab; exact e.symm.injective (Subtype.ext hab)
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvL, hvc⟩
      have hv_deg : 7 ≤ G'.degree v := (Finset.mem_filter.mp hvL).2
      have hv_supp : v ∈ c₀.supp := (ConnectedComponent.mem_supp_iff _ _).mpr hvc
      refine ⟨e ⟨v, hv_supp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      rw [hdeg_c, e.symm_apply_apply]; exact hv_deg
  have hSc : m ≤ 2 * (Finset.univ.filter fun u : Fin m => 7 ≤ Gc.degree u).card := by
    calc m = (Finset.univ.filter fun v : Fin n => G'.connectedComponentMk v = c₀).card := hm_card
      _ ≤ 2 * (L'.filter fun v : Fin n => G'.connectedComponentMk v = c₀).card := hc₀
      _ = 2 * (Finset.univ.filter fun u : Fin m => 7 ≤ Gc.degree u).card := by rw [hLc_card]
  have hInd_c : ∀ u v : Fin m, Gc.degree u < 7 → Gc.degree v < 7 → ¬ Gc.Adj u v := by
    intro u v hu hv hadj
    rw [hdeg_c] at hu hv
    exact trimSS_S_indep 7 G hu hv hadj
  have hPc := lks_path_7_indep hm1 Gc hconn_c hInd_c hSc
  rcases hPc with ⟨f, hfinj, hfadj⟩
  exact ⟨fun i => (e.symm (f i)).1,
    fun a b hab => hfinj (e.symm.injective (Subtype.ext hab)),
    fun i => hfadj i⟩

/-! ### Part 6: Master Pillar 2 Theorem (`diameter > 5` for `4 ≤ k ≤ 7`, `2 * k < n`) -/

/-- **Pillar 2 Master Theorem:** For `4 ≤ k ≤ 7`, `2 * k < n`, `G.Connected`, `n ≤ 2 * |L|`,
    every tree `T` on `k + 1` vertices with diameter `> 5` embeds as a subgraph of `G`! -/
theorem lks_diam_gt_5 {n k : ℕ} (hk4 : 4 ≤ k) (hk7 : k ≤ 7) (hn : 2 * k < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (_hconn : G.Connected)
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree)
    (hgt5 : ¬ ∀ u v : Fin (k + 1), T.dist u v ≤ 5) :
    Nonempty (T.Copy G) := by
  rcases tree_diam_trichotomy_le_7 hk4 hk7 T hT with hle5 | ⟨e, he⟩ | ⟨hk_eq, e, j, he⟩
  · exact absurd hle5 hgt5
  · -- `T` is a path `P_{k+1}` (`k = 6` or `k = 7`)!
    have hk67 : k = 6 ∨ k = 7 := by
      by_contra hnot
      have hk5 : k ≤ 5 := by omega
      apply hgt5
      intro u v
      obtain ⟨p0, hp0⟩ := (hT.connected u v).exists_walk_length_eq_dist
      let p := p0.bypass
      have hlen : T.dist u v ≤ p.length := T.dist_le p
      have hcard : p.length + 1 ≤ k + 1 := by
        have h1 : p.support.toFinset.card ≤ (Finset.univ : Finset (Fin (k + 1))).card :=
          Finset.card_le_card (Finset.subset_univ _)
        rw [List.toFinset_card_of_nodup p0.bypass_isPath.support_nodup, Walk.length_support,
          Finset.card_univ, Fintype.card_fin] at h1
        exact h1
      omega
    have hP : HasPath G k := by
      rcases hk67 with rfl | rfl
      · exact lks_path_6 (by omega) G hS
      · rcases lks_path_7_trimSS (by omega) G hS with ⟨f, hfinj, hfadj⟩
        exact ⟨f, hfinj, fun i => trimSS_le 7 G (hfadj i)⟩
    rcases hP with ⟨f, hfinj, hfadj⟩
    refine ⟨⟨⟨fun x => f (e.symm x), ?_⟩, hfinj.comp e.symm.injective⟩⟩
    intro u v huv
    have huv' : T.Adj (e (e.symm u)) (e (e.symm v)) := by simpa using huv
    rcases he (e.symm u) (e.symm v) huv' with h1 | h2
    · have hi : (e.symm u).1 < k := by omega
      have hstep := hfadj ⟨(e.symm u).1, hi⟩
      have ha : (⟨(e.symm u).1, hi⟩ : Fin k).castSucc = e.symm u := Fin.ext rfl
      have hb : (⟨(e.symm u).1, hi⟩ : Fin k).succ = e.symm v := Fin.ext (by simp [Fin.succ, h1])
      rwa [ha, hb] at hstep
    · have hi : (e.symm v).1 < k := by omega
      have hstep := hfadj ⟨(e.symm v).1, hi⟩
      have ha : (⟨(e.symm v).1, hi⟩ : Fin k).castSucc = e.symm v := Fin.ext rfl
      have hb : (⟨(e.symm v).1, hi⟩ : Fin k).succ = e.symm u := Fin.ext (by simp [Fin.succ, h2])
      rw [ha, hb] at hstep; exact hstep.symm
  · -- `k = 7` and `T` is `P_7` plus 1 pendant leaf at `j < 7`!
    subst hk_eq
    have hP' : HasPath (trimSS 7 G) 7 := lks_path_7_trimSS (by omega) G hS
    rcases embed_pendant_of_path (trimSS 7 G) (fun _ _ => trimSS_S_indep 7 G) hP' j with ⟨g, hginj, hgpath, hgleaf⟩
    refine ⟨⟨⟨fun x => g (e.symm x), ?_⟩, hginj.comp e.symm.injective⟩⟩
    intro u v huv
    have huv' : T.Adj (e (e.symm u)) (e (e.symm v)) := by simpa using huv
    rcases he (e.symm u) (e.symm v) huv' with ⟨hu7, hv7, h1 | h2⟩ | ⟨huj, hv7⟩ | ⟨hu7, hvj⟩
    · have hi : (e.symm u).1 < 6 := by omega
      have hstep := trimSS_le 7 G (hgpath ⟨(e.symm u).1, hi⟩)
      have ha : (⟨(e.symm u).1, by omega⟩ : Fin 8) = e.symm u := Fin.ext rfl
      have hb : (⟨(e.symm u).1 + 1, by omega⟩ : Fin 8) = e.symm v := Fin.ext (by dsimp; omega)
      rwa [ha, hb] at hstep
    · have hi : (e.symm v).1 < 6 := by omega
      have hstep := trimSS_le 7 G (hgpath ⟨(e.symm v).1, hi⟩)
      have ha : (⟨(e.symm v).1, by omega⟩ : Fin 8) = e.symm v := Fin.ext rfl
      have hb : (⟨(e.symm v).1 + 1, by omega⟩ : Fin 8) = e.symm u := Fin.ext (by dsimp; omega)
      rw [ha, hb] at hstep; exact hstep.symm
    · have hstep := trimSS_le 7 G hgleaf
      have ha : (⟨j.1, by omega⟩ : Fin 8) = e.symm u := Fin.ext (by dsimp; omega)
      have hb : (⟨7, by omega⟩ : Fin 8) = e.symm v := Fin.ext (by dsimp; omega)
      rwa [ha, hb] at hstep
    · have hstep := trimSS_le 7 G hgleaf
      have ha : (⟨j.1, by omega⟩ : Fin 8) = e.symm v := Fin.ext (by dsimp; omega)
      have hb : (⟨7, by omega⟩ : Fin 8) = e.symm u := Fin.ext (by dsimp; omega)
      rw [ha, hb] at hstep; exact hstep.symm

end OMA.LKSDiam67


theorem OMA.solution : OMA.R_aist_loebl_komlos_sos_conjecture_R1.H2 := by
  intro n k hk4 hk7 hn G _ hconn hS T hT
  by_cases hdiam : ∀ u v : Fin (k + 1), T.dist u v ≤ 5
  · exact LKS_Diam5.lks_diam_le_5 (by omega) (by omega) G hS T hT hdiam
  · exact OMA.LKSDiam67.lks_diam_gt_5 hk4 hk7 hn G hconn hS T hT hdiam
