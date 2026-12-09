import OMAStatements.S_mo_338642
import Mathlib

open SimpleGraph Finset
open scoped Classical

namespace OMA.P_mo_338642

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/46a8ec253e07c0e5272ef27311b2b7180b4480b3/proofs/arxiv-2409.20478.lean#L26-L34 (via LTS Wiki)
private lemma tree_unique_path_length {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) : p.length = G.dist u v := by
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist u v
  have hqp : q.bypass.IsPath := q.bypass_isPath
  have heq : p = q.bypass := (hT.existsUnique_path u v).unique hp hqp
  have hle1 : G.dist u v ≤ q.bypass.length := SimpleGraph.dist_le q.bypass
  have hle2 : q.bypass.length ≤ q.length := q.length_bypass_le_length
  rw [heq]
  omega

private lemma iso_dist_eq {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    (γ : G ≃g G) (x y : V) : G.dist (γ x) (γ y) = G.dist x y := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist x y
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist (γ x) (γ y)
  have h1 : G.dist (γ x) (γ y) ≤ (p.map γ.toHom).length := SimpleGraph.dist_le (p.map γ.toHom)
  have h2 : G.dist (γ.symm (γ x)) (γ.symm (γ y)) ≤ (q.map γ.symm.toHom).length :=
    SimpleGraph.dist_le (q.map γ.symm.toHom)
  simp only [Walk.length_map, RelIso.symm_apply_apply] at h1 h2
  omega

private noncomputable def branch {V : Type*} [Fintype V] (G : SimpleGraph V) (u w : V) : Finset V :=
  Finset.univ.filter (fun x => G.dist x w < G.dist x u)

private lemma notMem_branch_root {V : Type*} [Fintype V] {G : SimpleGraph V}
    (u w : V) : u ∉ branch G u w := by
  simp [branch]

private lemma branch_card_map {V : Type*} [Fintype V] {G : SimpleGraph V} (hT : G.IsTree)
    (γ : G ≃g G) {u w : V} (hu : γ u = u) :
    (branch G u w).card = (branch G u (γ w)).card := by
  apply Finset.card_bij (fun x _ => γ x)
  · intro x hx
    simp only [branch, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [iso_dist_eq hT γ x w, ← hu, iso_dist_eq hT γ x u]
    exact hx
  · intro x _ y _ hxy
    exact γ.injective hxy
  · intro y hy
    refine ⟨γ.symm y, ?_, γ.apply_symm_apply y⟩
    simp only [branch, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have h1 : G.dist (γ.symm y) w = G.dist y (γ w) := by
      rw [← iso_dist_eq hT γ (γ.symm y) w, γ.apply_symm_apply]
    have h2 : G.dist (γ.symm y) u = G.dist y u := by
      rw [← iso_dist_eq hT γ (γ.symm y) u, γ.apply_symm_apply, hu]
    rw [h1, h2]
    exact hy

private lemma cons_path_of_mem_branch {V : Type*} [Fintype V] {G : SimpleGraph V} (hT : G.IsTree)
    {u w x : V} (h : G.Adj u w) (hx : x ∈ branch G u w) :
    ∃ q : G.Walk w x, (Walk.cons h q).IsPath := by
  simp only [branch, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨q₀, hq₀⟩ := hT.connected.exists_walk_length_eq_dist w x
  let q := q₀.bypass
  have hqp : q.IsPath := q₀.bypass_isPath
  have hqlen : q.length = G.dist w x := tree_unique_path_length hT q hqp
  have hu : u ∉ q.support := by
    intro hmem
    have hle : G.dist u x ≤ (q.dropUntil u hmem).length := SimpleGraph.dist_le _
    have hsum : (q.takeUntil u hmem).length + (q.dropUntil u hmem).length = q.length := by
      rw [← Walk.length_append, q.take_spec hmem]
    have hcomm1 : G.dist x w = G.dist w x := SimpleGraph.dist_comm
    have hcomm2 : G.dist x u = G.dist u x := SimpleGraph.dist_comm
    omega
  refine ⟨q, ?_⟩
  rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
  exact ⟨hu, hqp.support_nodup⟩

private lemma branch_subset_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V} (hT : G.IsTree)
    {u w w' v z : V} (huw : G.Adj u w) (huw' : G.Adj u w') (hvz : G.Adj v z)
    (hne : w' ≠ w) (hv : v ∈ branch G u w) (hu : u ∈ branch G v z) :
    branch G u w' ⊆ branch G v z := by
  intro x hx
  obtain ⟨q_zu, hp_vu⟩ := cons_path_of_mem_branch hT hvz hu
  obtain ⟨p_wv, hp_uv⟩ := cons_path_of_mem_branch hT huw hv
  obtain ⟨p_w'x, hp_ux⟩ := cons_path_of_mem_branch hT huw' hx
  have hp_uv' := hp_uv
  rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons] at hp_uv'
  have hp_ux' := hp_ux
  rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons] at hp_ux'
  have hrev : (Walk.cons hvz q_zu).reverse = Walk.cons huw p_wv :=
    (hT.existsUnique_path u v).unique hp_vu.reverse hp_uv
  have hdisj : ∀ y, y ∈ (Walk.cons hvz q_zu).support → y ∈ (Walk.cons huw' p_w'x).support → y = u := by
    intro y hy1 hy2
    by_contra hyu
    have hy1' : y ∈ (Walk.cons huw p_wv).support := by
      rw [← hrev, Walk.support_reverse]
      exact List.mem_reverse.mpr hy1
    have hy_wv : y ∈ p_wv.support := by
      simp only [Walk.support_cons, List.mem_cons] at hy1'
      exact hy1'.resolve_left hyu
    have hy_w'x : y ∈ p_w'x.support := by
      simp only [Walk.support_cons, List.mem_cons] at hy2
      exact hy2.resolve_left hyu
    have h1_path : (Walk.cons huw (p_wv.takeUntil y hy_wv)).IsPath := by
      rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
      refine ⟨?_, (hp_uv.of_cons.takeUntil hy_wv).support_nodup⟩
      intro hmem
      have hmem' : u ∈ p_wv.support := by
        rw [← p_wv.take_spec hy_wv, Walk.support_append]
        exact List.mem_append_left _ hmem
      exact hp_uv'.1 hmem'
    have h2_path : (Walk.cons huw' (p_w'x.takeUntil y hy_w'x)).IsPath := by
      rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
      refine ⟨?_, (hp_ux.of_cons.takeUntil hy_w'x).support_nodup⟩
      intro hmem
      have hmem' : u ∈ p_w'x.support := by
        rw [← p_w'x.take_spec hy_w'x, Walk.support_append]
        exact List.mem_append_left _ hmem
      exact hp_ux'.1 hmem'
    have heq : Walk.cons huw (p_wv.takeUntil y hy_wv) = Walk.cons huw' (p_w'x.takeUntil y hy_w'x) :=
      (hT.existsUnique_path u y).unique h1_path h2_path
    have hw_eq : w = w' := by
      simpa using congrArg (fun q : G.Walk u y => q.getVert 1) heq
    exact hne hw_eq.symm
  have hp_vx : ((Walk.cons hvz q_zu).append (Walk.cons huw' p_w'x)).IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    have htail : (Walk.cons huw' p_w'x).support.tail = p_w'x.support := by simp
    rw [htail]
    refine List.Nodup.append hp_vu.support_nodup hp_ux'.2 ?_
    intro y hy1 hy2
    have hy2' : y ∈ (Walk.cons huw' p_w'x).support := by
      simp only [Walk.support_cons, List.mem_cons]
      exact Or.inr hy2
    have hyu := hdisj y hy1 hy2'
    subst hyu
    exact hp_ux'.1 hy2
  have hlen_vx : ((Walk.cons hvz q_zu).append (Walk.cons huw' p_w'x)).length = G.dist v x :=
    tree_unique_path_length hT _ hp_vx
  have happ : (Walk.cons hvz q_zu).append (Walk.cons huw' p_w'x) =
      Walk.cons hvz (q_zu.append (Walk.cons huw' p_w'x)) := rfl
  have hp_zx : (q_zu.append (Walk.cons huw' p_w'x)).IsPath := by
    rw [happ] at hp_vx
    exact hp_vx.of_cons
  have hlen_zx : (q_zu.append (Walk.cons huw' p_w'x)).length = G.dist z x :=
    tree_unique_path_length hT _ hp_zx
  simp only [branch, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcomm1 : G.dist x z = G.dist z x := SimpleGraph.dist_comm
  have hcomm2 : G.dist x v = G.dist v x := SimpleGraph.dist_comm
  rw [hcomm1, hcomm2, ← hlen_zx, ← hlen_vx, happ, Walk.length_cons]
  omega

private lemma branch_card_lt {V : Type} [Fintype V] {G : SimpleGraph V} (hT : G.IsTree)
    (Γ : Subgroup (G ≃g G)) {u w v z : V}
    (hpu : OMA.S_mo_338642.IsPivot G Γ u)
    (huw : G.Adj u w) (hvz : G.Adj v z)
    (hv : v ∈ branch G u w) (hu : u ∈ branch G v z) :
    (branch G u w).card < (branch G v z).card := by
  obtain ⟨γ, _, hγu, hγw⟩ := hpu w huw
  have huw' : G.Adj u (γ w) := by
    rw [← hγu]
    exact γ.map_rel_iff.mpr huw
  have hsub : branch G u (γ w) ⊆ branch G v z :=
    branch_subset_of_adj hT huw huw' hvz hγw hv hu
  have hssub : branch G u (γ w) ⊂ branch G v z :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => by
      have : u ∈ branch G u (γ w) := h ▸ hu
      exact notMem_branch_root u (γ w) this⟩
  rw [branch_card_map hT γ hγu]
  exact Finset.card_lt_card hssub

end OMA.P_mo_338642

theorem OMA.solution : type_of% @OMA.S_mo_338642.main := by
  intro V _ G hT Γ u v hpu hpv
  by_contra huv
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist u v
  let p' := p.bypass
  have hp' : p'.IsPath := p.bypass_isPath
  cases hcases : p' with
  | nil => exact huv rfl
  | @cons _ w _ huw p_wv =>
    have hp'_len : (Walk.cons huw p_wv).length = G.dist u v :=
      OMA.P_mo_338642.tree_unique_path_length hT _ (hcases ▸ hp')
    have hv_mem : v ∈ OMA.P_mo_338642.branch G u w := by
      have hp_wv_path : p_wv.IsPath := (hcases ▸ hp').of_cons
      have hlen_wv : p_wv.length = G.dist w v :=
        OMA.P_mo_338642.tree_unique_path_length hT p_wv hp_wv_path
      simp only [OMA.P_mo_338642.branch, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcomm1 : G.dist v w = G.dist w v := SimpleGraph.dist_comm
      have hcomm2 : G.dist v u = G.dist u v := SimpleGraph.dist_comm
      rw [hcomm1, hcomm2, ← hlen_wv, ← hp'_len, Walk.length_cons]
      omega
    have hrev_path : (Walk.cons huw p_wv).reverse.IsPath := (hcases ▸ hp').reverse
    cases hrev_cases : (Walk.cons huw p_wv).reverse with
    | nil => exact huv rfl
    | @cons _ z _ hvz q_zu =>
      have hrev_len : (Walk.cons hvz q_zu).length = G.dist v u :=
        OMA.P_mo_338642.tree_unique_path_length hT _ (hrev_cases ▸ hrev_path)
      have hu_mem : u ∈ OMA.P_mo_338642.branch G v z := by
        have hq_zu_path : q_zu.IsPath := (hrev_cases ▸ hrev_path).of_cons
        have hlen_zu : q_zu.length = G.dist z u :=
          OMA.P_mo_338642.tree_unique_path_length hT q_zu hq_zu_path
        simp only [OMA.P_mo_338642.branch, Finset.mem_filter, Finset.mem_univ, true_and]
        have hcomm1 : G.dist u z = G.dist z u := SimpleGraph.dist_comm
        have hcomm2 : G.dist u v = G.dist v u := SimpleGraph.dist_comm
        rw [hcomm1, hcomm2, ← hlen_zu, ← hrev_len, Walk.length_cons]
        omega
      have hlt1 := OMA.P_mo_338642.branch_card_lt hT Γ hpu huw hvz hv_mem hu_mem
      have hlt2 := OMA.P_mo_338642.branch_card_lt hT Γ hpv hvz huw hu_mem hv_mem
      omega
