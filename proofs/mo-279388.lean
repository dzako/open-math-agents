import OMAStatements.S_mo_279388
import Mathlib

namespace OMA.MO279388

open SimpleGraph

variable {V : Type} {T : SimpleGraph V} [DecidableEq V]

theorem path_len (hT : T.IsTree) {u v : V} (p : T.Walk u v) (hp : p.IsPath) :
    p.length = T.dist u v := by
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist u v
  have hqp : q.IsPath := q.isPath_of_length_eq_dist hq
  have h1 : (⟨p, hp⟩ : T.Path u v) = ⟨q, hqp⟩ := (hT.isAcyclic.subsingleton_path _ _).elim _ _
  have h2 : p = q := congrArg Subtype.val h1
  rw [h2, hq]

theorem split_dist (hT : T.IsTree) {u x m : V} (p : T.Walk u x) (hp : p.IsPath)
    (hm : m ∈ p.support) : T.dist u x = T.dist u m + T.dist m x := by
  rw [← path_len hT p hp, ← path_len hT _ (hp.takeUntil hm),
    ← path_len hT _ (hp.dropUntil hm)]
  conv_lhs => rw [← p.take_spec hm]
  exact Walk.length_append _ _

theorem key (hT : T.IsTree) {w1 w2 m : V} (P : T.Walk w1 w2) (hP : P.IsPath)
    (hm : m ∈ P.support) (h1 : m ≠ w1) (h2 : m ≠ w2) (x : V) :
    T.dist m x < max (T.dist w1 x) (T.dist w2 x) := by
  obtain ⟨r1⟩ := hT.connected.preconnected w1 x
  obtain ⟨r2⟩ := hT.connected.preconnected x w2
  have hq : (⟨P, hP⟩ : T.Path w1 w2) =
      ⟨(r1.bypass.append r2.bypass).bypass, Walk.bypass_isPath _⟩ :=
    (hT.isAcyclic.subsingleton_path _ _).elim _ _
  have hPeq : P = (r1.bypass.append r2.bypass).bypass := congrArg Subtype.val hq
  have hm' : m ∈ (r1.bypass.append r2.bypass).support := by
    rw [hPeq] at hm
    exact Walk.support_bypass_subset_support _ hm
  rw [Walk.mem_support_append_iff] at hm'
  rcases hm' with hm' | hm'
  · have e := split_dist hT r1.bypass (Walk.bypass_isPath _) hm'
    have hpos := hT.connected.pos_dist_of_ne h1.symm
    apply lt_max_of_lt_left
    omega
  · have e := split_dist hT r2.bypass (Walk.bypass_isPath _) hm'
    have hpos := hT.connected.pos_dist_of_ne h2
    apply lt_max_of_lt_right
    rw [dist_comm (u := m), dist_comm (u := w2)]
    omega

theorem interior (hT : T.IsTree) {u v : V} (h : 2 ≤ T.dist u v) :
    ∃ m, m ≠ u ∧ m ≠ v ∧ ∃ P : T.Walk u v, P.IsPath ∧ m ∈ P.support := by
  obtain ⟨P, hP⟩ := hT.connected.exists_walk_length_eq_dist u v
  have hpath := P.isPath_of_length_eq_dist hP
  cases P with
  | nil => simp [SimpleGraph.dist_self] at h
  | @cons _ m _ ha P' =>
    refine ⟨m, ha.ne.symm, ?_, _, hpath, by simp⟩
    rintro rfl
    have := T.dist_le ha.toWalk
    simp at this
    omega

theorem finite_FA (H : Type) [Group H] [Fintype H] : OMA.S_mo_279388.HasFA H := by
  classical
  intro V T inst hT hadj hinv
  obtain ⟨v0⟩ := hT.connected.nonempty
  have hd : ∀ (g : H) (u w : V), T.dist (g • u) (g • w) ≤ T.dist u w := by
    intro g u w
    obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist u w
    let f : T →g T := ⟨fun y => g • y, fun h => hadj g _ _ h⟩
    calc T.dist (g • u) (g • w) ≤ (p.map f).length := dist_le _
      _ = T.dist u w := by rw [Walk.length_map, hp]
  let F : V → ℕ := fun w => Finset.univ.sup (fun h : H => T.dist w (h • v0))
  have hF : ∀ (g : H) (u : V), F (g • u) ≤ F u := by
    intro g u
    apply Finset.sup_le
    intro h _
    have : T.dist (g • u) (h • v0) = T.dist (g • u) (g • ((g⁻¹ * h) • v0)) := by
      rw [smul_smul, mul_inv_cancel_left]
    rw [this]
    exact (hd g _ _).trans (Finset.le_sup (f := fun h : H => T.dist u (h • v0))
      (Finset.mem_univ _))
  have hex : ∃ n, ∃ w, F w = n := ⟨_, v0, rfl⟩
  obtain ⟨w, hw0⟩ := Nat.find_spec hex
  have hw : ∀ u, F w ≤ F u := by
    intro u
    rw [hw0]
    exact Nat.find_min' hex ⟨u, rfl⟩
  have hFg : ∀ g : H, F (g • w) = F w := fun g => le_antisymm (hF g w) (hw _)
  have hclose : ∀ g : H, T.dist w (g • w) ≤ 1 := by
    intro g
    by_contra hcon
    push Not at hcon
    obtain ⟨m, hm1, hm2, P, hP, hmP⟩ := interior hT (u := w) (v := g • w) (by omega)
    obtain ⟨h, -, hh⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset H) Finset.univ_nonempty
      (fun h : H => T.dist m (h • v0))
    have h1 := key hT P hP hmP hm1 hm2 (h • v0)
    have h2 : T.dist w (h • v0) ≤ F w :=
      Finset.le_sup (f := fun h : H => T.dist w (h • v0)) (Finset.mem_univ _)
    have h3 : T.dist (g • w) (h • v0) ≤ F (g • w) :=
      Finset.le_sup (f := fun h : H => T.dist (g • w) (h • v0)) (Finset.mem_univ _)
    have h4 : F m = T.dist m (h • v0) := hh
    have h5 := hw m
    rw [hFg] at h3
    have : max (T.dist w (h • v0)) (T.dist (g • w) (h • v0)) ≤ F w := max_le h2 h3
    omega
  refine ⟨w, fun g => ?_⟩
  by_contra hne
  have hne' : w ≠ g • w := fun e => hne e.symm
  have hadj1 : T.Adj w (g • w) := by
    have hpos := hT.connected.pos_dist_of_ne hne'
    have : T.dist w (g • w) = 1 := le_antisymm (hclose g) hpos
    exact (dist_eq_one_iff_adj).mp this
  have hgg : g • (g • w) ≠ g • w := by
    intro e
    exact hne (smul_left_cancel g e)
  by_cases hback : g • (g • w) = w
  · exact hinv g w (g • w) hadj1 ⟨rfl, hback⟩
  · have hz1 : T.Adj w (g • (g • w)) := by
      have hpos := hT.connected.pos_dist_of_ne (fun e => hback e.symm)
      have h' := hclose (g * g)
      rw [← smul_smul] at h'
      exact (dist_eq_one_iff_adj).mp (le_antisymm h' hpos)
    have hz2 : T.Adj (g • (g • w)) (g • w) := hadj g _ _ hadj1.symm
    have hwz : w ≠ g • (g • w) := fun e => hback e.symm
    have hp2 : (Walk.cons hz1 (Walk.cons hz2 Walk.nil)).IsPath := by
      simp [Walk.cons_isPath_iff, hgg, hne', hwz]
    have hq : (⟨_, hp2⟩ : T.Path w (g • w)) =
        ⟨hadj1.toWalk, by simp [Walk.cons_isPath_iff, hne']⟩ :=
      (hT.isAcyclic.subsingleton_path _ _).elim _ _
    have := congrArg (fun p : T.Path w (g • w) => p.1.length) hq
    simp at this

abbrev H3 := Equiv.Perm (Fin 3)

def hh : H3 := Equiv.swap 0 1

def xx : H3 := Equiv.swap 1 2

def phi2 : (⊤ : Subgroup H3) ≃* (⊤ : Subgroup H3) :=
  (Subgroup.topEquiv.trans (MulAut.conj hh)).trans Subgroup.topEquiv.symm

theorem phi2_apply (a : (⊤ : Subgroup H3)) : ((phi2 a : (⊤ : Subgroup H3)) : H3) = hh * a * hh⁻¹ := by
  simp [phi2, MulAut.conj_apply]

abbrev G1 := HNNExtension H3 ⊤ ⊤ (MulEquiv.refl (⊤ : Subgroup H3))

abbrev G2 := HNNExtension H3 ⊤ ⊤ phi2

def fwd : G1 →* G2 :=
  HNNExtension.lift HNNExtension.of (HNNExtension.of hh⁻¹ * HNNExtension.t) (by
    intro a
    rw [mul_assoc, HNNExtension.t_mul_of, ← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul,
      phi2_apply]
    congr 2
    simp [mul_assoc])

def bwd : G2 →* G1 :=
  HNNExtension.lift HNNExtension.of (HNNExtension.of hh * HNNExtension.t) (by
    intro a
    rw [mul_assoc, HNNExtension.t_mul_of, ← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul,
      phi2_apply]
    congr 2
    simp [mul_assoc])

def alpha : G1 ≃* G2 :=
  MonoidHom.toMulEquiv fwd bwd
    (HNNExtension.hom_ext (by ext a; simp [fwd, bwd]) (by
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, bwd, map_mul, map_inv,
        HNNExtension.lift_of, HNNExtension.lift_t]
      group))
    (HNNExtension.hom_ext (by ext a; simp [fwd, bwd]) (by
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, bwd, map_mul, map_inv,
        HNNExtension.lift_of, HNNExtension.lift_t]
      group))

theorem alpha_of (a : H3) : alpha (HNNExtension.of a) = HNNExtension.of a := by
  simp [alpha, fwd]

theorem alpha_t : alpha (HNNExtension.t) = HNNExtension.of hh⁻¹ * HNNExtension.t := by
  simp [alpha, fwd]

end OMA.MO279388

open OMA.MO279388 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279388.main) := by
  intro hmain
  obtain ⟨β, hβ1, hβ2⟩ := hmain H3 (finite_FA H3) Set.univ Subgroup.closure_univ ⊤ ⊤ ⊤ ⊤
    (MulEquiv.refl _) phi2 alpha
  have key := HNNExtension.t_mul_of (φ := phi2) (⟨xx, Subgroup.mem_top _⟩ : (⊤ : Subgroup H3))
  have e := congrArg β key
  rw [map_mul, map_mul, hβ1 _ (Set.mem_univ _), hβ1 _ (Set.mem_univ _), hβ2, alpha_of, alpha_of,
    alpha_t, mul_assoc, HNNExtension.t_mul_of, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
    phi2_apply] at e
  have e2 := HNNExtension.of_injective (φ := phi2) (mul_right_cancel e)
  revert e2
  decide
