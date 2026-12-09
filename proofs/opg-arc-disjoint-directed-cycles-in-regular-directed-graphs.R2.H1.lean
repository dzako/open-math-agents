import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2

namespace OpgArcDisjointR2H1

open OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs
open scoped Classical

private lemma finRotate_val {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    (finRotate m i).1 = if i.1 + 1 < m then i.1 + 1 else 0 := by
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [finRotate_apply]
      by_cases h : i.1 + 1 < m + 2
      · rw [if_pos h]
        have h1 : (i + 1).1 = (i.1 + 1) % (m + 2) := by simp [Fin.val_add]
        rw [h1, Nat.mod_eq_of_lt h]
      · rw [if_neg h]
        have h1 : (i + 1).1 = (i.1 + 1) % (m + 2) := by simp [Fin.val_add]
        have heq : i.1 + 1 = m + 2 := by omega
        rw [h1, heq, Nat.mod_self]

private theorem solve_H1 :
    OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2.H1 := by
  intro V _ _ _ G _ k hk hloopless hout _hin
  interval_cases k
  · refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · have hnext : ∀ v : V, ∃ w : V, G.Adj v w := by
      intro v
      have hne : (Finset.univ.filter (fun w => G.Adj v w)).Nonempty :=
        Finset.card_pos.mp (by rw [hout v]; exact Nat.one_pos)
      obtain ⟨w, hw⟩ := hne
      exact ⟨w, (Finset.mem_filter.mp hw).2⟩
    choose nxt hnxt using hnext
    let v₀ : V := Classical.arbitrary V
    let f : ℕ → V := fun n => nxt^[n] v₀
    have hf_adj : ∀ n, G.Adj (f n) (f (n + 1)) := by
      intro n
      dsimp only [f]
      rw [Function.iterate_succ_apply']
      exact hnxt _
    have hdup : ∃ d : ℕ, 1 ≤ d ∧ ∃ a : ℕ, f a = f (a + d) := by
      have hlt : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by simp
      obtain ⟨i, j, hij, hfeq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card V + 1) => f i.1) hlt
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt' | hgt'
      · refine ⟨j.1 - i.1, by omega, i.1, ?_⟩
        rwa [show i.1 + (j.1 - i.1) = j.1 by omega]
      · refine ⟨i.1 - j.1, by omega, j.1, ?_⟩
        rw [show j.1 + (i.1 - j.1) = i.1 by omega]
        exact hfeq.symm
    let d := Nat.find hdup
    obtain ⟨hd1, a, ha⟩ := Nat.find_spec hdup
    have hd2 : 2 ≤ d := by
      by_contra hlt
      have hd_eq1 : Nat.find hdup = 1 := by omega
      rw [hd_eq1] at ha
      have hadj := hf_adj a
      rw [← ha] at hadj
      exact hloopless _ hadj
    have hcyc : IsDirectedCycle G (fun i : Fin d => f (a + i.1)) := by
      refine ⟨hd2, ?_, ?_⟩
      · intro i j hij
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · apply Nat.find_min hdup (show j.1 - i.1 < d by omega)
          refine ⟨by omega, a + i.1, ?_⟩
          rwa [show a + i.1 + (j.1 - i.1) = a + j.1 by omega]
        · apply Nat.find_min hdup (show i.1 - j.1 < d by omega)
          refine ⟨by omega, a + j.1, ?_⟩
          rw [show a + j.1 + (i.1 - j.1) = a + i.1 by omega]
          exact hij.symm
      · intro i
        have hrot : (finRotate d i).1 = if i.1 + 1 < d then i.1 + 1 else 0 := finRotate_val hd2 i
        dsimp only
        rw [hrot]
        split_ifs with hlt
        · rw [← add_assoc]
          exact hf_adj (a + i.1)
        · have hEq : a + Nat.find hdup = (a + i.1) + 1 := by omega
          rw [add_zero, ha, hEq]
          exact hf_adj (a + i.1)
    refine ⟨fun _ => d, fun _ i => f (a + i.1), fun _ => hcyc, fun i j hij => ?_⟩
    exact False.elim (hij (Fin.ext (by have hi := i.2; have hj := j.2; norm_num at hi hj; omega)))

end OpgArcDisjointR2H1

theorem OMA.solution :
    OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2.H1 :=
  OpgArcDisjointR2H1.solve_H1
