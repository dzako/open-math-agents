import OMAReductions.R_BusyBeaver_BB_5_R1_H1_R1

/-!
Credit: @AmitPinchasi (PR137612) for step1_cfg and the analogous 0LB invariant.
This proves non-halting for the distinct 0RB/1LB branch.
Credit: @bouchetcyril-commits
-/

open Turing Turing.BusyBeaver

theorem OMA.solution : OMA.R_BusyBeaver_BB_5_R1_H1_R1.H2 := by
  intro M h00 h10 hhalt
  have hnever : ¬ M.IsHalting := by
    rw [Machine.not_isHalting_iff_forall_isSome_multiStep]
    have hhead : (default : ListBlank (Fin 2)).head = (0 : Fin 2) := rfl
    have htail : (default : ListBlank (Fin 2)).tail = (default : ListBlank (Fin 2)) := rfl
    have h1 := BB5Branch0RB.step1_cfg M 0 h00
    have h2 : M.multiStep (Machine.init []) 2 =
        some ⟨some 1, ⟨0, default, (default : ListBlank (Fin 2)).cons 1⟩⟩ := by
      rw [Machine.multiStep_succ, h1]
      simp only [Option.bind_some, Machine.step, h10, Option.map_some, Tape.write, Tape.move,
        ListBlank.head_cons, ListBlank.tail_cons]
    have hinv : ∀ n : ℕ, M.multiStep (Machine.init []) (n + 2) =
        some ⟨some 1, ⟨0, default, ListBlank.append (List.replicate (n + 1) 1) default⟩⟩ := by
      intro n
      induction n with
      | zero => exact h2
      | succ n ih =>
        change M.multiStep (Machine.init []) ((n + 2) + 1) = _
        rw [Machine.multiStep_succ, ih]
        simp only [Option.bind_some, Machine.step, h10, Option.map_some, Tape.write, Tape.move,
          hhead, htail]
        rfl
    intro m
    rcases m with _ | n
    · rw [show 0 + 1 = 1 by rfl, h1]; rfl
    · rw [show n + 1 + 1 = n + 2 by omega, hinv n]; rfl
  exact (hnever hhalt).elim
