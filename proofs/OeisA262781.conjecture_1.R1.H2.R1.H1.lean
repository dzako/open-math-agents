import OMAReductions.R_OeisA262781_conjecture_1_R1_H2_R1
import Mathlib


/-! Each `n ≤ 1000` is settled by an explicit witness; primality is checked by `norm_num`. -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_OeisA262781_conjecture_1_R1_H2_R1.H1 := by
  intro n h0 hN
  interval_cases n
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    decide +kernel
  · show 0 < OeisA262781.a _
    unfold OeisA262781.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    decide +kernel
