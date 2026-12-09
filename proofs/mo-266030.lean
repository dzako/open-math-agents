import OMAStatements.S_mo_266030

open OMA.S_mo_266030

theorem OMA.solution : type_of% @OMA.S_mo_266030.main := by
  intro V _ _ J hJ L v
  let w : V := (v : V)
  let a : V := (1 / 2 : ℝ) • w
  have hhalf : (1 / 2 : ℝ) + 1 / 2 = 1 := by
    norm_num
  have ha : a + a = w := by
    change (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • w = w
    rw [← add_smul, hhalf, one_smul]
  have hsub : w - a = a := by
    calc
      w - a = (a + a) - a := congrArg (fun x : V => x - a) ha.symm
      _ = a := by abel
  have hcomp : (w, (0 : V)) - (a, -J a) = (a, J a) := by
    apply Prod.ext
    · exact hsub
    · change (0 : V) - (-J a) = J a
      simp
  refine ⟨(a, -J a), ⟨?_, ?_⟩, ?_⟩
  · apply Prod.ext
    · change J a = -(-J a)
      simp
    · change J (-J a) = a
      rw [map_neg, hJ, neg_neg]
  · change extJ J ((w, (0 : V)) - (a, -J a)) =
      -timesI ((w, (0 : V)) - (a, -J a))
    rw [hcomp]
    apply Prod.ext
    · change J a = -(-J a)
      simp
    · exact hJ a
  · intro q hq
    have hqfst : J q.1 = -q.2 := congrArg Prod.fst hq.1
    have hqcomp : J (w - q.1) = J q.1 := by
      have e := congrArg Prod.fst hq.2
      change J (w - q.1) = -(-(0 - q.2)) at e
      rw [neg_neg, zero_sub] at e
      exact e.trans hqfst.symm
    have hqsub : w - q.1 = q.1 := by
      have e := congrArg (fun x : V => -J x) hqcomp
      change -J (J (w - q.1)) = -J (J q.1) at e
      simpa only [hJ, neg_neg] using e
    have hqsum : q.1 + q.1 = w := by
      calc
        q.1 + q.1 = (w - q.1) + q.1 :=
          congrArg (fun x : V => x + q.1) hqsub.symm
        _ = w := by abel
    have hqa : q.1 = a := by
      change q.1 = (1 / 2 : ℝ) • w
      rw [← hqsum, smul_add, ← add_smul, hhalf, one_smul]
    apply Prod.ext
    · exact hqa
    · change q.2 = -J a
      rw [← hqa, hqfst, neg_neg]
