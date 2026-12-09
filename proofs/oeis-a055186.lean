import OMAStatements.S_oeis_a055186

/- Benoit Cloitre's A055186 bound. The disproof and its witness 698 are due to
   JeremyDevs in #71442. A successful lookup gives both the value and its
   presence in the list, so it survives every subsequent append. -/

open OMA.S_oeis_a055186

private lemma persists {i x : ℕ} (k : ℕ) {s : List ℕ} (h : s[i]? = some x) :
    (step^[k] s)[i]? = some x := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    apply ih (s := step s)
    rw [step, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose]
    exact h

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a055186.main) := by
  intro h
  have hv : (step^[20] [0])[697]? = some 53 := by decide +kernel
  have hj := persists 678 hv
  rw [← Function.iterate_add_apply] at hj
  have val : a 698 = 53 := congrArg (fun o => o.getD 0) hj
  have bound := h.1 698 (by decide)
  rw [val] at bound
  have hs : Real.sqrt 698 < (53 : ℝ)/2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  push_cast at bound
  linarith
