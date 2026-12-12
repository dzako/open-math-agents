import OMAReductions.R_oeis_a369899_R1

open OMA.S_oeis_a369899

private theorem valid (n : ℕ) :
    0 < (terms n).sum ∧ ∀ x ∈ terms n, 0 < x ∧ x < (terms n).sum := by
  induction n with
  | zero =>
    simp [terms]
  | succ n ih =>
    have ex : {x : ℕ | 0 < x ∧ x ∉ terms n ∧
        List.IsInfix (dstr x) (dstr (terms n).sum)}.Nonempty :=
      ⟨_,ih.1,fun h => (lt_irrefl _) (ih.2 _ h).2,⟨[],[],by simp⟩⟩
    have hn : 0 < «next» (terms n) := (Nat.sInf_mem ex).1
    rw [terms, List.sum_cons]
    refine ⟨by omega,?_⟩
    intro x h
    rcases List.mem_cons.mp h with rfl|hx
    · exact ⟨hn,by omega⟩
    · exact ⟨(ih.2 x hx).1,lt_of_lt_of_le (ih.2 x hx).2 (Nat.le_add_left _ _)⟩

private theorem choice (n : ℕ) :
    0 < «next» (terms n) ∧ «next» (terms n) ∉ terms n ∧
      List.IsInfix (dstr («next» (terms n))) (dstr (terms n).sum) := by
  have v := valid n
  exact Nat.sInf_mem (s := {x : ℕ | 0 < x ∧ x ∉ terms n ∧
    List.IsInfix (dstr x) (dstr (terms n).sum)})
    ⟨_,v.1,fun h => (lt_irrefl _) (v.2 _ h).2,⟨[],[],by simp⟩⟩

private theorem size (n : ℕ) : (terms n).reverse.length = n+2 := by
  rw [List.length_reverse]
  induction n with
  | zero => rfl
  | succ n ih => rw [terms,List.length_cons,ih]

private theorem distinct (n : ℕ) : (terms n).Nodup := by
  induction n with
  | zero => simp [terms]
  | succ n ih => exact List.nodup_cons.mpr ⟨(choice n).2.1,ih⟩

private theorem stable {i k K : ℕ} (h : k ≤ K) (hi : i < k+2) :
    (terms K).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  induction K, h using Nat.le_induction with
  | base => rfl
  | succ K h ih =>
    rw [terms,List.reverse_cons,List.getD_append _ _ _ _ (by rw [size]; omega),ih]

private theorem at_index (n i : ℕ) (hi : i < (terms n).reverse.length) :
    a (i+1) = (terms n).reverse[i] := by
  have hi' := hi
  rw [size] at hi'
  unfold a
  rw [Nat.add_sub_cancel,← List.getD_eq_getElem _ 0 hi,
    ← stable (K := n+i+1) (k := i+1) (by omega) (by omega),
    ← stable (K := n+i+1) (k := n) (by omega) hi']

theorem OMA.solution : OMA.R_oeis_a369899_R1.H1 := by
  have mem (i : ℕ) : a (i+1) ∈ terms i := by
    rw [at_index i i (by rw [size]; omega),← List.mem_reverse]
    exact List.getElem_mem _
  refine ⟨?_,?_,?_⟩
  · rintro (_|i) hi
    · exact False.elim (Nat.not_succ_le_zero _ hi)
    · exact ((valid i).2 _ (mem i)).1
  · intro i hi j hj eq
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    have lt : i-1 < (terms (i+j)).reverse.length := by rw [size]; omega
    have lt' : j-1 < (terms (i+j)).reverse.length := by rw [size]; omega
    have e : (terms (i+j)).reverse[i-1] = (terms (i+j)).reverse[j-1] := by
      rwa [← at_index _ _ lt,← at_index _ _ lt',Nat.sub_add_cancel hi,Nat.sub_add_cancel hj]
    have := (List.nodup_reverse.mpr (distinct (i+j))).getElem_inj_iff.mp e
    omega
  · intro x
    constructor
    · rintro ⟨i,hi,rfl⟩
      cases i with
      | zero => omega
      | succ i => exact ⟨i,mem i⟩
    · rintro ⟨k,hx⟩
      obtain ⟨i,h,he⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hx)
      exact ⟨i+1,by omega,(at_index k i h).trans he⟩
