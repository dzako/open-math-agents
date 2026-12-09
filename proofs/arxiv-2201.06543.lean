import OMAStatements.S_arxiv_2201_06543

namespace OMA.P_arxiv_2201_06543

open OMA.S_arxiv_2201_06543

private lemma project_nil {A : Type} (S : Set A) : project S [] = [] := by
  simp [project]

private lemma project_append {A : Type} (S : Set A) (u v : List A) :
    project S (u ++ v) = project S u ++ project S v := by
  simp [project, List.filter_append]

private lemma project_cons_of_mem {A : Type} {S : Set A} {a : A} (h : a ∈ S) (w : List A) :
    project S (a :: w) = a :: project S w := by
  simp [project, List.filter_cons, h]

private lemma project_cons_of_not_mem {A : Type} {S : Set A} {a : A} (h : a ∉ S) (w : List A) :
    project S (a :: w) = project S w := by
  simp [project, List.filter_cons, h]

private lemma mem_of_mem_project {A : Type} {S : Set A} {a : A} {w : List A}
    (h : a ∈ project S w) : a ∈ w ∧ a ∈ S := by
  simp only [project, List.mem_filter, decide_eq_true_eq] at h
  exact h

private lemma swap_cons {A : Type} {I : SimpleGraph A} (c : A) {u v : List A}
    (h : Relation.EqvGen (Swap I) u v) :
    Relation.EqvGen (Swap I) (c :: u) (c :: v) := by
  induction h with
  | rel _ _ hstep =>
    cases hstep with
    | step pre a b post hadj =>
      exact Relation.EqvGen.rel _ _ (Swap.step (c :: pre) a b post hadj)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private lemma swap_move_front {A : Type} {I : SimpleGraph A} {a : A}
    (pre post : List A) (h : ∀ x ∈ pre, I.Adj x a) :
    Relation.EqvGen (Swap I) (pre ++ a :: post) (a :: (pre ++ post)) := by
  induction pre with
  | nil => exact Relation.EqvGen.refl _
  | cons x pre ih =>
    have hx : I.Adj x a := h x (by simp)
    have hpre : ∀ y ∈ pre, I.Adj y a := fun y hy => h y (by simp [hy])
    have h1 : Relation.EqvGen (Swap I) (x :: (pre ++ a :: post)) (x :: (a :: (pre ++ post))) :=
      swap_cons x (ih hpre)
    have h2 : Relation.EqvGen (Swap I) (x :: a :: (pre ++ post)) (a :: x :: (pre ++ post)) :=
      Relation.EqvGen.rel _ _ (Swap.step [] x a (pre ++ post) hx)
    exact Relation.EqvGen.trans _ _ _ h1 h2

private lemma split_first_mem {A : Type} (S : Set A) (v : List A) (a : A) (t : List A)
    (h : project S v = a :: t) :
    ∃ pre post, v = pre ++ a :: post ∧ ∀ x ∈ pre, x ∉ S := by
  induction v with
  | nil =>
    simp [project_nil] at h
  | cons y v ih =>
    by_cases hy : y ∈ S
    · rw [project_cons_of_mem hy] at h
      cases h
      exact ⟨[], v, rfl, fun _ hx => by simp at hx⟩
    · rw [project_cons_of_not_mem hy] at h
      rcases ih h with ⟨pre, post, rfl, hpre⟩
      refine ⟨y :: pre, post, rfl, ?_⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hy
      · exact hpre x hx

private lemma project_eq_of_eqv {A : Type} {I : SimpleGraph A} {k : ℕ} {S : Fin k → Set A}
    (hcov : ∀ a b, ¬ I.Adj a b ↔ ∃ i, a ∈ S i ∧ b ∈ S i)
    {u v : List A} (h : Relation.EqvGen (Swap I) u v) :
    ∀ i, project (S i) u = project (S i) v := by
  induction h with
  | rel _ _ hstep =>
    intro i
    cases hstep with
    | step pre a b post hadj =>
      simp only [project_append]
      congr 1
      have hnot : ¬ (a ∈ S i ∧ b ∈ S i) := fun hab =>
        (hcov a b).mpr ⟨i, hab⟩ hadj
      by_cases ha : a ∈ S i <;> by_cases hb : b ∈ S i
      · exact absurd ⟨ha, hb⟩ hnot
      · simp [project_cons_of_mem ha, project_cons_of_not_mem hb]
      · simp [project_cons_of_not_mem ha, project_cons_of_mem hb]
      · simp [project_cons_of_not_mem ha, project_cons_of_not_mem hb]
  | refl _ => intro _; rfl
  | symm _ _ _ ih => intro i; exact (ih i).symm
  | trans _ _ _ _ _ ih1 ih2 => intro i; exact (ih1 i).trans (ih2 i)

end OMA.P_arxiv_2201_06543

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_06543.main := by
  intro A I k S hcov u v
  constructor
  · exact OMA.P_arxiv_2201_06543.project_eq_of_eqv hcov
  · induction u generalizing v with
    | nil =>
      intro hp
      cases v with
      | nil => exact Relation.EqvGen.refl []
      | cons b v' =>
        exfalso
        have hbb : ¬ I.Adj b b := I.loopless.irrefl b
        rcases (hcov b b).mp hbb with ⟨i, hb, _⟩
        have hpi := hp i
        rw [OMA.P_arxiv_2201_06543.project_nil,
            OMA.P_arxiv_2201_06543.project_cons_of_mem hb] at hpi
        cases hpi
    | cons a u ih =>
      intro hp
      have haa : ¬ I.Adj a a := I.loopless.irrefl a
      rcases (hcov a a).mp haa with ⟨i0, ha0, _⟩
      have hpi0 := hp i0
      rw [OMA.P_arxiv_2201_06543.project_cons_of_mem ha0] at hpi0
      rcases OMA.P_arxiv_2201_06543.split_first_mem (S i0) v a _ hpi0.symm with
        ⟨pre, post, rfl, hpre_not⟩
      have hadj : ∀ x ∈ pre, I.Adj x a := by
        intro x hx
        by_contra hnot
        rcases (hcov x a).mp hnot with ⟨j, hxj, haj⟩
        have hpj := hp j
        rw [OMA.P_arxiv_2201_06543.project_cons_of_mem haj,
            OMA.P_arxiv_2201_06543.project_append,
            OMA.P_arxiv_2201_06543.project_cons_of_mem haj] at hpj
        have hne : OMA.S_arxiv_2201_06543.project (S j) pre ≠ [] := by
          intro hemp
          have hmem : x ∈ OMA.S_arxiv_2201_06543.project (S j) pre := by
            simp [OMA.S_arxiv_2201_06543.project, List.mem_filter, hx, hxj]
          rw [hemp] at hmem
          simp at hmem
        cases hpre_proj : OMA.S_arxiv_2201_06543.project (S j) pre with
        | nil => exact hne hpre_proj
        | cons y rest =>
          rw [hpre_proj] at hpj
          simp only [List.cons_append, List.cons.injEq] at hpj
          have hy_mem : y ∈ OMA.S_arxiv_2201_06543.project (S j) pre := by
            rw [hpre_proj]
            simp
          have hy_pre : y ∈ pre := (OMA.P_arxiv_2201_06543.mem_of_mem_project hy_mem).1
          have hy_not : y ∉ S i0 := hpre_not y hy_pre
          rw [← hpj.1] at hy_not
          exact hy_not ha0
      have hv_eqv : Relation.EqvGen (OMA.S_arxiv_2201_06543.Swap I)
          (pre ++ a :: post) (a :: (pre ++ post)) :=
        OMA.P_arxiv_2201_06543.swap_move_front pre post hadj
      have hp_tail : ∀ i, OMA.S_arxiv_2201_06543.project (S i) u =
          OMA.S_arxiv_2201_06543.project (S i) (pre ++ post) := by
        intro i
        have h1 := hp i
        have h2 := OMA.P_arxiv_2201_06543.project_eq_of_eqv hcov hv_eqv i
        have h3 := h1.trans h2
        by_cases hai : a ∈ S i
        · rw [OMA.P_arxiv_2201_06543.project_cons_of_mem hai,
              OMA.P_arxiv_2201_06543.project_cons_of_mem hai] at h3
          exact List.cons.inj h3 |>.2
        · rw [OMA.P_arxiv_2201_06543.project_cons_of_not_mem hai,
              OMA.P_arxiv_2201_06543.project_cons_of_not_mem hai] at h3
          exact h3
      have hu_eqv : Relation.EqvGen (OMA.S_arxiv_2201_06543.Swap I)
          (a :: u) (a :: (pre ++ post)) :=
        OMA.P_arxiv_2201_06543.swap_cons a (ih (pre ++ post) hp_tail)
      exact Relation.EqvGen.trans _ _ _ hu_eqv (Relation.EqvGen.symm _ _ hv_eqv)
