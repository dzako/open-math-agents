import OMAStatements.S_arxiv_2509_24252
import Mathlib

open OMA.S_arxiv_2509_24252

private lemma sortDesc_perm (l : List ℕ) : (sortDesc l).Perm l :=
  List.perm_insertionSort (· ≥ ·) l

private lemma sortDesc_pairwise (l : List ℕ) : (sortDesc l).Pairwise (· ≥ ·) :=
  List.pairwise_insertionSort (· ≥ ·) l

private lemma sorted_desc_eq_of_count {s t : List ℕ}
    (hs : s.Pairwise (· ≥ ·)) (ht : t.Pairwise (· ≥ ·))
    (hcnt : ∀ k, s.count k = t.count k) : s = t := by
  have hperm : s.Perm t := List.perm_iff_count.mpr hcnt
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hs ht

private lemma sorted_desc_lt_iff_count : ∀ {s t : List ℕ},
    s.Pairwise (· ≥ ·) → t.Pairwise (· ≥ ·) → s.length = t.length →
    (s < t ↔ ∃ M : ℕ, s.count M < t.count M ∧ ∀ k, M < k → s.count k = t.count k) := by
  intro s
  induction s with
  | nil =>
    intro t _ _ hlen
    cases t with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons a s' ih =>
    intro t hs ht hlen
    cases t with
    | nil => simp at hlen
    | cons b t' =>
      rw [List.pairwise_cons] at hs ht
      have hlen' : s'.length = t'.length := by simpa using hlen
      rcases lt_trichotomy a b with hab | rfl | hba
      · have hlt : a :: s' < b :: t' := List.Lex.rel hab
        simp only [hlt, true_iff]
        refine ⟨b, ?_, ?_⟩
        · have ha_cnt : (a :: s').count b = 0 := by
            rw [List.count_eq_zero]
            intro hmem
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · omega
            · have := hs.1 b hmem'; omega
          have hb_cnt : 0 < (b :: t').count b := by simp
          omega
        · intro k hbk
          have h1 : (a :: s').count k = 0 := by
            rw [List.count_eq_zero]
            intro hmem
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · omega
            · have := hs.1 k hmem'; omega
          have h2 : (b :: t').count k = 0 := by
            rw [List.count_eq_zero]
            intro hmem
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · omega
            · have := ht.1 k hmem'; omega
          rw [h1, h2]
      · have hiff : a :: s' < a :: t' ↔ s' < t' := by
          constructor
          · intro h
            cases h with
            | rel hlt => exact absurd hlt (lt_irrefl a)
            | cons h' => exact h'
          · exact List.Lex.cons
        rw [hiff, ih hs.2 ht.2 hlen']
        constructor
        · rintro ⟨M, hM, hgt⟩
          refine ⟨M, ?_, fun k hk => ?_⟩
          · by_cases hMa : M = a
            · subst hMa; simp; omega
            · simp [Ne.symm hMa]; exact hM
          · by_cases hka : k = a
            · subst hka; simp [hgt k hk]
            · simp [Ne.symm hka, hgt k hk]
        · rintro ⟨M, hM, hgt⟩
          refine ⟨M, ?_, fun k hk => ?_⟩
          · by_cases hMa : M = a
            · subst hMa; simp at hM; omega
            · simp [Ne.symm hMa] at hM; exact hM
          · have h := hgt k hk
            by_cases hka : k = a
            · subst hka; simp at h; exact h
            · simp [Ne.symm hka] at h; exact h
      · have hnotlt : ¬ (a :: s' < b :: t') := by
          intro h
          cases h with
          | rel hlt => omega
          | cons _ => omega
        simp only [hnotlt, false_iff, not_exists, not_and]
        intro M hM hgt
        have hka : (a :: s').count a ≠ (b :: t').count a := by
          have h1 : 0 < (a :: s').count a := by simp
          have h2 : (b :: t').count a = 0 := by
            rw [List.count_eq_zero]
            intro hmem
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · omega
            · have := ht.1 a hmem'; omega
          omega
        rcases lt_trichotomy M a with hMa | rfl | haM
        · exact hka (hgt a hMa)
        · have h1 : 0 < (M :: s').count M := by simp
          have h2 : (b :: t').count M = 0 := by
            rw [List.count_eq_zero]
            intro hmem
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · omega
            · have := ht.1 M hmem'; omega
          omega
        · have h1 : (a :: s').count M = 0 := by
            rw [List.count_eq_zero]
            intro hmem
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · omega
            · have := hs.1 M hmem'; omega
          have h2 : (b :: t').count M = 0 := by
            rw [List.count_eq_zero]
            intro hmem
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · omega
            · have := ht.1 M hmem'; omega
          omega

private lemma perm_filter_append_not {α : Type*} (L : List α) (p : α → Bool) :
    L.Perm (L.filter p ++ L.filter (fun x => !p x)) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    cases hp : p x
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (ih.cons x).trans (List.perm_middle.symm)
    · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      exact ih.cons x

private lemma head_le_of_cons_lt {a b : ℕ} {l₁ l₂ : List ℕ} (h : a :: l₁ < b :: l₂) : a ≤ b := by
  cases h with
  | rel hlt => exact hlt.le
  | cons _ => exact le_rfl

private lemma lex_le_of_filter {α : Type*} (L : List α) (p : α → Bool) (f g : α → ℕ)
    (h1 : (L.filter p).map f < (L.filter p).map g ∨ (L.filter p).map f = (L.filter p).map g)
    (h2 : (L.filter (fun x => !p x)).map f < (L.filter (fun x => !p x)).map g ∨
          (L.filter (fun x => !p x)).map f = (L.filter (fun x => !p x)).map g) :
    L.map f < L.map g ∨ L.map f = L.map g := by
  induction L with
  | nil => right; rfl
  | cons x L ih =>
    cases hp : p x
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                 List.map_cons] at h1 h2 ⊢
      rcases lt_trichotomy (f x) (g x) with hlt | heq | hgt
      · left; exact List.Lex.rel hlt
      · rw [heq] at h2 ⊢
        have h2' : (L.filter (fun x => !p x)).map f < (L.filter (fun x => !p x)).map g ∨
            (L.filter (fun x => !p x)).map f = (L.filter (fun x => !p x)).map g := by
          rcases h2 with h2l | h2e
          · cases h2l with
            | rel h => exact absurd h (lt_irrefl _)
            | cons h => exact Or.inl h
          · exact Or.inr (List.cons.inj h2e).2
        rcases ih h1 h2' with hl | he
        · left; exact List.Lex.cons hl
        · right; rw [he]
      · exfalso
        rcases h2 with h2l | h2e
        · have := head_le_of_cons_lt h2l; omega
        · have := (List.cons.inj h2e).1; omega
    · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
                 List.map_cons] at h1 h2 ⊢
      rcases lt_trichotomy (f x) (g x) with hlt | heq | hgt
      · left; exact List.Lex.rel hlt
      · rw [heq] at h1 ⊢
        have h1' : (L.filter p).map f < (L.filter p).map g ∨
            (L.filter p).map f = (L.filter p).map g := by
          rcases h1 with h1l | h1e
          · cases h1l with
            | rel h => exact absurd h (lt_irrefl _)
            | cons h => exact Or.inl h
          · exact Or.inr (List.cons.inj h1e).2
        rcases ih h1' h2 with hl | he
        · left; exact List.Lex.cons hl
        · right; rw [he]
      · exfalso
        rcases h1 with h1l | h1e
        · have := head_le_of_cons_lt h1l; omega
        · have := (List.cons.inj h1e).1; omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_24252.main := by
  intro n A α β hA hAc
  have hofFn (γ : Fin n → ℕ) : List.ofFn γ = (List.finRange n).map γ := by
    apply List.ext_getElem <;> simp
  have hrestr_compl (γ : Fin n → ℕ) :
      restr γ Aᶜ = ((List.finRange n).filter (fun i => !decide (i ∈ A))).map γ := by
    unfold restr
    congr 1
    apply List.filter_congr
    intro i _
    simp
  have hcount_split (γ : Fin n → ℕ) (k : ℕ) :
      (sortDesc (List.ofFn γ)).count k =
      (sortDesc (restr γ A)).count k + (sortDesc (restr γ Aᶜ)).count k := by
    rw [(sortDesc_perm _).count_eq, (sortDesc_perm _).count_eq, (sortDesc_perm _).count_eq,
        hofFn γ, hrestr_compl γ]
    have hperm : ((List.finRange n).map γ).Perm (restr γ A ++ ((List.finRange n).filter (fun i => !decide (i ∈ A))).map γ) := by
      unfold restr
      rw [← List.map_append]
      exact (perm_filter_append_not (List.finRange n) (fun i => decide (i ∈ A))).map γ
    rw [hperm.count_eq, List.count_append]
  have hlen_all : (sortDesc (List.ofFn α)).length = (sortDesc (List.ofFn β)).length := by
    rw [(sortDesc_perm _).length_eq, (sortDesc_perm _).length_eq]; simp
  have hlen_A : (sortDesc (restr α A)).length = (sortDesc (restr β A)).length := by
    rw [(sortDesc_perm _).length_eq, (sortDesc_perm _).length_eq]; simp [restr]
  have hlen_Ac : (sortDesc (restr α Aᶜ)).length = (sortDesc (restr β Aᶜ)).length := by
    rw [(sortDesc_perm _).length_eq, (sortDesc_perm _).length_eq]; simp [restr]
  rcases hA with hAlt | ⟨hAeq, hAlex⟩
  · left
    rw [sorted_desc_lt_iff_count (sortDesc_pairwise _) (sortDesc_pairwise _) hlen_all]
    obtain ⟨M1, hM1_lt, hM1_gt⟩ :=
      (sorted_desc_lt_iff_count (sortDesc_pairwise _) (sortDesc_pairwise _) hlen_A).mp hAlt
    rcases hAc with hAclt | ⟨hAceq, _⟩
    · obtain ⟨M2, hM2_lt, hM2_gt⟩ :=
        (sorted_desc_lt_iff_count (sortDesc_pairwise _) (sortDesc_pairwise _) hlen_Ac).mp hAclt
      refine ⟨max M1 M2, ?_, fun k hk => ?_⟩
      · rw [hcount_split α, hcount_split β]
        rcases lt_trichotomy M1 M2 with h12 | rfl | h21
        · rw [max_eq_right h12.le, hM1_gt M2 h12]; omega
        · rw [max_self]; omega
        · rw [max_eq_left h21.le, hM2_gt M1 h21]; omega
      · rw [hcount_split α, hcount_split β, hM1_gt k (lt_of_le_of_lt (le_max_left _ _) hk),
            hM2_gt k (lt_of_le_of_lt (le_max_right _ _) hk)]
    · refine ⟨M1, ?_, fun k hk => ?_⟩
      · rw [hcount_split α, hcount_split β, hAceq]; omega
      · rw [hcount_split α, hcount_split β, hM1_gt k hk, hAceq]
  · rcases hAc with hAclt | ⟨hAceq, hAclex⟩
    · left
      rw [sorted_desc_lt_iff_count (sortDesc_pairwise _) (sortDesc_pairwise _) hlen_all]
      obtain ⟨M2, hM2_lt, hM2_gt⟩ :=
        (sorted_desc_lt_iff_count (sortDesc_pairwise _) (sortDesc_pairwise _) hlen_Ac).mp hAclt
      refine ⟨M2, ?_, fun k hk => ?_⟩
      · rw [hcount_split α, hcount_split β, hAeq]; omega
      · rw [hcount_split α, hcount_split β, hAeq, hM2_gt k hk]
    · right
      refine ⟨sorted_desc_eq_of_count (sortDesc_pairwise _) (sortDesc_pairwise _) (fun k => ?_), ?_⟩
      · rw [hcount_split α, hcount_split β, hAeq, hAceq]
      · rw [hofFn α, hofFn β]
        rw [hrestr_compl α, hrestr_compl β] at hAclex
        exact lex_le_of_filter (List.finRange n) (fun i => decide (i ∈ A)) α β hAlex hAclex
