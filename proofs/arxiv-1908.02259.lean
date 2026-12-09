import OMAStatements.S_arxiv_1908_02259
import Mathlib

namespace OMA.P_arxiv_1908_02259

open OMA.S_arxiv_1908_02259

/-- step relation of a path -/
def PR : ℕ → ℕ → Prop := fun a b => b = a + 1 ∨ a = b + 1

/-- relation of a height sequence -/
def HR : ℕ → ℕ → Prop := fun a b => b ≤ a + 1

/-- the list c-1, c-2, ..., m -/
def downTo : ℕ → ℕ → List ℕ
  | 0, _ => []
  | c + 1, m => if m ≤ c then c :: downTo c m else []

/-- contour process rebuilt from up-heights, starting at height c -/
def contour : ℕ → List ℕ → List ℕ
  | c, [] => downTo c 0
  | c, h :: U => downTo c (h - 1) ++ h :: contour h U

theorem upH_nil : upHeights [] = [] := by simp [upHeights]

theorem upH_single (c : ℕ) : upHeights [c] = [] := by simp [upHeights]

theorem upH_cc (a b : ℕ) (t : List ℕ) :
    upHeights (a :: b :: t) = if b = a + 1 then b :: upHeights (b :: t) else upHeights (b :: t) := by
  simp [upHeights]

theorem downTo_self (c : ℕ) : downTo c c = [] := by
  cases c with
  | zero => simp [downTo]
  | succ c => simp [downTo]

theorem downTo_succ (c m : ℕ) (h : m ≤ c) : downTo (c + 1) m = c :: downTo c m := by
  simp [downTo, h]

theorem downTo_length (c m : ℕ) : (downTo c m).length = c - m := by
  induction c with
  | zero => simp [downTo]
  | succ c ih =>
    by_cases h : m ≤ c
    · rw [downTo_succ c m h]; simp [ih]; omega
    · simp [downTo, h]; omega

theorem downTo_props (L : List ℕ) (m : ℕ) : ∀ c, m ≤ c →
    (List.IsChain PR (m :: L) → List.IsChain PR (c :: (downTo c m ++ L))) ∧
    upHeights (c :: (downTo c m ++ L)) = upHeights (m :: L) ∧
    (c :: (downTo c m ++ L)).getLast? = (m :: L).getLast? := by
  intro c
  induction c with
  | zero =>
    intro h
    have : m = 0 := by omega
    subst this
    simp [downTo]
  | succ c ih =>
    intro h
    by_cases hm : m ≤ c
    · obtain ⟨h1, h2, h3⟩ := ih hm
      rw [downTo_succ c m hm]
      refine ⟨?_, ?_, ?_⟩
      · intro hc
        simp only [List.cons_append]
        rw [List.isChain_cons_cons]
        exact ⟨Or.inr rfl, h1 hc⟩
      · simp only [List.cons_append]
        rw [upH_cc]
        have : ¬ c = c + 1 + 1 := by omega
        rw [if_neg this]
        simpa using h2
      · simp only [List.cons_append, List.getLast?_cons_cons]
        simpa using h3
    · have : m = c + 1 := by omega
      subst this
      simp [downTo_self]

theorem chain_mono (b c : ℕ) (U : List ℕ) (hbc : b ≤ c) (h : List.IsChain HR (b :: U)) :
    List.IsChain HR (c :: U) := by
  cases U with
  | nil => exact List.isChain_singleton _
  | cons x U =>
    rw [List.isChain_cons_cons] at h ⊢
    refine ⟨?_, h.2⟩
    have := h.1
    simp only [HR] at this ⊢
    omega

/-- Lemma C: up-heights form a height sequence from c -/
theorem upH_chain : ∀ (r : List ℕ) (c : ℕ), List.IsChain PR (c :: r) →
    List.IsChain HR (c :: upHeights (c :: r)) ∧ ∀ x ∈ upHeights (c :: r), 0 < x := by
  intro r
  induction r with
  | nil => intro c _; simp [upH_single]
  | cons b r ih =>
    intro c hc
    rw [List.isChain_cons_cons] at hc
    obtain ⟨h1, h2⟩ := ih b hc.2
    rw [upH_cc]
    rcases hc.1 with hb | hb
    · rw [if_pos hb]
      refine ⟨?_, ?_⟩
      · rw [List.isChain_cons_cons]
        exact ⟨by simp [HR]; omega, h1⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with hx | hx
        · omega
        · exact h2 x hx
    · rw [if_neg (by omega)]
      exact ⟨chain_mono b c _ (by omega) h1, h2⟩

theorem contour_succ (b : ℕ) (U : List ℕ) (h : List.IsChain HR (b :: U)) :
    contour (b + 1) U = b :: contour b U := by
  cases U with
  | nil => simp [contour, downTo_succ]
  | cons x U =>
    rw [List.isChain_cons_cons] at h
    have hx : x - 1 ≤ b := by have := h.1; simp only [HR] at this; omega
    simp only [contour]
    rw [downTo_succ b (x - 1) hx]
    simp

/-- Lemma A: a path to 0 is the contour of its up-heights -/
theorem path_eq_contour : ∀ (r : List ℕ) (c : ℕ), List.IsChain PR (c :: r) →
    (c :: r).getLast? = some 0 → r = contour c (upHeights (c :: r)) := by
  intro r
  induction r with
  | nil =>
    intro c _ hl
    simp at hl
    subst hl
    simp [upH_single, contour, downTo]
  | cons b r ih =>
    intro c hc hl
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at hl
    have IH := ih b hc.2 hl
    rw [upH_cc]
    rcases hc.1 with hb | hb
    · rw [if_pos hb]
      subst hb
      simp only [contour]
      rw [← IH, Nat.add_sub_cancel, downTo_self, List.nil_append]
    · rw [if_neg (by omega)]
      subst hb
      rw [contour_succ b _ (upH_chain r b hc.2).1, ← IH]

/-- Lemma B: contour of a height sequence is a path with these up-heights -/
theorem contour_props : ∀ (U : List ℕ) (c : ℕ), List.IsChain HR (c :: U) → (∀ x ∈ U, 0 < x) →
    List.IsChain PR (c :: contour c U) ∧ upHeights (c :: contour c U) = U ∧
    (c :: contour c U).getLast? = some 0 ∧ (contour c U).length = 2 * U.length + c := by
  intro U
  induction U with
  | nil =>
    intro c _ _
    obtain ⟨h1, h2, h3⟩ := downTo_props [] 0 c (Nat.zero_le c)
    simp only [List.append_nil] at h1 h2 h3
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [contour]; exact h1 (List.isChain_singleton _)
    · simp only [contour]; rw [h2, upH_single]
    · simp only [contour]; rw [h3]; simp
    · simp [contour, downTo_length]
  | cons h U ih =>
    intro c hc hpos
    rw [List.isChain_cons_cons] at hc
    have hh : h ≤ c + 1 := by have := hc.1; simp only [HR] at this; omega
    have hp : 0 < h := hpos h (by simp)
    obtain ⟨i1, i2, i3, i4⟩ := ih h hc.2 (fun x hx => hpos x (by simp [hx]))
    obtain ⟨h1, h2, h3⟩ := downTo_props (h :: contour h U) (h - 1) c (by omega)
    simp only [contour]
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply h1
      rw [List.isChain_cons_cons]
      exact ⟨Or.inl (by omega), i1⟩
    · rw [h2, upH_cc, if_pos (by omega), i2]
    · rw [h3, List.getLast?_cons_cons, i3]
    · simp [downTo_length, i4]; omega

theorem solution_main : type_of% @OMA.S_arxiv_1908_02259.main := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · rintro S ⟨hlen, hhead, hlast, hch⟩
    cases S with
    | nil => simp at hhead
    | cons a r =>
      simp at hhead
      subst hhead
      have hch' : List.IsChain PR (0 :: r) := hch
      have hA := path_eq_contour r 0 hch' hlast
      obtain ⟨c1, c2⟩ := upH_chain r 0 hch'
      obtain ⟨_, _, _, b4⟩ := contour_props _ 0 c1 c2
      rw [← hA] at b4
      refine ⟨?_, by simp, c1, ?_⟩
      · simp at hlen ⊢; omega
      · simpa using c2
  · rintro S1 ⟨_, hh1, hl1, hc1⟩ S2 ⟨_, hh2, hl2, hc2⟩ heq
    simp only [List.cons.injEq, true_and] at heq
    cases S1 with
    | nil => simp at hh1
    | cons a r1 =>
      cases S2 with
      | nil => simp at hh2
      | cons b r2 =>
        simp at hh1 hh2
        subst hh1; subst hh2
        have e1 := path_eq_contour r1 0 hc1 hl1
        have e2 := path_eq_contour r2 0 hc2 hl2
        rw [e1, e2, heq]
  · rintro H ⟨hlen, hhead, hch, hpos⟩
    cases H with
    | nil => simp at hhead
    | cons a U =>
      simp at hhead
      subst hhead
      have hch' : List.IsChain HR (0 :: U) := hch
      obtain ⟨b1, b2, b3, b4⟩ := contour_props U 0 hch' (by simpa using hpos)
      refine ⟨0 :: contour 0 U, ⟨?_, by simp, b3, b1⟩, ?_⟩
      · simp at hlen ⊢; omega
      · simp only [b2]

end OMA.P_arxiv_1908_02259

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_02259.main :=
  OMA.P_arxiv_1908_02259.solution_main
