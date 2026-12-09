import OMAStatements.S_arxiv_2409_06655

-- Problem: The structure of Hurwitz numbers with fixed ramification profile and varying genus
-- Upstream: formal-conjectures statements/arxiv-2409.06655.lean:0 (declaration OMA.S_arxiv_2409_06655.main)
-- Credit: @poyih (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMAAux2409

open OMA.S_arxiv_2409_06655

theorem bracket_add_left (a b c : ℤ × ℤ) : bracket (a + b) c = bracket a c + bracket b c := by
  simp only [bracket, Prod.fst_add, Prod.snd_add]; ring

theorem bracket_add_right (a b c : ℤ × ℤ) : bracket a (b + c) = bracket a b + bracket a c := by
  simp only [bracket, Prod.fst_add, Prod.snd_add]; ring

theorem bracket_swap (a b : ℤ × ℤ) : bracket b a = -bracket a b := by
  simp only [bracket]; ring

theorem sum_map_bracket_add (a b : ℤ × ℤ) (r : List (ℤ × ℤ)) :
    (r.map (bracket (a + b))).sum = (r.map (bracket a)).sum + (r.map (bracket b)).sum := by
  induction r with
  | nil => simp
  | cons c r ih =>
    simp only [List.map_cons, List.sum_cons, ih, bracket_add_left]; ring

theorem cross_merge (a x y : ℤ × ℤ) (l r : List (ℤ × ℤ)) :
    ((l ++ (x + y) :: r).map (bracket a)).sum = ((l ++ x :: y :: r).map (bracket a)).sum := by
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, bracket_add_right]
  ring

theorem cross_swap (a x y : ℤ × ℤ) (l r : List (ℤ × ℤ)) :
    ((l ++ y :: x :: r).map (bracket a)).sum = ((l ++ x :: y :: r).map (bracket a)).sum := by
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  ring

theorem pairSum_merge (x y : ℤ × ℤ) (l r : List (ℤ × ℤ)) :
    pairSum (l ++ x :: y :: r) = pairSum (l ++ (x + y) :: r) + bracket x y := by
  induction l with
  | nil =>
    simp only [List.nil_append, pairSum, List.map_cons, List.sum_cons, sum_map_bracket_add]
    ring
  | cons a l ih =>
    rw [List.cons_append, List.cons_append, pairSum, pairSum, ih, cross_merge]
    ring

theorem pairSum_swap (x y : ℤ × ℤ) (l r : List (ℤ × ℤ)) :
    pairSum (l ++ y :: x :: r) = pairSum (l ++ x :: y :: r) - 2 * bracket x y := by
  induction l with
  | nil =>
    simp only [List.nil_append, pairSum, List.map_cons, List.sum_cons, bracket_swap x y]
    ring
  | cons a l ih =>
    rw [List.cons_append, List.cons_append, pairSum, pairSum, ih, cross_swap]
    ring

theorem snd_sum_merge (x y : ℤ × ℤ) (l r : List (ℤ × ℤ)) :
    ((l ++ (x + y) :: r).map Prod.snd).sum = ((l ++ x :: y :: r).map Prod.snd).sum := by
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, Prod.snd_add]
  ring

theorem snd_sum_swap (x y : ℤ × ℤ) (l r : List (ℤ × ℤ)) :
    ((l ++ y :: x :: r).map Prod.snd).sum = ((l ++ x :: y :: r).map Prod.snd).sum := by
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  ring

end OMAAux2409

open OMA.S_arxiv_2409_06655 OMAAux2409 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_06655.main := by
  intro k l r x y hx1 hx2 hy1 hy2 hy
  refine ⟨?_, bracket x y, ?_, ?_⟩
  · unfold score
    rw [pairSum_merge, snd_sum_merge]
    ring
  · unfold bracket
    rcases lt_or_eq_of_le hy1 with h | h
    · nlinarith [mul_pos (neg_pos.mpr h) hx2, mul_nonneg hx1.le hy2]
    · have h2 : 0 < y.2 := hy h.ge
      rw [h]
      nlinarith [mul_pos hx1 h2]
  · unfold score
    rw [pairSum_swap, snd_sum_swap]
    ring
