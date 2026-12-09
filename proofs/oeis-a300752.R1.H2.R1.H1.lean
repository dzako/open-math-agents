import OMAReductions.R_oeis_a300752_R1_H2_R1
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

-- Step oeis-a300752.R1.H2.R1.H1: explicit x, y, z, w with x^2+y^2+z^2+w^2 = n, x + 3y + 5z a
-- positive square and one of 3x, y, z a square, for each 300 < n ≤ 400 (checked by norm_num).

theorem OMA.solution : OMA.R_oeis_a300752_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a300752_R1_H2_R1.H1
  intro n h1 h2
  interval_cases n
  · exact ⟨3, 16, 6, 0, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inl ⟨3, by norm_num⟩⟩
  · exact ⟨3, 17, 2, 0, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨3, by norm_num⟩⟩
  · exact ⟨3, 17, 2, 1, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨3, by norm_num⟩⟩
  · exact ⟨4, 0, 12, 12, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨4, 0, 0, 17, by norm_num, by norm_num, ⟨2, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨9, 0, 0, 15, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨17, 1, 1, 4, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨16, 0, 4, 6, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨14, 0, 7, 8, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 2, 15, 9, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨3, 17, 2, 3, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨3, by norm_num⟩⟩
  · exact ⟨14, 0, 10, 4, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨13, 12, 0, 0, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 0, 5, 17, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 5, 0, 17, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩)⟩
  · exact ⟨17, 1, 1, 5, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨11, 0, 14, 0, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨11, 0, 1, 14, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨5, 2, 1, 17, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩)⟩
  · exact ⟨16, 0, 0, 8, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨1, 8, 0, 16, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩)⟩
  · exact ⟨13, 12, 0, 3, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 5, 17, 3, by norm_num, by norm_num, ⟨10, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 8, 8, 14, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 0, 18, by norm_num, by norm_num, ⟨1, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨1, 1, 0, 18, by norm_num, by norm_num, ⟨2, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨1, 1, 1, 18, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨0, 18, 2, 0, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 18, 2, 1, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 5, 17, 4, by norm_num, by norm_num, ⟨10, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨9, 9, 0, 13, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inl ⟨3, by norm_num⟩)⟩
  · exact ⟨0, 18, 2, 2, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 0, 18, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨18, 1, 3, 0, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨18, 1, 3, 1, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨16, 0, 4, 8, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨9, 0, 0, 16, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨1, 16, 0, 9, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inr (Or.inl ⟨4, by norm_num⟩)⟩
  · exact ⟨1, 0, 7, 17, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨4, 0, 0, 18, by norm_num, by norm_num, ⟨2, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨4, 0, 1, 18, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 13, 2, 13, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨13, 1, 13, 2, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨0, 18, 2, 4, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨8, 16, 5, 0, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inr (Or.inl ⟨4, by norm_num⟩)⟩
  · exact ⟨0, 15, 11, 0, by norm_num, by norm_num, ⟨10, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 15, 11, 1, by norm_num, by norm_num, ⟨10, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨7, 1, 3, 17, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨0, 0, 5, 18, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 5, 0, 18, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩)⟩
  · exact ⟨5, 18, 1, 1, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩)⟩
  · exact ⟨12, 8, 0, 12, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨6, by norm_num⟩⟩
  · exact ⟨0, 18, 2, 5, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨8, 17, 1, 0, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩)⟩
  · exact ⟨3, 11, 0, 15, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨3, by norm_num⟩⟩
  · exact ⟨16, 0, 0, 10, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨1, 0, 16, 10, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨9, 9, 0, 14, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inl ⟨3, by norm_num⟩)⟩
  · exact ⟨18, 1, 3, 5, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨18, 6, 0, 0, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩)⟩
  · exact ⟨18, 6, 0, 1, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩)⟩
  · exact ⟨1, 0, 0, 19, by norm_num, by norm_num, ⟨1, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨1, 1, 0, 19, by norm_num, by norm_num, ⟨2, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨0, 18, 2, 6, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨19, 2, 0, 0, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩)⟩
  · exact ⟨2, 19, 1, 0, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩)⟩
  · exact ⟨2, 19, 1, 1, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩)⟩
  · exact ⟨8, 12, 4, 12, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inr ⟨2, by norm_num⟩)⟩
  · exact ⟨0, 12, 0, 15, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 0, 19, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 3, 19, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨16, 0, 4, 10, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 2, 15, 12, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 7, 18, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨7, 1, 18, 1, by norm_num, by norm_num, ⟨10, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨18, 6, 0, 4, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩)⟩
  · exact ⟨4, 0, 0, 19, by norm_num, by norm_num, ⟨2, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨19, 4, 1, 0, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inl ⟨2, by norm_num⟩)⟩
  · exact ⟨19, 4, 1, 1, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inl ⟨2, by norm_num⟩)⟩
  · exact ⟨17, 9, 1, 3, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inr (Or.inl ⟨3, by norm_num⟩)⟩
  · exact ⟨19, 2, 0, 4, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 7, 3, 18, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨18, 1, 3, 7, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨0, 8, 8, 16, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨4, 0, 12, 15, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 0, 5, 19, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨5, 0, 19, 1, by norm_num, by norm_num, ⟨10, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨13, 1, 13, 7, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨1, 8, 0, 18, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 5, 2, 19, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨17, 1, 1, 10, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨0, 18, 2, 8, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨10, 2, 0, 17, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩)⟩
  · exact ⟨13, 12, 0, 9, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩)⟩
  · exact ⟨13, 1, 0, 15, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨18, 6, 0, 6, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩)⟩
  · exact ⟨19, 0, 6, 0, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨19, 0, 6, 1, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨7, 1, 18, 5, by norm_num, by norm_num, ⟨10, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨0, 0, 20, 0, by norm_num, by norm_num, ⟨10, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
