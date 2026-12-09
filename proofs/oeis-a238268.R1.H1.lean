import OMAReductions.R_oeis_a238268_R1
import Mathlib.Tactic

open OMA.S_oeis_a238268

private lemma part1 (n : ℕ) (h1 : 4 ≤ n) (h2 : n ≤ 60) : ∃ a b : ℕ, PP a ∧ PP b ∧ n = a + b := by
  interval_cases n
  · exact ⟨2, 2, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 3, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 4, Or.inl (by norm_num), Or.inr ⟨2, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 5, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 6, Or.inl (by norm_num), Or.inr ⟨3, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 7, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 7, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 7, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 10, Or.inl (by norm_num), Or.inr ⟨5, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 11, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 11, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 13, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 14, Or.inl (by norm_num), Or.inr ⟨7, by norm_num, rfl⟩, rfl⟩
  · exact ⟨3, 14, Or.inl (by norm_num), Or.inr ⟨7, by norm_num, rfl⟩, rfl⟩
  · exact ⟨4, 14, Or.inr ⟨2, by norm_num, rfl⟩, Or.inr ⟨7, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 17, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 17, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 19, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 19, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 19, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 22, Or.inl (by norm_num), Or.inr ⟨11, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 23, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 23, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 23, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 26, Or.inl (by norm_num), Or.inr ⟨13, by norm_num, rfl⟩, rfl⟩
  · exact ⟨3, 26, Or.inl (by norm_num), Or.inr ⟨13, by norm_num, rfl⟩, rfl⟩
  · exact ⟨4, 26, Or.inr ⟨2, by norm_num, rfl⟩, Or.inr ⟨13, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 29, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 29, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 31, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 31, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 31, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 34, Or.inl (by norm_num), Or.inr ⟨17, by norm_num, rfl⟩, rfl⟩
  · exact ⟨3, 34, Or.inl (by norm_num), Or.inr ⟨17, by norm_num, rfl⟩, rfl⟩
  · exact ⟨4, 34, Or.inr ⟨2, by norm_num, rfl⟩, Or.inr ⟨17, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 37, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 38, Or.inl (by norm_num), Or.inr ⟨19, by norm_num, rfl⟩, rfl⟩
  · exact ⟨3, 38, Or.inl (by norm_num), Or.inr ⟨19, by norm_num, rfl⟩, rfl⟩
  · exact ⟨4, 38, Or.inr ⟨2, by norm_num, rfl⟩, Or.inr ⟨19, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 41, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 41, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 43, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 43, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 43, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 46, Or.inl (by norm_num), Or.inr ⟨23, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 47, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 47, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 47, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨5, 47, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨6, 47, Or.inr ⟨3, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨7, 47, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 53, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 53, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 53, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨5, 53, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨6, 53, Or.inr ⟨3, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 58, Or.inl (by norm_num), Or.inr ⟨29, by norm_num, rfl⟩, rfl⟩

private lemma part2 (n : ℕ) (h1 : 61 ≤ n) (h2 : n ≤ 120) : ∃ a b : ℕ, PP a ∧ PP b ∧ n = a + b := by
  interval_cases n
  · exact ⟨2, 59, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 59, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 61, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 62, Or.inl (by norm_num), Or.inr ⟨31, by norm_num, rfl⟩, rfl⟩
  · exact ⟨3, 62, Or.inl (by norm_num), Or.inr ⟨31, by norm_num, rfl⟩, rfl⟩
  · exact ⟨4, 62, Or.inr ⟨2, by norm_num, rfl⟩, Or.inr ⟨31, by norm_num, rfl⟩, rfl⟩
  · exact ⟨5, 62, Or.inl (by norm_num), Or.inr ⟨31, by norm_num, rfl⟩, rfl⟩
  · exact ⟨6, 62, Or.inr ⟨3, by norm_num, rfl⟩, Or.inr ⟨31, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 67, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 67, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 67, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨5, 67, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 71, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 71, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 73, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 74, Or.inl (by norm_num), Or.inr ⟨37, by norm_num, rfl⟩, rfl⟩
  · exact ⟨3, 74, Or.inl (by norm_num), Or.inr ⟨37, by norm_num, rfl⟩, rfl⟩
  · exact ⟨4, 74, Or.inr ⟨2, by norm_num, rfl⟩, Or.inr ⟨37, by norm_num, rfl⟩, rfl⟩
  · exact ⟨5, 74, Or.inl (by norm_num), Or.inr ⟨37, by norm_num, rfl⟩, rfl⟩
  · exact ⟨6, 74, Or.inr ⟨3, by norm_num, rfl⟩, Or.inr ⟨37, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 79, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 79, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 79, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 82, Or.inl (by norm_num), Or.inr ⟨41, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 83, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 83, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 83, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 86, Or.inl (by norm_num), Or.inr ⟨43, by norm_num, rfl⟩, rfl⟩
  · exact ⟨3, 86, Or.inl (by norm_num), Or.inr ⟨43, by norm_num, rfl⟩, rfl⟩
  · exact ⟨4, 86, Or.inr ⟨2, by norm_num, rfl⟩, Or.inr ⟨43, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 89, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 89, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 89, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨5, 89, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨6, 89, Or.inr ⟨3, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 94, Or.inl (by norm_num), Or.inr ⟨47, by norm_num, rfl⟩, rfl⟩
  · exact ⟨3, 94, Or.inl (by norm_num), Or.inr ⟨47, by norm_num, rfl⟩, rfl⟩
  · exact ⟨4, 94, Or.inr ⟨2, by norm_num, rfl⟩, Or.inr ⟨47, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 97, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 97, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 97, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨5, 97, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 101, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 101, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 103, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 103, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 103, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 106, Or.inl (by norm_num), Or.inr ⟨53, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 107, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 107, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 109, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 109, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 109, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨5, 109, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 113, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 113, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 113, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨5, 113, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨6, 113, Or.inr ⟨3, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 118, Or.inl (by norm_num), Or.inr ⟨59, by norm_num, rfl⟩, rfl⟩

private lemma part3 (n : ℕ) (h1 : 121 ≤ n) (h2 : n ≤ 180) : ∃ a b : ℕ, PP a ∧ PP b ∧ n = a + b := by
  interval_cases n
  · exact ⟨3, 118, Or.inl (by norm_num), Or.inr ⟨59, by norm_num, rfl⟩, rfl⟩
  · exact ⟨4, 118, Or.inr ⟨2, by norm_num, rfl⟩, Or.inr ⟨59, by norm_num, rfl⟩, rfl⟩
  · exact ⟨5, 118, Or.inl (by norm_num), Or.inr ⟨59, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 122, Or.inl (by norm_num), Or.inr ⟨61, by norm_num, rfl⟩, rfl⟩
  · exact ⟨3, 122, Or.inl (by norm_num), Or.inr ⟨61, by norm_num, rfl⟩, rfl⟩
  · exact ⟨4, 122, Or.inr ⟨2, by norm_num, rfl⟩, Or.inr ⟨61, by norm_num, rfl⟩, rfl⟩
  · exact ⟨5, 122, Or.inl (by norm_num), Or.inr ⟨61, by norm_num, rfl⟩, rfl⟩
  · exact ⟨6, 122, Or.inr ⟨3, by norm_num, rfl⟩, Or.inr ⟨61, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 127, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 127, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 127, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨5, 127, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 131, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 131, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 131, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 134, Or.inl (by norm_num), Or.inr ⟨67, by norm_num, rfl⟩, rfl⟩
  · exact ⟨3, 134, Or.inl (by norm_num), Or.inr ⟨67, by norm_num, rfl⟩, rfl⟩
  · exact ⟨4, 134, Or.inr ⟨2, by norm_num, rfl⟩, Or.inr ⟨67, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 137, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 137, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 139, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 139, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 139, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 142, Or.inl (by norm_num), Or.inr ⟨71, by norm_num, rfl⟩, rfl⟩
  · exact ⟨3, 142, Or.inl (by norm_num), Or.inr ⟨71, by norm_num, rfl⟩, rfl⟩
  · exact ⟨4, 142, Or.inr ⟨2, by norm_num, rfl⟩, Or.inr ⟨71, by norm_num, rfl⟩, rfl⟩
  · exact ⟨5, 142, Or.inl (by norm_num), Or.inr ⟨71, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 146, Or.inl (by norm_num), Or.inr ⟨73, by norm_num, rfl⟩, rfl⟩
  · exact ⟨3, 146, Or.inl (by norm_num), Or.inr ⟨73, by norm_num, rfl⟩, rfl⟩
  · exact ⟨4, 146, Or.inr ⟨2, by norm_num, rfl⟩, Or.inr ⟨73, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 149, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 149, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 151, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 151, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 151, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨5, 151, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨6, 151, Or.inr ⟨3, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨7, 151, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 157, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 158, Or.inl (by norm_num), Or.inr ⟨79, by norm_num, rfl⟩, rfl⟩
  · exact ⟨3, 158, Or.inl (by norm_num), Or.inr ⟨79, by norm_num, rfl⟩, rfl⟩
  · exact ⟨4, 158, Or.inr ⟨2, by norm_num, rfl⟩, Or.inr ⟨79, by norm_num, rfl⟩, rfl⟩
  · exact ⟨5, 158, Or.inl (by norm_num), Or.inr ⟨79, by norm_num, rfl⟩, rfl⟩
  · exact ⟨6, 158, Or.inr ⟨3, by norm_num, rfl⟩, Or.inr ⟨79, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 163, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 163, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 163, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 166, Or.inl (by norm_num), Or.inr ⟨83, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 167, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 167, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 167, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨5, 167, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨6, 167, Or.inr ⟨3, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨7, 167, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 173, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 173, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 173, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨5, 173, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨6, 173, Or.inr ⟨3, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 178, Or.inl (by norm_num), Or.inr ⟨89, by norm_num, rfl⟩, rfl⟩

private lemma part4 (n : ℕ) (h1 : 181 ≤ n) (h2 : n ≤ 240) : ∃ a b : ℕ, PP a ∧ PP b ∧ n = a + b := by
  interval_cases n
  · exact ⟨2, 179, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 179, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 181, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 181, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 181, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨5, 181, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨6, 181, Or.inr ⟨3, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨7, 181, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨10, 179, Or.inr ⟨5, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨11, 179, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨10, 181, Or.inr ⟨5, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨11, 181, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 191, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 191, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 193, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 194, Or.inl (by norm_num), Or.inr ⟨97, by norm_num, rfl⟩, rfl⟩
  · exact ⟨3, 194, Or.inl (by norm_num), Or.inr ⟨97, by norm_num, rfl⟩, rfl⟩
  · exact ⟨4, 194, Or.inr ⟨2, by norm_num, rfl⟩, Or.inr ⟨97, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 197, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 197, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 199, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 199, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 199, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 202, Or.inl (by norm_num), Or.inr ⟨101, by norm_num, rfl⟩, rfl⟩
  · exact ⟨3, 202, Or.inl (by norm_num), Or.inr ⟨101, by norm_num, rfl⟩, rfl⟩
  · exact ⟨4, 202, Or.inr ⟨2, by norm_num, rfl⟩, Or.inr ⟨101, by norm_num, rfl⟩, rfl⟩
  · exact ⟨5, 202, Or.inl (by norm_num), Or.inr ⟨101, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 206, Or.inl (by norm_num), Or.inr ⟨103, by norm_num, rfl⟩, rfl⟩
  · exact ⟨3, 206, Or.inl (by norm_num), Or.inr ⟨103, by norm_num, rfl⟩, rfl⟩
  · exact ⟨4, 206, Or.inr ⟨2, by norm_num, rfl⟩, Or.inr ⟨103, by norm_num, rfl⟩, rfl⟩
  · exact ⟨5, 206, Or.inl (by norm_num), Or.inr ⟨103, by norm_num, rfl⟩, rfl⟩
  · exact ⟨6, 206, Or.inr ⟨3, by norm_num, rfl⟩, Or.inr ⟨103, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 211, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 211, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 211, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 214, Or.inl (by norm_num), Or.inr ⟨107, by norm_num, rfl⟩, rfl⟩
  · exact ⟨3, 214, Or.inl (by norm_num), Or.inr ⟨107, by norm_num, rfl⟩, rfl⟩
  · exact ⟨4, 214, Or.inr ⟨2, by norm_num, rfl⟩, Or.inr ⟨107, by norm_num, rfl⟩, rfl⟩
  · exact ⟨5, 214, Or.inl (by norm_num), Or.inr ⟨107, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 218, Or.inl (by norm_num), Or.inr ⟨109, by norm_num, rfl⟩, rfl⟩
  · exact ⟨3, 218, Or.inl (by norm_num), Or.inr ⟨109, by norm_num, rfl⟩, rfl⟩
  · exact ⟨4, 218, Or.inr ⟨2, by norm_num, rfl⟩, Or.inr ⟨109, by norm_num, rfl⟩, rfl⟩
  · exact ⟨5, 218, Or.inl (by norm_num), Or.inr ⟨109, by norm_num, rfl⟩, rfl⟩
  · exact ⟨6, 218, Or.inr ⟨3, by norm_num, rfl⟩, Or.inr ⟨109, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 223, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 223, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 223, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 226, Or.inl (by norm_num), Or.inr ⟨113, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 227, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 227, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 229, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 229, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 229, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨5, 229, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 233, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 233, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 233, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨5, 233, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨6, 233, Or.inr ⟨3, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨7, 233, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩

private lemma part5 (n : ℕ) (h1 : 241 ≤ n) (h2 : n ≤ 300) : ∃ a b : ℕ, PP a ∧ PP b ∧ n = a + b := by
  interval_cases n
  · exact ⟨2, 239, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 239, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 241, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 241, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 241, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨5, 241, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨6, 241, Or.inr ⟨3, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨7, 241, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨10, 239, Or.inr ⟨5, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨11, 239, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨10, 241, Or.inr ⟨5, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨11, 241, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 251, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 251, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 251, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 254, Or.inl (by norm_num), Or.inr ⟨127, by norm_num, rfl⟩, rfl⟩
  · exact ⟨3, 254, Or.inl (by norm_num), Or.inr ⟨127, by norm_num, rfl⟩, rfl⟩
  · exact ⟨4, 254, Or.inr ⟨2, by norm_num, rfl⟩, Or.inr ⟨127, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 257, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 257, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 257, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨5, 257, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨6, 257, Or.inr ⟨3, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 262, Or.inl (by norm_num), Or.inr ⟨131, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 263, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 263, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 263, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨5, 263, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨6, 263, Or.inr ⟨3, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨7, 263, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 269, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 269, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 271, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 271, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 271, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 274, Or.inl (by norm_num), Or.inr ⟨137, by norm_num, rfl⟩, rfl⟩
  · exact ⟨3, 274, Or.inl (by norm_num), Or.inr ⟨137, by norm_num, rfl⟩, rfl⟩
  · exact ⟨4, 274, Or.inr ⟨2, by norm_num, rfl⟩, Or.inr ⟨137, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 277, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 278, Or.inl (by norm_num), Or.inr ⟨139, by norm_num, rfl⟩, rfl⟩
  · exact ⟨3, 278, Or.inl (by norm_num), Or.inr ⟨139, by norm_num, rfl⟩, rfl⟩
  · exact ⟨4, 278, Or.inr ⟨2, by norm_num, rfl⟩, Or.inr ⟨139, by norm_num, rfl⟩, rfl⟩
  · exact ⟨2, 281, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 281, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 283, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 283, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 283, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨5, 283, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨6, 283, Or.inr ⟨3, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨7, 283, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨10, 281, Or.inr ⟨5, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨11, 281, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨10, 283, Or.inr ⟨5, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨11, 283, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 293, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨3, 293, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨4, 293, Or.inr ⟨2, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨5, 293, Or.inl (by norm_num), Or.inl (by norm_num), rfl⟩
  · exact ⟨6, 293, Or.inr ⟨3, by norm_num, rfl⟩, Or.inl (by norm_num), rfl⟩
  · exact ⟨2, 298, Or.inl (by norm_num), Or.inr ⟨149, by norm_num, rfl⟩, rfl⟩

theorem OMA.solution : OMA.R_oeis_a238268_R1.H1 := by
  intro n h300 h4
  if hc1 : n ≤ 60 then exact part1 n h4 hc1
  else if hc2 : n ≤ 120 then exact part2 n (by omega) hc2
  else if hc3 : n ≤ 180 then exact part3 n (by omega) hc3
  else if hc4 : n ≤ 240 then exact part4 n (by omega) hc4
  else exact part5 n (by omega) h300
