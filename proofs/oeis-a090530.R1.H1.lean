import OMAReductions.R_oeis_a090530_R1
import Mathlib.Tactic

private lemma part1 (p : ℕ) (h1 : 2 ≤ p) (h2 : p ≤ 100) (hp : p.Prime) : ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime := by
  interval_cases p
  · exact ⟨4, by omega, ⟨2, rfl⟩, by norm_num, by norm_num⟩
  · exact ⟨6, by omega, ⟨2, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨30, by omega, ⟨6, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨42, by omega, ⟨6, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨198, by omega, ⟨18, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨312, by omega, ⟨24, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨102, by omega, ⟨6, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨228, by omega, ⟨12, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨138, by omega, ⟨6, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨348, by omega, ⟨12, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1302, by omega, ⟨42, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1998, by omega, ⟨54, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1230, by omega, ⟨30, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1032, by omega, ⟨24, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨282, by omega, ⟨6, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨6360, by omega, ⟨120, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1062, by omega, ⟨18, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨15738, by omega, ⟨258, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1608, by omega, ⟨24, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1278, by omega, ⟨18, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨6132, by omega, ⟨84, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨10428, by omega, ⟨132, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨4482, by omega, ⟨54, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨4272, by omega, ⟨48, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨11058, by omega, ⟨114, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private lemma part2 (p : ℕ) (h1 : 101 ≤ p) (h2 : p ≤ 200) (hp : p.Prime) : ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime := by
  interval_cases p
  · exact ⟨4242, by omega, ⟨42, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨618, by omega, ⟨6, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨642, by omega, ⟨6, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨5232, by omega, ⟨48, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨2712, by omega, ⟨24, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨18288, by omega, ⟨144, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3930, by omega, ⟨30, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨822, by omega, ⟨6, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1668, by omega, ⟨12, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1788, by omega, ⟨12, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨11778, by omega, ⟨78, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3768, by omega, ⟨24, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨5868, by omega, ⟨36, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨5010, by omega, ⟨30, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨9342, by omega, ⟨54, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨23628, by omega, ⟨132, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨3258, by omega, ⟨18, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨17190, by omega, ⟨90, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨6948, by omega, ⟨36, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨13002, by omega, ⟨66, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨3582, by omega, ⟨18, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)

private lemma part3 (p : ℕ) (h1 : 201 ≤ p) (h2 : p ≤ 300) (hp : p.Prime) : ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨8862, by omega, ⟨42, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨6690, by omega, ⟨30, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨27240, by omega, ⟨120, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨6870, by omega, ⟨30, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨8388, by omega, ⟨36, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨10038, by omega, ⟨42, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨4338, by omega, ⟨18, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨4518, by omega, ⟨18, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨13878, by omega, ⟨54, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨22092, by omega, ⟨84, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨16140, by omega, ⟨60, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨3252, by omega, ⟨12, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨58170, by omega, ⟨210, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3372, by omega, ⟨12, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1698, by omega, ⟨6, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨17580, by omega, ⟨60, rfl⟩, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

theorem OMA.solution : OMA.R_oeis_a090530_R1.H1 := by
  intro p h300 hp
  have h2 : 2 ≤ p := hp.two_le
  if h1 : p ≤ 100 then exact part1 p h2 h1 hp
  else if h2' : p ≤ 200 then exact part2 p (by omega) h2' hp
  else exact part3 p (by omega) h300 hp
