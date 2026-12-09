import OMAReductions.R_oeis_a045999_R1

-- Step oeis-a045999.R1.H2: hypothesis H2 of reduction oeis-a045999.R1
-- Credit: @damred
-- `scanRuns d _ l` has length `2 + 2 * flips d l`, where `flips` counts the places at which the
-- list changes symbol. The output of `scanRuns` lists run symbols, each followed by a parity bit,
-- and consecutive run symbols differ, so its own flip count is at least the flip count of its
-- input. Since `describe` only reverses, the length of the next word is at least that of the
-- current one.

namespace OMA.Proof_oeis_a045999_R1_H2

open OMA.S_oeis_a045999

/-- The number of positions at which the list changes symbol, starting from `d`. -/
def flips : Bool → List Bool → ℕ
  | _, [] => 0
  | d, c :: cs => (if c = d then 0 else 1) + flips c cs

theorem scanRuns_length (d odd : Bool) (l : List Bool) :
    (scanRuns d odd l).length = 2 + 2 * flips d l := by
  induction l generalizing d odd with
  | nil => simp [scanRuns, flips]
  | cons c cs ih =>
    by_cases h : c = d
    · subst h
      simp [scanRuns, flips, ih]
    · simp only [scanRuns, h, if_false, List.length_cons, flips, ih]
      omega

theorem scanRuns_head (d odd : Bool) (l : List Bool) :
    ∃ tl, scanRuns d odd l = d :: tl := by
  induction l generalizing d odd with
  | nil => exact ⟨[odd], rfl⟩
  | cons c cs ih =>
    by_cases h : c = d
    · subst h
      simpa [scanRuns] using ih c (!odd)
    · exact ⟨odd :: scanRuns c true cs, by simp [scanRuns, h]⟩

/-- The flip count of the output of `scanRuns` dominates the flip count of its input. -/
theorem flips_scanRuns (d odd : Bool) (l : List Bool) :
    ∀ tl, scanRuns d odd l = d :: tl → flips d l ≤ flips d tl := by
  induction l generalizing d odd with
  | nil =>
    intro tl h
    simp [flips]
  | cons c cs ih =>
    intro tl h
    by_cases hc : c = d
    · subst hc
      simp only [scanRuns, if_true] at h
      have := ih c (!odd) tl h
      simpa [flips] using this
    · simp only [scanRuns, hc, if_false, List.cons.injEq, true_and] at h
      obtain ⟨tl', htl'⟩ := scanRuns_head c true cs
      have hrec := ih c true tl' htl'
      rw [← h, htl']
      simp only [flips, hc, if_false]
      have hcd : c = !d := by cases c <;> cases d <;> simp_all
      rw [hcd] at hrec ⊢
      cases odd <;> cases d <;> simp only [Bool.not_true, Bool.not_false] at hrec ⊢ <;> simp <;> omega

theorem word_ne_nil (t : ℕ) : word t ≠ [] := by
  cases t with
  | zero => simp [word]
  | succ t =>
    simp only [word, describe]
    split
    · rename_i h
      exact absurd (List.reverse_eq_nil_iff.mp h) (word_ne_nil t)
    · rename_i d cs _
      intro h
      have hl := congrArg List.length h
      rw [List.length_reverse, scanRuns_length] at hl
      simp at hl

theorem length_step (t : ℕ) : (word (t + 1)).length ≤ (word (t + 2)).length := by
  obtain ⟨d, cs, hdc⟩ : ∃ d cs, (word t).reverse = d :: cs := by
    cases h : (word t).reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp h) (word_ne_nil t)
    | cons d cs => exact ⟨d, cs, rfl⟩
  obtain ⟨tl, htl⟩ := scanRuns_head d true cs
  have h1 : word (t + 1) = (scanRuns d true cs).reverse := by
    simp only [word, describe, hdc]
  have h2 : word (t + 2) = (scanRuns d true tl).reverse := by
    show describe (word (t + 1)) = _
    simp only [describe, h1, List.reverse_reverse, htl]
  rw [h1, h2, List.length_reverse, List.length_reverse, scanRuns_length, scanRuns_length]
  have := flips_scanRuns d true cs tl htl
  omega

end OMA.Proof_oeis_a045999_R1_H2

theorem OMA.solution : OMA.R_oeis_a045999_R1.H2 :=
  monotone_nat_of_le_succ OMA.Proof_oeis_a045999_R1_H2.length_step
