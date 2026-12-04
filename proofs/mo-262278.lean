import OMAStatements.S_mo_262278
import Mathlib

/-!
A new solution: `α ≡ 0` and `β(0) = 0`, `β(n) = n + 1` for `n ≥ 1`.

* `α^[k]` is the identity for `k = 0` and the zero map for `k ≥ 1`.
* `β^[m] n = n + m` for `n ≥ 1`, which is never `0`, and `β^[m] 0 = 0`.

First equation: for `n = 0` both sides are `m + m'`, because `β^[m] 0 = 0`. For `n ≥ 1` both
sides vanish, because `β^[m] n ≥ 1`.

Second equation: for `n = 0` it is trivial, because `β^[m] 0 = 0` and `α^[0] m = m`. For `n ≥ 1`
we have `α^[n] m = 0`, and both sides are `(n + n') + m`.

The pair is not of the three listed forms: `α 1 = 0 ≠ 1`, `β 1 = 2 ≠ 1`, and `α 2 = 0 ≠ 1`.
-/

namespace OMA.P262278

/-- The zero map. -/
def α : ℕ → ℕ := fun _ => 0

/-- `β 0 = 0` and `β n = n + 1` for `n ≥ 1`. -/
def β : ℕ → ℕ := fun n => if n = 0 then 0 else n + 1

lemma α_iter (k x : ℕ) : α^[k] x = if k = 0 then x else 0 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Function.iterate_succ_apply']
    simp [α]

lemma β_iter (m n : ℕ) : β^[m] n = if n = 0 then 0 else n + m := by
  induction m with
  | zero => by_cases h : n = 0 <;> simp [h]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases h : n = 0
    · simp [h, β]
    · simp only [h, if_false, β]
      rw [if_neg (by omega)]
      ring

end OMA.P262278

open OMA.P262278 in
theorem OMA.solution : type_of% @OMA.S_mo_262278.main := by
  refine ⟨α, β, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m m'
    simp only [α_iter, β_iter]
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn]
  · intro m n n'
    simp only [α_iter, β_iter]
    by_cases hn : n = 0
    · subst hn
      by_cases hn' : n' = 0 <;> simp [hn']
    · have h1 : n + n' ≠ 0 := by omega
      simp only [h1, hn, if_false, Function.iterate_zero, id]
      by_cases hn' : n' = 0
      · simp [hn']
      · simp [hn']
        omega
  · rintro ⟨p, h1, _⟩
    have := h1 1
    simp [α] at this
  · rintro ⟨p, _, h2⟩
    have := h2 1
    simp [β] at this
  · rintro ⟨h1, _⟩
    have := h1 2
    simp [α] at this
