import OMAStatements.S_arxiv_2611_18946
import Mathlib

namespace OMA.P_arxiv_2611_18946

lemma tele (charge flow : ℕ → ℝ) (start : ℕ) : ∀ n : ℕ,
    (∀ k, k < n → charge (start + k + 1) = charge (start + k) - flow (start + k + 1)) →
    (∑ k ∈ Finset.range n, flow (start + k + 1)) = charge start - charge (start + n) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ m ih =>
    intro h
    rw [Finset.sum_range_succ, ih (fun k hk => h k (by omega))]
    have hm := h m (by omega)
    rw [show start + (m + 1) = start + m + 1 by omega]
    linarith

theorem solution_main : type_of% @OMA.S_arxiv_2611_18946.main := by
  intro ι charge flow start n h i
  have hs := tele (charge i) (flow i) start n (fun k hk => h i k hk)
  refine ⟨hs, fun he => ?_⟩
  rw [hs, he, sub_self]

end OMA.P_arxiv_2611_18946

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_18946.main :=
  OMA.P_arxiv_2611_18946.solution_main
