import OMAStatements.S_arxiv_2310_20245
import Mathlib

namespace OMA.P_arxiv_2310_20245

open OMA.S_arxiv_2310_20245

lemma deg_zero_of_not_inside {V E : Type*} (incident : E → V → Bool) (ins : V → Bool)
    (supp : ∀ e v, incident e v = true → ins v = true) (F : Finset E) (v : V)
    (hv : ¬ ins v = true) : degree incident F v = 0 := by
  unfold degree
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _ he
  exact hv (supp e v he)

theorem solution_main : type_of% @OMA.S_arxiv_2310_20245.main := by
  intro V D K E _ _ t b inside residual incident supported bounded
  constructor
  · rintro ⟨d, star, hsum, hk⟩
    choose F hFne _ hFeq using hk
    refine ⟨d, F, hFne, fun v => ?_⟩
    rw [← hsum v]
    congr 1
    exact Finset.sum_congr rfl (fun k _ => hFeq k v)
  · rintro ⟨d, F, hFne, hsum⟩
    have hle : ∀ k v, degree (incident k) (F k) v ≤ b v := by
      intro k v
      rw [← hsum v]
      exact le_trans
        (Finset.single_le_sum (f := fun k => degree (incident k) (F k) v)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
        (Nat.le_add_left _ _)
    have hst : ∀ k v, starDegree (inside k)
        (fun w : {v : V // inside k v = true} =>
          (Finset.univ : Finset (Fin t)).filter
            (fun i => (i : ℕ) < degree (incident k) (F k) w.1)) v
        = degree (incident k) (F k) v := by
      intro k v
      unfold starDegree
      split_ifs with h
      · rw [Fin.card_filter_val_lt]
        exact min_eq_right (le_trans (hle k v) (bounded v))
      · exact (deg_zero_of_not_inside (incident k) (inside k) (supported k) (F k) v h).symm
    refine ⟨d, fun k w => (Finset.univ : Finset (Fin t)).filter
            (fun i => (i : ℕ) < degree (incident k) (F k) w.1), fun v => ?_, fun k => ?_⟩
    · rw [← hsum v]
      congr 1
      exact Finset.sum_congr rfl (fun k _ => hst k v)
    · exact ⟨F k, hFne k, hle k, fun v => (hst k v).symm⟩

end OMA.P_arxiv_2310_20245

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_20245.main :=
  OMA.P_arxiv_2310_20245.solution_main
