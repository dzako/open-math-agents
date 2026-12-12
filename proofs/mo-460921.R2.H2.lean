import OMAReductions.R_mo_460921_R2

open Finset

theorem OMA.solution : OMA.R_mo_460921_R2.H2 := by
  classical
  intro n p p0 p1
  let w (S : Finset (Fin n)) := p^S.card * (1-p)^(univ \ S).card
  have avoid (D : Finset (Fin n)) :
      (∑ S, w S * (if Disjoint S D then (1:ℝ) else 0)) = (1-p)^D.card := by
    let f (i : Fin n) : ℝ := if i ∈ D then 0 else p
    have e : ∏ i, (f i + (1-p)) = (1-p)^D.card := by
      calc
        _ = ∏ i : Fin n, if i ∈ D then 1-p else 1 := by
          apply prod_congr rfl
          intro i _
          by_cases h : i ∈ D <;> simp [f,h]
        _ = _ := by
          rw [← prod_filter]
          simp
    rw [← e,prod_add f (fun _ => 1-p),powerset_univ]
    apply sum_congr rfl
    intro S _
    rw [prod_const]
    by_cases h : Disjoint S D
    · have eq : ∏ i ∈ S, f i = p^S.card := by
        rw [← prod_const]
        exact prod_congr rfl fun i hi => if_neg (disjoint_left.mp h hi)
      rw [eq,if_pos h,mul_one]
    obtain ⟨i,hi,mem⟩ := not_disjoint_iff.mp h
    rw [if_neg h,mul_zero,prod_eq_zero hi (show f i = 0 by simp [f,mem]),zero_mul]
  have total : ∑ S, w S = 1 := by simpa using avoid ∅
  refine ⟨w,fun S => mul_nonneg (pow_nonneg p0 _) (pow_nonneg (sub_nonneg.mpr p1) _),
    total,?_,avoid⟩
  have marg (i : Fin n) : ∑ S, w S * (if i ∈ S then (1:ℝ) else 0) = p := by
    have e := avoid {i}
    have add : ∑ S, w S * (if i ∈ S then (1:ℝ) else 0) + (1-p) = 1 := by
      rw [card_singleton,pow_one] at e
      rw [← e,← sum_add_distrib]
      apply Eq.trans _ total
      apply sum_congr rfl
      intro S _
      by_cases h : i ∈ S <;> simp [h]
    linarith
  calc
    _ = ∑ S, ∑ i : Fin n, w S * (if i ∈ S then (1:ℝ) else 0) := by
      apply sum_congr rfl
      intro S _
      rw [← mul_sum,sum_boole]
      simp
    _ = _ := by rw [sum_comm]; simp only [marg,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; exact mul_comm _ _
