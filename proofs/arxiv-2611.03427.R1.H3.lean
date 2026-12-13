import OMAReductions.R_arxiv_2611_03427_R1
import Mathlib
open Finset

theorem OMA.solution : OMA.R_arxiv_2611_03427_R1.H3 := by
  intro n m p b A cert
  obtain ⟨hp,hp1,ha,⟨c,hc,hc0⟩,hb,step⟩ := cert
  let avg (f : Fin m → Fin n → ℝ) := ∑ a, p a • f a
  let S (k : ℕ) := {x : Fin n → ℝ | (∀ j : Fin n, k ≤ j.val → x j = 0) ∧
    ∃ f : Fin m → Fin n → ℝ, (∀ a, f a ∈ A a k) ∧ avg f = x}
  refine ⟨S,?_,⟨by simp,c,hc,hc0⟩,?_,fun _ hx => hx.2⟩
  · intro k x hx y hy u v hu hv huv
    obtain ⟨xf,f,hf,rfl⟩ := hx
    obtain ⟨yg,g,hg,rfl⟩ := hy
    refine ⟨?_,fun a => u • f a + v • g a,fun a => ha a k (hf a) (hg a) hu hv huv,?_⟩
    · intro j hj
      simp [xf j hj,yg j hj]
    · simp only [avg,smul_add,Finset.smul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro a _
      rw [smul_comm (p a) u,smul_comm (p a) v]
  · intro i x hx
    obtain ⟨zero,f,hf,rfl⟩ := hx
    choose g hg h hh same low high gap using fun a => step a i (f a) (hf a)
    have agree (j : Fin n) (hj : j ≠ i) :
        avg g j = avg f j ∧ avg h j = avg f j := by
      simp only [avg,Finset.sum_apply,Pi.smul_apply]
      exact ⟨sum_congr rfl (fun a _ => by rw [(same a j hj).1]),
        sum_congr rfl (fun a _ => by rw [(same a j hj).2])⟩
    have later (j : Fin n) (hj : i.val + 1 ≤ j.val) :
        avg g j = 0 ∧ avg h j = 0 := by
      have hh' := agree j (by intro eq; subst j; omega)
      rwa [zero j (by omega)] at hh'
    refine ⟨avg g,⟨fun j hj => (later j hj).1,g,hg,rfl⟩,
      avg h,⟨fun j hj => (later j hj).2,h,hh,rfl⟩,agree,?_,?_,?_⟩
    · calc
        (-5 : ℝ) = avg f i - (∑ a, p a) * 5 := by rw [zero i le_rfl,hp1]; ring
        _ ≤ avg g i := by
          simp only [avg,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,← sum_sub_distrib]
          apply sum_le_sum
          intro a _
          rw [← mul_sub]
          exact mul_le_mul_of_nonneg_left (low a) (hp a)
    · calc
        avg h i ≤ avg f i + (∑ a, p a) * 5 := by
          simp only [avg,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,← sum_add_distrib]
          apply sum_le_sum
          intro a _
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (high a) (hp a)
        _ = 5 := by rw [zero i le_rfl,hp1]; ring
    · apply (hb i).trans
      simp only [avg,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← sum_sub_distrib]
      apply sum_le_sum
      intro a _
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (gap a) (hp a)
