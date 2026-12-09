import OMAStatements.S_mo_277318
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_277318.main := by
  intro V E _ _ _ s t
  have hcob : OMA.S_mo_277318.cob s t = Matrix.mulVecLin
      (fun (e : E) (v : V) => (if t e = v then (1 : ℚ) else 0) - (if s e = v then 1 else 0)) := by
    apply LinearMap.ext
    intro f
    funext e
    show f (t e) - f (s e) =
      ∑ v, ((if t e = v then (1 : ℚ) else 0) - (if s e = v then 1 else 0)) * f v
    simp only [sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h := Submodule.finrank_quotient_add_finrank (LinearMap.range (OMA.S_mo_277318.cob s t))
  rw [Module.finrank_fintype_fun_eq_card] at h
  rw [hcob] at h ⊢
  unfold Matrix.rank
  omega
