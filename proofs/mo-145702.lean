import OMAStatements.S_mo_145702
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_145702.main := by
  intro α β w y z x hy hz hx t
  have h0 : ∀ s, HasDerivAt (y + z + x) 0 s := fun s => by
    have h := ((hy s).add (hz s)).add (hx s)
    rwa [show (-(1 - α) * y s * w s - α * y s * z s) +
        ((1 - α) * y s * w s + (α * y s - β) * z s) + β * z s = 0 by ring] at h
  exact is_const_of_deriv_eq_zero (fun s => (h0 s).differentiableAt)
    (fun s => (h0 s).deriv) t 0
