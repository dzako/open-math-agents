import OMAReductions.R_oeis_a374445_R1
import Mathlib

open OMA.S_oeis_a374445 PrimorialWalk

theorem OMA.solution : OMA.R_oeis_a374445_R1.H2 := by
  intro S hS x hx hedge
  by_contra hmiss
  push Not at hmiss
  obtain ⟨N, hN⟩ := b_escape x
  obtain ⟨n, hn, hSn⟩ := hS N
  have hnotmem : x ∉ terms n := by
    rw [mem_terms]
    rintro ⟨j, _, hj⟩
    exact hmiss j hj
  have hedge' : Disjoint x.primeFactors ((terms n).headD 0).primeFactors ∧
      ∃ k, x.primeFactors ∪ ((terms n).headD 0).primeFactors = Nat.primesLE k := by
    rw [hSn]
    exact edge_symm hedge
  have hcp := (edge_iff hx (b_pos n)).mp hedge'
  have hle : (terms (n + 1)).headD 0 ≤ x :=
    (b_step n).2 ⟨hx, hnotmem, hcp.1, hcp.2⟩
  have hgt : x < (terms (n + 1)).headD 0 := hN (n + 1) (by omega)
  omega
