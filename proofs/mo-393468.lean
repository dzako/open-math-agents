import OMAStatements.S_mo_393468
import Mathlib

/-!
# Proof for MathOverflow 393468

Source: https://mathoverflow.net/questions/393468

We prove `OMA.S_mo_393468.main`: for any finite product set `A = ∏ i, A i` over a field `K`
and any nonzero polynomial `p ∈ Q`, the fraction of points in `A` at which all polynomials
in `Q` vanish is at most the fraction of points in `A` at which `p` vanishes, which is bounded
by `p.support.sup (fun m => ∑ i, (m i : ℚ≥0) / (A i).card)` via `MvPolynomial.schwartz_zippel_sup_sum`.
-/

open Finset
open scoped BigOperators NNRat

namespace OMA.P_mo_393468

private theorem mo_393468_proof : type_of% @OMA.S_mo_393468.main := by
  intro K _ _ d A Q p hpQ hp0
  have hsub :
      (Fintype.piFinset A).filter (fun x => ∀ q ∈ Q, MvPolynomial.eval x q = 0) ⊆
        (Fintype.piFinset A).filter (fun x => MvPolynomial.eval x p = 0) := by
    intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2 p hpQ⟩
  have hcard :
      (((Fintype.piFinset A).filter (fun x => ∀ q ∈ Q, MvPolynomial.eval x q = 0)).card : ℚ≥0) /
        (∏ i, ((A i).card : ℚ≥0)) ≤
      (((Fintype.piFinset A).filter (fun x => MvPolynomial.eval x p = 0)).card : ℚ≥0) /
        (∏ i, ((A i).card : ℚ≥0)) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) zero_le
  exact hcard.trans (MvPolynomial.schwartz_zippel_sup_sum hp0 A)

end OMA.P_mo_393468

open OMA.P_mo_393468

theorem OMA.solution : type_of% @OMA.S_mo_393468.main := mo_393468_proof
