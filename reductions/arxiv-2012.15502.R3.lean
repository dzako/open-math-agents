import OMAStatements.S_arxiv_2012_15502
import Mathlib

namespace OMA.R_arxiv_2012_15502_R3
open Finset

private noncomputable def boundarySize {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ :=
  {e : Fin n × Fin n | e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2}.ncard

private def cheegerAbove {n : ℕ} (G : SimpleGraph (Fin n)) (c : ℝ) : Prop :=
  ∀ S : Finset (Fin n), 0 < S.card → 2 * S.card ≤ n →
    c * (S.card : ℝ) < (boundarySize G S : ℝ)

private def sepBound {n : ℕ} (H : SimpleGraph (Fin n)) (M : ℕ) : Prop :=
  ∀ U S T : Finset (Fin n), (∀ x, x ∈ U ∨ x ∈ S ∨ x ∈ T) →
    (∀ x ∈ S, ∀ y ∈ T, x ≠ y ∧ ¬ H.Adj x y) →
    min S.card T.card ≤ M * U.card

private def blocks {n m : ℕ} (H : SimpleGraph (Fin n)) (Q : SimpleGraph (Fin m))
    (f : Fin n → Fin m) (B : ℕ) : Prop :=
  Function.Surjective f ∧
  (∀ i, (univ.filter fun x => f x = i).card ≤ B) ∧
  (∀ x y, f x = f y →
    Relation.ReflTransGen (fun u v => H.Adj u v ∧ f u = f v) x y) ∧
  ∀ i j, Q.Adj i j → ∃ x y, f x = i ∧ f y = j ∧ H.Adj x y

/-- Lift vertex separator bounds through connected blocks of bounded order. -/
def H1 : Prop :=
  ∀ (n m B M : ℕ) (H : SimpleGraph (Fin n)) (Q : SimpleGraph (Fin m))
    (f : Fin n → Fin m), blocks H Q f B → sepBound Q M → sepBound H (B * (M+1))

/-- The inside endpoints of the crossing edges form a separator. -/
def H2 : Prop :=
  ∀ (n M : ℕ) (H : SimpleGraph (Fin n)), sepBound H M →
    cheegerAbove H (1 / ((M : ℝ)+2))

/-- Two balls of sufficient radius meet under the separator bound. -/
def H3 : Prop :=
  ∀ (n M t : ℕ) (H : SimpleGraph (Fin n)), sepBound H M →
    (n : ℝ) < (1 + 1 / ((M : ℝ)+1)) ^ t → H.diam ≤ 2*t

/-- A spanning system of bounded connected blocks with an expanding quotient.
It suffices to control the order of the graph exponentially in each cycle length. -/
def H4 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ D : ℕ, ∃ B M : ℕ,
    ∀ q : ℝ, 1 < q → ∃ a : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, (G.neighborSet v).ncard ≤ D) → cheegerAbove G ε →
    ∃ (H : SimpleGraph (Fin n)) (m : ℕ) (Q : SimpleGraph (Fin m)) (f : Fin n → Fin m),
      H ≤ G ∧ blocks H Q f B ∧ sepBound Q M ∧
      ∀ (v : Fin n) (w : H.Walk v v), w.IsCycle → (n : ℝ) < q ^ (a*w.length)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2012_15502.main := by
  intro liftSep expansion diameter construct ε ep D
  obtain ⟨B,M,build⟩ := construct ε ep D
  let L := B * (M+1)
  obtain ⟨a,ha⟩ := build (1 + 1 / ((L : ℝ)+1)) (by simpa only [lt_add_iff_pos_right] using (show 0 < 1 / ((L : ℝ)+1) by positivity))
  refine ⟨1 / ((L : ℝ)+2), 2*(a : ℝ)+1, by positivity, by positivity, ?_⟩
  intro n G deg exp
  obtain ⟨H,m,Q,f,sub,hb,hq,hg⟩ := ha n G deg exp
  have hs : sepBound H L := liftSep n m B M H Q f hb hq
  refine ⟨H, sub, expansion n L H hs, ?_⟩
  intro v w hw
  have hd := diameter n L (a*w.length) H hs (hg v w hw)
  have hp : 0 < w.length := by have := hw.three_le_length; omega
  exact_mod_cast (show H.diam < (2*a+1)*w.length by nlinarith)

end OMA.R_arxiv_2012_15502_R3
