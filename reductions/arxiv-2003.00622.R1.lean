import OMAStatements.S_arxiv_2003_00622
import Mathlib

namespace OMA.R_arxiv_2003_00622_R1
open Finset Filter OMA.S_arxiv_2003_00622
open scoped Topology

/-- A path with twice k edges requires at least k vertices to meet it. -/
def H1 : Prop :=
  ∀ (n a b k : ℕ) (S : Finset (Fin n)), S.card < k →
    ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, (e ∩ S).Nonempty) →
      ¬ containsPath H (2*k) a b

/-- Size and nonemptiness of the family of sets meeting S. -/
def H2 : Prop :=
  ∀ (n r : ℕ) (S : Finset (Fin n)), 0 < r → r ≤ n → S.Nonempty →
    let F := (univ.powersetCard r).filter (fun e => (e ∩ S).Nonempty)
    F.card = crosscutSize n r S.card ∧ 0 < F.card

/-- Asymptotic transfer through the finite extremal maximum. -/
def H3 : Prop :=
  ∀ (a b k : ℕ), 2 ≤ k →
    (∀ᶠ n : ℕ in atTop, 0 < crosscutSize n (a+b) (k-1) ∧
      crosscutSize n (a+b) (k-1) ≤ turanNumber n (2*k) a b) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ H ∈ ((univ : Finset (Fin n)).powersetCard (a+b)).powerset,
        ¬ containsPath H (2*k) a b →
        (H.card : ℝ) ≤ (1+ε) * crosscutSize n (a+b) (k-1)) →
    Tendsto (fun n : ℕ => (turanNumber n (2*k) a b : ℝ) / crosscutSize n (a+b) (k-1))
      atTop (𝓝 1)

/-- The upper estimate for individual hypergraphs. -/
def H4 : Prop :=
  ∀ (a b k : ℕ), 1 ≤ a → 1 ≤ b → 3 ≤ a+b → a ≤ b → 2 ≤ k →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ H ∈ ((univ : Finset (Fin n)).powersetCard (a+b)).powerset,
        ¬ containsPath H (2*k) a b →
        (H.card : ℝ) ≤ (1+ε) * crosscutSize n (a+b) (k-1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2003_00622.main := by
  classical
  intro avoid count transfer upper a b k ha hb hr hab hk
  apply transfer a b k hk _ (upper a b k ha hb hr hab hk)
  filter_upwards [eventually_ge_atTop (a+b+k)] with n hn
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin n))) (n := k-1) (by rw [card_univ,Fintype.card_fin]; omega)
  let F := ((univ : Finset (Fin n)).powersetCard (a+b)).filter (fun e => (e ∩ S).Nonempty)
  have hc : F.card = crosscutSize n (a+b) S.card ∧ 0 < F.card :=
    count n (a+b) S (by omega) (by omega) (card_pos.mp (by omega))
  rw [hs] at hc
  rw [← hc.1]
  refine ⟨hc.2,?_⟩
  unfold turanNumber
  apply le_sup (f := Finset.card)
  refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),?_⟩
  exact avoid n a b k S (by omega) F (fun e he => (mem_filter.mp he).2)

end OMA.R_arxiv_2003_00622_R1
