import OMAReductions.R_Erdos855_erdos_855_R1

-- Credit: @Oceanswave
/-! Interval-split prime-counting decomposition `π(x + y) = π(x) + #{p ∈ (x, x + y] | p.Prime}`
and product-filter `atTop ×ˢ atTop` bridge (`Erdos855.erdos_855.R1.H1`). -/

open Filter
open scoped Nat.Prime

private lemma primeCounting_eq_card_Icc (n : ℕ) :
    π n = ((Finset.Icc 1 n).filter Nat.Prime).card := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨hp_lt, hp⟩
    exact ⟨⟨hp.one_le, by omega⟩, hp⟩
  · rintro ⟨⟨_, hp_le⟩, hp⟩
    exact ⟨by omega, hp⟩

theorem OMA.solution : OMA.R_Erdos855_erdos_855_R1.H1 := by
  rintro ⟨N, hN⟩
  rw [Filter.eventually_prod_iff]
  refine ⟨fun x => N ≤ x, eventually_atTop.mpr ⟨N, fun x hx => hx⟩,
    fun y => N ≤ y, eventually_atTop.mpr ⟨N, fun y hy => hy⟩, ?_⟩
  intro x hx y hy
  rw [primeCounting_eq_card_Icc (x + y), primeCounting_eq_card_Icc x, primeCounting_eq_card_Icc y]
  have hsplit : Finset.Icc 1 (x + y) = Finset.Icc 1 x ∪ Finset.Ioc x (x + y) := by
    ext p
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 x) (Finset.Ioc x (x + y)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_Icc] at hp1
    rw [Finset.mem_Ioc] at hp2
    omega
  rw [hsplit, Finset.filter_union,
    Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  exact Nat.add_le_add_left (hN x y hx hy) _
