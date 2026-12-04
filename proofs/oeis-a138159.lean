import OMAStatements.S_oeis_a138159
import Mathlib

/-! Proof. (1) An occurrence `i < j < k` of 321 is determined by its middle position `j` together with
a position `i < j` with `p i > p j` (counted by `L[j]`) and a position `k > j` with `p k < p j`
(counted by `R[j]`); grouping the occurrences by `j` gives `Σ_j L[j] R[j]`.
(2) Split the `i` positions left of `i` by whether their value is below `p i`: `i = A + L[i]`, where
`A` counts the left positions with smaller value. Split the `p i` positions whose value is below
`p i` (a bijection onto the values `< p i`) by side: `p i = A + R[i]`. Hence `R[i] + i = p i + L[i]`,
and adding one to positions and values gives the stated form. -/

namespace OMA.P138159

open OMA.S_oeis_a138159

theorem part1 {n : ℕ} (p : Equiv.Perm (Fin n)) : occ321 p = ∑ i, L p i * R p i := by
  classical
  unfold occ321
  rw [Finset.card_eq_sum_card_fiberwise (f := fun t : Fin n × Fin n × Fin n => t.2.1)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [L, R, ← Finset.card_product]
  refine Finset.card_bij' (fun t _ => (t.1, t.2.2)) (fun x _ => (x.1, j, x.2)) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨a, b, c⟩ := t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨⟨h1, h2, h3, h4⟩, hj⟩ := ht
    subst hj
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨h1, h4⟩, ⟨h2, h3⟩⟩
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨⟨h1, h4⟩, ⟨h2, h3⟩⟩ := hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨h1, h2, h3, h4⟩, by trivial⟩
  · intro t ht
    obtain ⟨a, b, c⟩ := t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [ht.2]
  · intro x _
    rfl

theorem part2 {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    R p i + i.val = (p i).val + L p i := by
  classical
  have hlt : (Finset.univ.filter (fun j : Fin n => j < i)).card = i.val := by
    have h : (Finset.univ.filter (fun j : Fin n => j < i)) = Finset.Iio i := by
      ext j; simp
    rw [h, Fin.card_Iio]
  have hp : (Finset.univ.filter (fun j : Fin n => p j < p i)).card = (p i).val := by
    have h : (Finset.univ.filter (fun j : Fin n => p j < p i)).map p.toEmbedding =
        Finset.Iio (p i) := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact hj
      · intro hx
        exact ⟨p.symm x, by simpa using hx, by simp⟩
    rw [← Finset.card_map p.toEmbedding, h, Fin.card_Iio]
  have hs1 : (Finset.univ.filter (fun j : Fin n => j < i)).card =
      (Finset.univ.filter (fun j : Fin n => j < i ∧ p j < p i)).card + L p i := by
    rw [L, ← Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun j : Fin n => j < i)) (fun j => p j < p i),
      Finset.filter_filter, Finset.filter_filter]
    congr 2
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hj, hn⟩
      refine ⟨hj, lt_of_le_of_ne (not_lt.mp hn) ?_⟩
      intro he
      exact (ne_of_lt hj) (p.injective he.symm)
    · rintro ⟨hj, hl⟩
      exact ⟨hj, not_lt.mpr hl.le⟩
  have hs2 : (Finset.univ.filter (fun j : Fin n => p j < p i)).card =
      (Finset.univ.filter (fun j : Fin n => j < i ∧ p j < p i)).card + R p i := by
    rw [R, ← Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun j : Fin n => p j < p i)) (fun j => j < i),
      Finset.filter_filter, Finset.filter_filter]
    congr 2
    · ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_comm
    · ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hp', hn⟩
        refine ⟨lt_of_le_of_ne (not_lt.mp hn) ?_, hp'⟩
        rintro rfl
        exact lt_irrefl _ hp'
      · rintro ⟨hj, hp'⟩
        exact ⟨hp', not_lt.mpr hj.le⟩
  omega

end OMA.P138159

open OMA.S_oeis_a138159 OMA.P138159 in
theorem OMA.solution : type_of% @OMA.S_oeis_a138159.main := by
  intro n p
  refine ⟨part1 p, fun i => ?_⟩
  have := part2 p i
  omega
