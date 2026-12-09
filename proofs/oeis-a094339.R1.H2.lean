import OMAReductions.R_oeis_a094339_R1

-- Step oeis-a094339.R1.H2: hypothesis H2 of reduction oeis-a094339.R1
-- The step structure of the definition: the candidate set is nonempty because the running sum
-- (or 1 at the start) is an unused positive divisor of the running sum.

namespace OMA.P_oeis_a094339_R1_H2

open OMA.S_oeis_a094339

/-- The candidate set for the next term. -/
def S (l : List ℕ) : Set ℕ := {m : ℕ | 1 ≤ m ∧ m ∉ l ∧ m ∣ l.sum}

theorem mem_S (l : List ℕ) (m : ℕ) : m ∈ S l ↔ 1 ≤ m ∧ m ∉ l ∧ m ∣ l.sum := Iff.rfl

theorem step (k : ℕ) :
    prefixList (k + 1 + 1) = prefixList (k + 1) ++ [sInf (S (prefixList (k + 1)))] := by
  rfl

theorem a_eq (k : ℕ) : a (k + 1 + 1) = sInf (S (prefixList (k + 1))) := by
  unfold a
  rw [step]
  simp

theorem one_eq : prefixList 1 = [2] := by
  rfl

theorem lt_sum : ∀ (l : List ℕ), (∀ x ∈ l, 1 ≤ x) → 2 ≤ l.length → ∀ x ∈ l, x < l.sum := by
  intro l hpos hlen x hx
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
  simp only [List.length_append, List.length_cons] at hlen
  rw [List.sum_append, List.sum_cons]
  rcases s with _ | ⟨y, s⟩
  · rcases t with _ | ⟨z, t⟩
    · simp at hlen
    · have hz := hpos z (by simp)
      simp only [List.sum_cons, List.sum_nil]
      omega
  · have hy := hpos y (by simp)
    simp only [List.sum_cons]
    omega

theorem inv : ∀ k : ℕ, (∀ x ∈ prefixList (k + 1), 1 ≤ x) ∧ (prefixList (k + 1)).length = k + 1 ∧
    (S (prefixList (k + 1))).Nonempty := by
  intro k
  induction k with
  | zero =>
    show (∀ x ∈ prefixList 1, 1 ≤ x) ∧ (prefixList 1).length = 1 ∧ (S (prefixList 1)).Nonempty
    rw [one_eq]
    refine ⟨?_, rfl, ⟨1, ?_⟩⟩
    · intro x hx
      simp at hx
      omega
    · rw [mem_S]
      simp
  | succ k ih =>
    obtain ⟨hpos, hlen, hne⟩ := ih
    have hmem := (mem_S _ _).mp (Nat.sInf_mem hne)
    have hpos' : ∀ x ∈ prefixList (k + 1 + 1), 1 ≤ x := by
      rw [step]
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact hpos x hx
      · rw [List.mem_singleton] at hx
        rw [hx]
        exact hmem.1
    have hlen' : (prefixList (k + 1 + 1)).length = k + 1 + 1 := by
      rw [step, List.length_append, hlen]
      simp
    refine ⟨hpos', hlen', ⟨(prefixList (k + 1 + 1)).sum, ?_⟩⟩
    have hlt := lt_sum (prefixList (k + 1 + 1)) hpos' (by omega)
    have hnil : prefixList (k + 1 + 1) ≠ [] := by
      intro h
      rw [h] at hlen'
      simp at hlen'
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hnil
    have h1 : 1 ≤ (prefixList (k + 1 + 1)).sum := by
      have e1 := hlt y hy
      have e2 := hpos' y hy
      omega
    rw [mem_S]
    refine ⟨h1, ?_, dvd_refl _⟩
    intro hin
    exact lt_irrefl _ (hlt _ hin)

end OMA.P_oeis_a094339_R1_H2

open OMA.S_oeis_a094339 OMA.P_oeis_a094339_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a094339_R1.H2 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hmem := (mem_S _ _).mp (Nat.sInf_mem (inv k).2.2)
  rw [a_eq]
  exact ⟨step k, hmem.2.1, hmem.1, hmem.2.2,
    fun m hm1 hm2 hm3 => Nat.sInf_le ((mem_S _ _).mpr ⟨hm1, hm2, hm3⟩)⟩
