import OMAStatements.S_mo_412499
import Mathlib

open OMA.S_mo_412499

theorem OMA.upper {n : ℕ} : ∀ (rs : List (Finset (Fin n))) (avail : Finset (Fin n)),
    rs.length ≤ avail.card → checks rs avail + n ≤ 2 * n * (avail.card).factorial := by
  intro rs
  induction rs with
  | nil =>
    intro avail _
    have := Nat.factorial_pos avail.card
    simp only [checks]
    nlinarith
  | cons r rs ih =>
    intro avail hlen
    have hr : r.card ≤ n := by
      have := Finset.card_le_univ r
      simpa using this
    rcases rs with _ | ⟨r', rs'⟩
    · simp only [checks, Finset.sum_const_zero, add_zero]
      have := Nat.factorial_pos avail.card
      nlinarith
    · simp only [List.length_cons] at hlen
      obtain ⟨b, hb⟩ : ∃ b, avail.card = b + 2 := ⟨avail.card - 2, by omega⟩
      set F := (b+1).factorial with hFdef
      have hF : 1 ≤ F := Nat.factorial_pos _
      have hterm : ∀ c ∈ r ∩ avail, checks (r' :: rs') (avail.erase c) + n ≤ 2 * n * F := by
        intro c hc
        have hca : c ∈ avail := (Finset.mem_inter.mp hc).2
        have hcard : (avail.erase c).card = b + 1 := by
          rw [Finset.card_erase_of_mem hca, hb]; rfl
        have := ih (avail.erase c) (by rw [hcard]; simp only [List.length_cons]; omega)
        rwa [hcard] at this
      have hsum : ∑ c ∈ r ∩ avail, (checks (r' :: rs') (avail.erase c) + n)
          ≤ (r ∩ avail).card * (2 * n * F) := by
        have := Finset.sum_le_card_nsmul (r ∩ avail) _ (2 * n * F) hterm
        simpa using this
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum
      have hk : (r ∩ avail).card ≤ b + 2 := by
        rw [← hb]; exact Finset.card_le_card Finset.inter_subset_right
      set S := ∑ c ∈ r ∩ avail, checks (r' :: rs') (avail.erase c)
      set k := (r ∩ avail).card
      have hfac : (avail.card).factorial = (b + 2) * F := by
        rw [hb, hFdef]; exact Nat.factorial_succ (b+1)
      show r.card + S + n ≤ 2 * n * (avail.card).factorial
      rw [hfac]
      obtain ⟨j, hj⟩ : ∃ j, b + 2 = k + j := ⟨b + 2 - k, by omega⟩
      rw [hj]
      have h1 : j * n ≤ j * (2 * n * F) := Nat.mul_le_mul_left _ (by nlinarith)
      nlinarith

theorem OMA.lower {n : ℕ} : ∀ (m : ℕ) (avail : Finset (Fin n)), avail.card = m + 1 →
    n * (m + 1).factorial ≤ checks (List.replicate (m + 1) (Finset.univ : Finset (Fin n))) avail := by
  intro m
  induction m with
  | zero =>
    intro avail _
    simp [checks]
  | succ m ih =>
    intro avail hcard
    rw [List.replicate_succ]
    simp only [checks, Finset.univ_inter, Finset.card_univ, Fintype.card_fin]
    have hterm : ∀ c ∈ avail, n * (m + 1).factorial ≤
        checks (List.replicate (m + 1) (Finset.univ : Finset (Fin n))) (avail.erase c) := by
      intro c hc
      apply ih
      rw [Finset.card_erase_of_mem hc, hcard]; rfl
    have := Finset.card_nsmul_le_sum avail _ (n * (m + 1).factorial) hterm
    rw [smul_eq_mul, hcard] at this
    rw [Nat.factorial_succ (m + 1)]
    nlinarith

theorem OMA.single {n : ℕ} : ∀ (l : List (Fin n)) (avail : Finset (Fin n)), l.Nodup →
    (∀ i ∈ l, i ∈ avail) → checks (l.map fun i => ({i} : Finset (Fin n))) avail = l.length := by
  intro l
  induction l with
  | nil => intro avail _ _; simp [checks]
  | cons i l ih =>
    intro avail hnd hmem
    have hi : i ∈ avail := hmem i (by simp)
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, checks, Finset.card_singleton, List.length_cons]
    rw [Finset.singleton_inter_of_mem hi, Finset.sum_singleton]
    rw [ih (avail.erase i) hnd.2 ?_]
    · omega
    · intro j hj
      rw [Finset.mem_erase]
      exact ⟨fun h => hnd.1 (h ▸ hj), hmem j (by simp [hj])⟩

theorem OMA.sol_aux :
    (∀ n : ℕ, 0 < n →
      (∀ rows : List (Finset (Fin n)), rows.length = n → run rows ≤ 2*n*n.factorial) ∧
      n*n.factorial ≤ run (List.replicate n (Finset.univ : Finset (Fin n))) ∧
      run ((List.finRange n).map fun i => {i}) = n) ∧
    (run ascending = 10 ∧ run ascendingSwap = 7 ∧
      run descending = 70 ∧ run descendingSwap = 72) := by
  refine ⟨fun n hn => ⟨?_, ?_, ?_⟩, by decide, by decide, by decide, by decide⟩
  · intro rows hrows
    have := OMA.upper rows (Finset.univ : Finset (Fin n))
      (by rw [Finset.card_univ, Fintype.card_fin, hrows])
    rw [Finset.card_univ, Fintype.card_fin] at this
    unfold run
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact OMA.lower m Finset.univ (by simp)
  · unfold run
    rw [OMA.single (List.finRange n) Finset.univ (List.nodup_finRange n) (by simp)]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_412499.main := by
  exact OMA.sol_aux
