import OMAStatements.S_arxiv_1905_05723
import Mathlib

open OMA.S_arxiv_1905_05723

def Wf (m : ℕ) (lam : ℕ → ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, f (lam i + (m - 1 - i))

lemma shift_part (m k : ℕ) (lam : ℕ → ℕ) (h : IsPartitionIn m k lam) :
    IsPartitionIn m k (seidelShift m k lam) := by
  obtain ⟨ha, h0, hz⟩ := h
  unfold seidelShift
  split_ifs with hl
  · refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      have := ha hij
      dsimp only
      split_ifs <;> omega
    · dsimp only
      split_ifs <;> omega
    · intro i hi
      dsimp only
      rw [if_neg (by omega)]
  · refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      exact ha (by omega)
    · have := ha (show 0 ≤ 0 + 1 from Nat.zero_le _)
      dsimp only
      omega
    · intro i hi
      exact hz (i + 1) (by omega)

lemma Wf_shift (m k : ℕ) (lam : ℕ → ℕ) (h : IsPartitionIn m k lam) (f : ℕ → ℕ) :
    Wf m (seidelShift m k lam) f = Wf m lam (fun x => f ((x + 1) % (m + k))) := by
  obtain ⟨ha, h0, hz⟩ := h
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Wf]
  unfold Wf seidelShift
  split_ifs with hl
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h1 := ha (Nat.zero_le i)
    dsimp only
    rw [if_pos hi']
    congr 1
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hk : lam 0 = k := by omega
    rw [Finset.sum_range_succ, Finset.sum_range_succ' _ m']
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have h1 : lam (i + 1) ≤ lam 0 := ha (Nat.zero_le _)
      dsimp only
      congr 1
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · dsimp only
      have := hz (m' + 1) (by omega)
      have e : (lam 0 + (m' + 1 - 1 - 0) + 1) % (m' + 1 + k) = 0 := by
        rw [hk, show k + (m' + 1 - 1 - 0) + 1 = m' + 1 + k by omega]
        exact Nat.mod_self _
      rw [e, this]
      congr 1
      omega

lemma iter_part (m k : ℕ) (lam : ℕ → ℕ) (h : IsPartitionIn m k lam) (p : ℕ) :
    IsPartitionIn m k ((seidelShift m k)^[p] lam) := by
  induction p with
  | zero => simpa using h
  | succ p ih =>
    rw [Function.iterate_succ_apply']
    exact shift_part m k _ ih

lemma Wf_iter (m k : ℕ) (lam : ℕ → ℕ) (h : IsPartitionIn m k lam) (p : ℕ) :
    ∀ f : ℕ → ℕ, Wf m ((seidelShift m k)^[p] lam) f = Wf m lam (fun x => f ((x + p) % (m + k))) := by
  induction p with
  | zero =>
    intro f
    simp only [Function.iterate_zero, id_eq, add_zero]
    unfold Wf
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h1 := h.1 (Nat.zero_le i)
    have h2 := h.2.1
    congr 1
    rw [Nat.mod_eq_of_lt (by omega)]
  | succ p ih =>
    intro f
    rw [Function.iterate_succ_apply', Wf_shift m k _ (iter_part m k lam h p), ih]
    unfold Wf
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only
    rw [Nat.mod_add_mod, show lam i + (m - 1 - i) + p + 1 = lam i + (m - 1 - i) + (p + 1) by omega]

lemma size_Wf (m : ℕ) (lam : ℕ → ℕ) :
    size m lam + ∑ i ∈ Finset.range m, i = Wf m lam id := by
  unfold Wf size
  simp only [id]
  rw [Finset.sum_add_distrib]
  congr 1
  exact (Finset.sum_range_reflect (fun j => j) m).symm

lemma modsum (n x : ℕ) (hx : x < n) :
    ∑ p ∈ Finset.range n, (x + p) % n = ∑ r ∈ Finset.range n, r := by
  have key : ∀ y, y < 2 * n → y % n = if y < n then y else y - n := by
    intro y hy
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  apply Finset.sum_nbij' (fun p => (x + p) % n) (fun r => (r + n - x) % n)
  · intro a ha
    have := Finset.mem_range.mp ha
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  · intro a ha
    have := Finset.mem_range.mp ha
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  · intro a ha
    have := Finset.mem_range.mp ha
    try simp only
    rw [key (x + a) (by omega)]
    split_ifs with h
    · rw [key (x + a + n - x) (by omega)]
      split_ifs <;> omega
    · rw [key (x + a - n + n - x) (by omega)]
      split_ifs <;> omega
  · intro a ha
    have := Finset.mem_range.mp ha
    try simp only
    rw [key (a + n - x) (by omega)]
    split_ifs with h
    · rw [key (x + (a + n - x)) (by omega)]
      split_ifs <;> omega
    · rw [key (x + (a + n - x - n)) (by omega)]
      split_ifs <;> omega
  · intro a ha
    rfl

lemma total (m k : ℕ) (lam : ℕ → ℕ) (h : IsPartitionIn m k lam) :
    (∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] lam) : ℕ) +
      (m + k) * ∑ i ∈ Finset.range m, i =
    m * ∑ r ∈ Finset.range (m + k), r := by
  have h1 : ∀ p, size m ((seidelShift m k)^[p] lam) + ∑ i ∈ Finset.range m, i =
      ∑ i ∈ Finset.range m, (lam i + (m - 1 - i) + p) % (m + k) := by
    intro p
    rw [size_Wf, Wf_iter m k lam h p]
    rfl
  have h2 : ∑ p ∈ Finset.range (m + k), (size m ((seidelShift m k)^[p] lam) +
      ∑ i ∈ Finset.range m, i) =
      ∑ p ∈ Finset.range (m + k), ∑ i ∈ Finset.range m, (lam i + (m - 1 - i) + p) % (m + k) :=
    Finset.sum_congr rfl (fun p _ => h1 p)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at h2
  rw [h2, Finset.sum_comm]
  have : ∀ i ∈ Finset.range m,
      ∑ p ∈ Finset.range (m + k), (lam i + (m - 1 - i) + p) % (m + k) =
        ∑ r ∈ Finset.range (m + k), r := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h3 := h.1 (Nat.zero_le i)
    have h4 := h.2.1
    exact modsum _ _ (by omega)
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]

lemma lemma16 (m k : ℕ) (lam : ℕ → ℕ) (h : IsPartitionIn m k lam) :
    ((∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] lam) : ℕ) : ℚ) =
      1 / 2 * k * m * (m + k) := by
  have ht := total m k lam h
  have hT := Finset.sum_range_id_mul_two m
  have hR := Finset.sum_range_id_mul_two (m + k)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [size]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hT' : ((∑ i ∈ Finset.range (m' + 1), i : ℕ) : ℚ) * 2 = (m' + 1) * m' := by
    exact_mod_cast hT
  have hR' : ((∑ i ∈ Finset.range (m' + 1 + k), i : ℕ) : ℚ) * 2 = (m' + 1 + k) * (m' + k) := by
    have : m' + 1 + k - 1 = m' + k := by omega
    rw [this] at hR
    exact_mod_cast hR
  have ht' : ((∑ p ∈ Finset.range (m' + 1 + k), size (m' + 1) ((seidelShift (m' + 1) k)^[p] lam) : ℕ) : ℚ) +
      ((m' + 1 + k : ℕ) : ℚ) * ((∑ i ∈ Finset.range (m' + 1), i : ℕ) : ℚ) =
      ((m' + 1 : ℕ) : ℚ) * ((∑ r ∈ Finset.range (m' + 1 + k), r : ℕ) : ℚ) := by
    exact_mod_cast ht
  push_cast at ht' hT' hR' ⊢
  linear_combination ht' + (-((m' : ℚ) + 1 + k) / 2) * hT' + (((m' : ℚ) + 1) / 2) * hR'

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_05723.main := by
  intro m k
  refine ⟨fun lam h => lemma16 m k lam h, ?_⟩
  intro lam mu hl hm hlt
  by_contra hcon
  push Not at hcon
  have e1 := lemma16 m k lam hl
  have e2 := lemma16 m k mu hm
  have e3 : ∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] mu) =
      ∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] lam) := by
    have : ((∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] mu) : ℕ) : ℚ) =
      ((∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] lam) : ℕ) : ℚ) := by
      rw [e1, e2]
    exact_mod_cast this
  have e4 := (Finset.sum_eq_sum_iff_of_le (fun p _ => hcon p)).mp e3
  have e5 := e4 0 (by
    rw [Finset.mem_range]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp [size] at hlt
    · omega)
  simp at e5
  omega
