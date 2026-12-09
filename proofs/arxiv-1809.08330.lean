import OMAStatements.S_arxiv_1809_08330
import Mathlib

open OMA.S_arxiv_1809_08330 in
theorem OMA.thr_mono {n : ℕ} {α : ℝ} (hα : 0 < α) {a b : ℕ} (h : a ≤ b) :
    threshold n α a ≤ threshold n α b := by
  unfold threshold
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hα.le

open OMA.S_arxiv_1809_08330 in
theorem OMA.thr_nonneg {n : ℕ} {α : ℝ} (hα : 0 < α) (a : ℕ) :
    0 ≤ threshold n α a := by
  unfold threshold
  positivity

open OMA.S_arxiv_1809_08330 in
theorem OMA.mem_elig {n : ℕ} (p : Fin n → ℝ) (α : ℝ) (k : ℕ) :
    k ∈ eligible p α ↔ k ≤ n ∧ k ≤ (below p (threshold n α k)).card := by
  unfold eligible
  rw [Finset.mem_filter, Finset.mem_range]
  omega

open OMA.S_arxiv_1809_08330 in
theorem OMA.le_rc {n : ℕ} (p : Fin n → ℝ) (α : ℝ) (k : ℕ) (h : k ∈ eligible p α) :
    k ≤ rejectionCount p α := by
  unfold rejectionCount
  exact Finset.le_max' _ _ h

open OMA.S_arxiv_1809_08330 in
theorem OMA.rc_mem {n : ℕ} (p : Fin n → ℝ) (α : ℝ) :
    rejectionCount p α ∈ eligible p α := by
  unfold rejectionCount
  exact Finset.max'_mem _ _

open OMA.S_arxiv_1809_08330 in
theorem OMA.key {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (α : ℝ) (hα : α ∈ Set.Ioo 0 1) (i : Fin n) (p0 : Fin n → ℝ)
    (hp0 : p0 = Function.update p i 0) (r rZero : ℕ)
    (hr : r = rejectionCount p α) (hr0 : rZero = rejectionCount p0 α) :
    (p i ≤ threshold n α r ↔ p i ≤ threshold n α rZero) ∧
      (p i ≤ threshold n α rZero ↔ rZero = r) := by
  have hα0 : 0 < α := hα.1
  have hle : ∀ j, p0 j ≤ p j := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [hp0, (hp j).1]
    · simp [hp0, hj]
  have hsub : ∀ t, below p t ⊆ below p0 t := by
    intro t j hj
    simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact (hle j).trans hj
  have hr_mem : r ∈ eligible p α := hr ▸ OMA.rc_mem p α
  have hr0_mem : rZero ∈ eligible p0 α := hr0 ▸ OMA.rc_mem p0 α
  have hrr0 : r ≤ rZero := by
    rw [hr0]
    apply OMA.le_rc
    rw [OMA.mem_elig] at hr_mem ⊢
    exact ⟨hr_mem.1, hr_mem.2.trans (Finset.card_le_card (hsub _))⟩
  -- Claim A
  have hA : p i ≤ threshold n α rZero → rZero = r := by
    intro h
    apply le_antisymm _ hrr0
    rw [hr]
    apply OMA.le_rc
    rw [OMA.mem_elig] at hr0_mem ⊢
    refine ⟨hr0_mem.1, hr0_mem.2.trans (le_of_eq ?_)⟩
    congr 1
    ext j
    simp only [below, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hj : j = i
    · subst hj
      simp only [hp0, Function.update_self]
      exact ⟨fun _ => h, fun _ => OMA.thr_nonneg hα0 _⟩
    · simp [hp0, hj]
  -- Claim B
  have hB : rZero = r → p i ≤ threshold n α r := by
    intro heq
    by_contra hlt
    rw [not_le] at hlt
    have hi : i ∉ below p (threshold n α r) := by
      simp [below]; exact hlt
    have hrn : r < n := by
      rw [OMA.mem_elig] at hr_mem
      rcases lt_or_eq_of_le hr_mem.1 with h | h
      · exact h
      · exfalso
        have hc : (below p (threshold n α r)).card = (Finset.univ : Finset (Fin n)).card := by
          have := Finset.card_le_univ (below p (threshold n α r))
          simp only [Finset.card_univ, Fintype.card_fin] at this ⊢
          omega
        have := Finset.eq_univ_of_card (below p (threshold n α r)) (by simpa using hc)
        exact hi (this ▸ Finset.mem_univ i)
    have hmem : r + 1 ∈ eligible p0 α := by
      rw [OMA.mem_elig]
      refine ⟨hrn, ?_⟩
      have hs : insert i (below p (threshold n α r)) ⊆ below p0 (threshold n α (r+1)) := by
        intro j hj
        rw [Finset.mem_insert] at hj
        rcases hj with hj | hj
        · subst hj
          simp only [below, Finset.mem_filter, Finset.mem_univ, true_and, hp0, Function.update_self]
          exact OMA.thr_nonneg hα0 _
        · have := hsub _ hj
          simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
          exact this.trans (OMA.thr_mono hα0 (Nat.le_succ r))
      have h1 := Finset.card_le_card hs
      rw [Finset.card_insert_of_notMem hi] at h1
      rw [OMA.mem_elig] at hr_mem
      omega
    have := hr0 ▸ OMA.le_rc p0 α _ hmem
    have : r + 1 ≤ r := by
      calc r + 1 ≤ rZero := this
        _ = r := heq
    omega
  have h2 : p i ≤ threshold n α rZero ↔ rZero = r := by
    constructor
    · exact hA
    · intro heq
      have := hB heq
      rw [heq]; exact this
  refine ⟨?_, h2⟩
  constructor
  · intro h
    exact h.trans (OMA.thr_mono hα0 hrr0)
  · intro h
    have heq := hA h
    rw [heq] at h; exact h

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_08330.main := by
  intro n p hp α hα i
  exact OMA.key p hp α hα i _ rfl _ _ rfl rfl
