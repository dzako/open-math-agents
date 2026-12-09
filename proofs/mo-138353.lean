import OMAStatements.S_mo_138353
import Mathlib

namespace OMA.P_mo_138353

open OMA.S_mo_138353

variable {D n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ)

lemma mono {a b : ℕ} (h : a ≤ b) : span_upto M a ≤ span_upto M b :=
  Submodule.span_mono fun _ ⟨l, h1, h2, hP⟩ => ⟨l, h1, h2.trans h, hP⟩

lemma word_mem {N : ℕ} (l : List (Fin n)) (h1 : 1 ≤ l.length) (h2 : l.length ≤ N) :
    (l.map M).prod ∈ span_upto M N :=
  Submodule.subset_span ⟨l, h1, h2, rfl⟩

lemma mul_mem (i : Fin n) {k : ℕ} {x : Matrix (Fin D) (Fin D) ℂ} (hx : x ∈ span_upto M k) :
    M i * x ∈ span_upto M (k + 1) := by
  induction hx using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨l, h1, h2, rfl⟩ := hP
    have := word_mem M (N := k + 1) (i :: l) (by simp) (by simp; omega)
    simpa using this
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ a hx

lemma step {k : ℕ} (h : span_upto M (k + 1) ≤ span_upto M k) :
    span_upto M (k + 2) ≤ span_upto M (k + 1) := by
  apply Submodule.span_le.mpr
  rintro P ⟨l, h1, h2, rfl⟩
  cases l with
  | nil => simp at h1
  | cons i l' =>
    by_cases hl : l'.length = 0
    · exact word_mem M _ (by simp) (by simp [hl])
    · have h3 : (l'.map M).prod ∈ span_upto M (k + 1) :=
        word_mem M l' (by omega) (by simp at h2; omega)
      have h4 := mul_mem M i (h h3)
      simpa using h4

lemma stable {k : ℕ} (h : span_upto M (k + 1) ≤ span_upto M k) :
    ∀ j, span_upto M (k + j) ≤ span_upto M k := by
  have hs : ∀ j, span_upto M (k + j + 1) ≤ span_upto M (k + j) := by
    intro j
    induction j with
    | zero => simpa using h
    | succ j ih =>
      have := step M (k := k + j) ih
      simpa [add_assoc] using this
  intro j
  induction j with
  | zero => simp
  | succ j ih => exact (hs j).trans ih

end OMA.P_mo_138353

open OMA.P_mo_138353 OMA.S_mo_138353 in
theorem OMA.solution : type_of% @OMA.S_mo_138353.main := by
  intro D n M l hl
  by_cases hL : l.length ≤ D ^ 2
  · exact word_mem M l hl hL
  push Not at hL
  -- find a stabilization index `k ≤ D²`
  obtain ⟨k, hk, hstab⟩ : ∃ k ≤ D ^ 2, span_upto M (k + 1) ≤ span_upto M k := by
    by_contra hcon
    push Not at hcon
    have hrank : ∀ k ≤ D ^ 2 + 1, k ≤ Module.finrank ℂ (span_upto M k) := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hlt : span_upto M k < span_upto M (k + 1) :=
          lt_of_le_not_ge (mono M (Nat.le_succ k)) (hcon k (by omega))
        have := Submodule.finrank_lt_finrank_of_lt hlt
        have := ih (by omega)
        omega
    have h1 := hrank (D ^ 2 + 1) le_rfl
    have h2 := Submodule.finrank_le (span_upto M (D ^ 2 + 1))
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at h2
    nlinarith
  have hw : (l.map M).prod ∈ span_upto M l.length := word_mem M l hl le_rfl
  have hle : span_upto M l.length ≤ span_upto M k := by
    have := stable M hstab (l.length - k)
    rwa [show k + (l.length - k) = l.length by omega] at this
  exact mono M hk (hle hw)
