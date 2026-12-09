import OMAStatements.S_oeis_a236269
import Mathlib

namespace OMA.Aux236269
open OMA.S_oeis_a236269

theorem nxt_spec (L : List ℕ) (hle : ∀ x ∈ L, x ≤ L.headD 0) :
    L.headD 0 < nxt L ∧ ∀ x ∈ L, ∀ y ∈ L, x + nxt L ≠ 2 * y := by
  unfold nxt
  cases hfind : (List.range' (L.headD 0 + 1) (L.headD 0 + 1)).find?
      (fun m => L.all (fun x => L.all (fun y => decide (x + m ≠ 2 * y)))) with
  | none =>
    simp only [Option.getD_none]
    refine ⟨by omega, ?_⟩
    intro x hx y hy
    have h1 := hle y hy
    omega
  | some m =>
    simp only [Option.getD_some]
    have hp := List.find?_some hfind
    have hm := List.mem_of_find?_eq_some hfind
    rw [List.mem_range'_1] at hm
    refine ⟨by omega, ?_⟩
    intro x hx y hy
    simp only [List.all_eq_true, decide_eq_true_eq] at hp
    exact hp x hx y hy

def Inv (L : List ℕ) : Prop :=
  (∀ x ∈ L, x ≤ L.headD 0) ∧ ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, x + z = y + y → x = y

theorem inv_terms : ∀ n, Inv (terms n)
  | 0 => by
    constructor
    · intro x hx
      simp [terms] at hx ⊢
      omega
    · intro x hx y hy z hz h
      simp [terms] at hx hy hz
      omega
  | n + 1 => by
    obtain ⟨hle, hap⟩ := inv_terms n
    obtain ⟨hlt, hsp⟩ := nxt_spec (terms n) hle
    constructor
    · intro x hx
      simp only [terms, List.mem_cons, List.headD_cons] at hx ⊢
      rcases hx with rfl | hx
      · exact le_rfl
      · have h1 := hle x hx
        omega
    · intro x hx y hy z hz h
      simp only [terms, List.mem_cons] at hx hy hz
      rcases hx with rfl | hx
      · rcases hy with rfl | hy
        · rfl
        · rcases hz with rfl | hz
          · have h1 := hle y hy
            omega
          · have h1 := hsp z hz y hy
            omega
      · rcases hy with rfl | hy
        · rcases hz with rfl | hz
          · omega
          · have h1 := hle x hx
            have h2 := hle z hz
            omega
        · rcases hz with rfl | hz
          · have h1 := hsp x hx y hy
            omega
          · exact hap x hx y hy z hz h

theorem s_lt (k : ℕ) : s (k + 1) < s (k + 2) := by
  have h := (nxt_spec (terms k) (inv_terms k).1).1
  show (terms k).headD 0 < (terms (k + 1)).headD 0
  simpa [terms] using h

theorem s_mem (k : ℕ) : s (k + 1) ∈ terms k := by
  show (terms k).headD 0 ∈ terms k
  cases k with
  | zero => simp [terms]
  | succ k => simp [terms]

theorem terms_mono (k j : ℕ) (hkj : k ≤ j) : ∀ x ∈ terms k, x ∈ terms j := by
  induction j, hkj using Nat.le_induction with
  | base => exact fun x hx => hx
  | succ j _ ih =>
    intro x hx
    show x ∈ nxt (terms j) :: terms j
    exact List.mem_cons_of_mem _ (ih x hx)

theorem s_strict (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) : s i < s j := by
  induction j, hij using Nat.le_induction with
  | base =>
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact s_lt k
  | succ j hj ih =>
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact lt_trans ih (s_lt k)

end OMA.Aux236269

open OMA.S_oeis_a236269 OMA.Aux236269 in
theorem OMA.solution : type_of% @OMA.S_oeis_a236269.main := by
  rintro ⟨B, hB⟩
  have hB' : ∀ k, 1 ≤ k → a k ≤ B := fun k hk => hB ⟨k, hk, rfl⟩
  have hB4 : 4 ≤ B := by
    have h := hB' 1 le_rfl
    simpa [a, s, terms] using h
  have hs_le : ∀ k, s k ≤ B * k := by
    intro k
    induction k with
    | zero => simp [s]
    | succ k ih =>
      have h : s (k + 1) - s k ≤ B := hB' (k + 1) (by omega)
      rw [Nat.mul_succ]
      omega
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 1 / ((B : ℝ) + 1) := ⟨_, rfl⟩
  have hε : 0 < ε := by
    rw [hεdef]
    positivity
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = cornersTheoremBound (ε / 3) + 1 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by omega
  have hinj : Set.InjOn s (Finset.Icc 1 M : Finset ℕ) := by
    intro i hi j hj hij
    rw [Finset.coe_Icc, Set.mem_Icc] at hi hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact absurd hij (ne_of_lt (s_strict i j hi.1 h))
    · exact absurd hij.symm (ne_of_lt (s_strict j i hj.1 h))
  have hcard : ((Finset.Icc 1 M).image s).card = M := by
    rw [Finset.card_image_of_injOn hinj]
    simp
  have hsub : (Finset.Icc 1 M).image s ⊆ Finset.range (B * M + 1) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_range]
    have h1 := hs_le i
    have h2 : B * i ≤ B * M := Nat.mul_le_mul_left B hi.2
    omega
  have hmemT : ∀ x ∈ (Finset.Icc 1 M).image s, x ∈ terms M := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [Finset.mem_Icc] at hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact terms_mono k M (by omega) _ (s_mem k)
  have hfree : ThreeAPFree (((Finset.Icc 1 M).image s : Finset ℕ) : Set ℕ) := by
    intro x hx y hy z hz h
    exact (inv_terms M).2 x (hmemT x hx) y (hmemT y hy) z (hmemT z hz) h
  refine roth_3ap_theorem_nat ε hε ?_ ((Finset.Icc 1 M).image s) hsub ?_ hfree
  · have h1 : M ≤ B * M := Nat.le_mul_of_pos_left M (by omega)
    omega
  · rw [hcard, hεdef, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    push_cast
    have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    nlinarith
