import OMAStatements.S_mo_159370
import Mathlib

/-!
# Disproof of linear/lexicographic characterization of big-O classes (`mo-159370`)

Two sequences `a, b : ℕ → ℕ` diverging to `∞` can be mutually incomparable under
big-O dominance: define `a n = (n + 1)^2` on even `n` and `n + 1` on odd `n`, and
`b n = n + 1` on even `n` and `(n + 1)^2` on odd `n`. Neither `a = O(b)` nor
`b = O(a)` holds, whereas any order-preserving and order-reflecting map into a
linearly ordered space `Lex (ι → ℝ)` (for well-ordered `ι`) would force `leO a b`
or `leO b a`.
-/

open Filter Asymptotics

namespace OMA.P_mo_159370

open OMA.S_mo_159370

private def aFun (n : ℕ) : ℕ :=
  if Even n then (n + 1) ^ 2 else n + 1

private def bFun (n : ℕ) : ℕ :=
  if Even n then n + 1 else (n + 1) ^ 2

private lemma ge_id_aFun (n : ℕ) : n ≤ aFun n := by
  dsimp [aFun]
  split_ifs <;> nlinarith

private lemma ge_id_bFun (n : ℕ) : n ≤ bFun n := by
  dsimp [bFun]
  split_ifs <;> nlinarith

private def seqA : Seq :=
  ⟨aFun, Filter.tendsto_atTop.2 fun N =>
    Filter.eventually_atTop.2 ⟨N, fun n hn => le_trans hn (ge_id_aFun n)⟩⟩

private def seqB : Seq :=
  ⟨bFun, Filter.tendsto_atTop.2 fun N =>
    Filter.eventually_atTop.2 ⟨N, fun n hn => le_trans hn (ge_id_bFun n)⟩⟩

private lemma not_leO_A_B : ¬ leO seqA seqB := by
  intro h
  rw [leO, Asymptotics.isBigO_iff] at h
  obtain ⟨C, hC⟩ := h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hC
  let k : ℕ := max N (Nat.ceil C + 1)
  have hle : N ≤ 2 * k := by omega
  have hev : Even (2 * k) := ⟨k, by omega⟩
  have hbound := hN (2 * k) hle
  have ha : seqA.1 (2 * k) = (2 * k + 1) ^ 2 := by simp [seqA, aFun, hev]
  have hb : seqB.1 (2 * k) = 2 * k + 1 := by simp [seqB, bFun, hev]
  rw [ha, hb] at hbound
  push_cast at hbound
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hbound
  have hC_lt : C < 2 * (k : ℝ) + 1 := by
    have h1 : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
    have h2 : (Nat.ceil C + 1 : ℕ) ≤ k := le_max_right _ _
    have h3 : ((Nat.ceil C + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2
    push_cast at h3
    linarith
  have hpos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  nlinarith

private lemma not_leO_B_A : ¬ leO seqB seqA := by
  intro h
  rw [leO, Asymptotics.isBigO_iff] at h
  obtain ⟨C, hC⟩ := h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hC
  let k : ℕ := max N (Nat.ceil C + 1)
  have hle : N ≤ 2 * k + 1 := by omega
  have hodd : ¬ Even (2 * k + 1) := by
    rintro ⟨m, hm⟩
    omega
  have hbound := hN (2 * k + 1) hle
  have ha : seqA.1 (2 * k + 1) = 2 * k + 1 + 1 := by simp [seqA, aFun, hodd]
  have hb : seqB.1 (2 * k + 1) = (2 * k + 1 + 1) ^ 2 := by simp [seqB, bFun, hodd]
  rw [ha, hb] at hbound
  push_cast at hbound
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hbound
  have hC_lt : C < 2 * (k : ℝ) + 1 + 1 := by
    have h1 : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
    have h2 : (Nat.ceil C + 1 : ℕ) ≤ k := le_max_right _ _
    have h3 : ((Nat.ceil C + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2
    push_cast at h3
    linarith
  have hpos : (0 : ℝ) < 2 * (k : ℝ) + 1 + 1 := by positivity
  nlinarith

private lemma refute_main :
    ¬ ∃ (ι : Type) (_ : LinearOrder ι) (_ : WellFoundedLT ι) (φ : Seq → Lex (ι → ℝ)),
        Function.Surjective φ ∧ ∀ a b, (leO a b ↔ φ a ≤ φ b) := by
  rintro ⟨ι, _, _, φ, _, hiff⟩
  rcases le_total (φ seqA) (φ seqB) with h | h
  · exact not_leO_A_B ((hiff seqA seqB).2 h)
  · exact not_leO_B_A ((hiff seqB seqA).2 h)

end OMA.P_mo_159370

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159370.main) :=
  OMA.P_mo_159370.refute_main
