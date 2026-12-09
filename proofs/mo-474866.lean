import OMAStatements.S_mo_474866
import Mathlib

open Matrix
open scoped Matrix.Norms.Operator

namespace OMA

open OMA.S_mo_474866

def sc {n : ℕ} (c : ℝ) (a : Coeff n) : Coeff n :=
  ⟨c • a.val, fun i j => by simp [a.2 i j]⟩

def zc (n : ℕ) : Coeff n := ⟨0, fun _ _ => rfl⟩

theorem lower_sc {n : ℕ} (c : ℝ) (a : Coeff n) : lower (sc c a) = c • lower a := by
  simp [lower, sc, fromBlocks_smul]

theorem upper_sc {n : ℕ} (c : ℝ) (a : Coeff n) : upper (sc c a) = c • upper a := by
  simp [upper, sc, fromBlocks_smul]

theorem lower_zc (n : ℕ) : lower (zc n) = 0 := by
  simp [lower, zc]

theorem upper_zc (n : ℕ) : upper (zc n) = 0 := by
  simp [upper, zc]

theorem word_append {n : ℕ} (h : ℝ) (L1 L2 : List (Pair n)) :
    word h (L1 ++ L2) = word h L1 * word h L2 := by
  simp [word, List.map_append, List.prod_append]

theorem word_cons {n : ℕ} (h : ℝ) (p : Pair n) (L : List (Pair n)) :
    word h (p :: L) = (NormedSpace.exp (h • lower p.1) * NormedSpace.exp (h • upper p.2)) * word h L := by
  simp [word]

theorem word_nil {n : ℕ} (h : ℝ) : word h ([] : List (Pair n)) = 1 := by
  simp [word]

theorem word_replicate {n : ℕ} (h : ℝ) (m : ℕ) (p : Pair n) :
    word h (List.replicate m p) =
      (NormedSpace.exp (h • lower p.1) * NormedSpace.exp (h • upper p.2)) ^ m := by
  simp [word, List.map_replicate, List.prod_replicate]

theorem exp_split {n : ℕ} (h : ℝ) (m : ℕ) (hm : m ≠ 0) (X : Big n) :
    NormedSpace.exp (h • ((1 / (m : ℝ)) • X)) ^ m = NormedSpace.exp (h • X) := by
  rw [← Matrix.exp_nsmul]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_comm, smul_smul]
  have : (m : ℝ) * (1 / (m : ℝ)) = 1 := by
    field_simp
  rw [smul_smul, mul_assoc, this, mul_one]

theorem piece_word {n : ℕ} (h : ℝ) (m : ℕ) (hm : m ≠ 0) (p : Pair n) :
    word h (List.replicate m (sc (1 / (m : ℝ)) p.1, zc n) ++
      List.replicate m (zc n, sc (1 / (m : ℝ)) p.2)) =
    NormedSpace.exp (h • lower p.1) * NormedSpace.exp (h • upper p.2) := by
  rw [word_append, word_replicate, word_replicate]
  simp only [lower_sc, upper_sc, lower_zc, upper_zc, smul_zero, NormedSpace.exp_zero,
    mul_one, one_mul]
  rw [exp_split h m hm, exp_split h m hm]

theorem flat_word {n : ℕ} (h : ℝ) (m : ℕ) (hm : m ≠ 0) (L : List (Pair n)) :
    word h (L.flatMap (fun p => List.replicate m (sc (1 / (m : ℝ)) p.1, zc n) ++
      List.replicate m (zc n, sc (1 / (m : ℝ)) p.2))) = word h L := by
  induction L with
  | nil => simp [word]
  | cons p L ih =>
    rw [List.flatMap_cons, word_append, piece_word h m hm, ih, word_cons]

theorem bound_exists {n : ℕ} (L : List (Pair n)) :
    ∃ M : ℝ, ∀ p ∈ L, ‖lower p.1‖ ≤ M ∧ ‖upper p.2‖ ≤ M := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons q L ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨max M (max ‖lower q.1‖ ‖upper q.2‖), ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_right _ _)⟩
    · obtain ⟨h1, h2⟩ := hM p hp
      exact ⟨le_max_of_le_left h1, le_max_of_le_left h2⟩

end OMA

open OMA.S_mo_474866 OMA

theorem OMA.solution : type_of% @OMA.S_mo_474866.main := by
  intro n _ A B C h _ _ L hf ε hε
  obtain ⟨M, hM⟩ := bound_exists L
  obtain ⟨N, hN⟩ := exists_nat_gt (M / ε)
  set m : ℕ := N + 1 with hmdef
  have hm : m ≠ 0 := Nat.succ_ne_zero N
  have hmpos : (0 : ℝ) < m := by positivity
  have hmgt : M / ε < m := by
    have : (N : ℝ) < m := by simp [hmdef]
    linarith
  have hMlt : M < ε * m := by
    rw [div_lt_iff₀ hε] at hmgt
    linarith
  have key : ∀ X : Big n, ‖X‖ ≤ M → ‖(1 / (m : ℝ)) • X‖ < ε := by
    intro X hX
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [one_div, inv_mul_lt_iff₀ hmpos]
    linarith
  refine ⟨L.flatMap (fun p => List.replicate m (sc (1 / (m : ℝ)) p.1, zc n) ++
      List.replicate m (zc n, sc (1 / (m : ℝ)) p.2)), ?_, ?_⟩
  · rw [flat_word h m hm, hf]
  · intro p hp
    rw [List.mem_flatMap] at hp
    obtain ⟨q, hq, hp⟩ := hp
    obtain ⟨h1, h2⟩ := hM q hq
    rcases List.mem_append.mp hp with hp | hp
    · rw [List.eq_of_mem_replicate hp]
      simp only [lower_sc, upper_zc, norm_zero]
      exact ⟨key _ h1, hε⟩
    · rw [List.eq_of_mem_replicate hp]
      simp only [upper_sc, lower_zc, norm_zero]
      exact ⟨hε, key _ h2⟩
