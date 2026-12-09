import OMAReductions.R_oeis_a036685_R1

/- The finite step of reduction #153437 for the single-heap positions in Grundy's game
(OEIS A036685). The table is verified against the mex recursion on every heap through 400. -/

namespace GrundyCertificate

-- Byte n of this numeral stores the proposed value at heap n, least significant byte first.
private def table : ℕ := 0x0302050302050302000302000304000304070304070c040205040205040205030205030005030005080003040203080205010205010200010205010c00010c000110000110020110020110020103021003020e03000d03020d03020d01020d01020d01020d01020d01050d01050d010500010e00010e0001030204030004030004030004030204030204030204030204030204030504030504030504030502030502010502010502010a020403020403020403020403020403020403020403020403020403020403050403050a03050c03050c03070803070803070c030705030705030805030802030b02030b02030b02030b0203080203060203060203060203040208040208040205040205040205040205040205030205030205030205030205030205030205030205030205030205030407030407030407030402050402050402030402030402030402030402030402030102030102050102000102000104050104050104050104020104020104020103020104000304000304000304020301020301020001020001020001000000

private def value (n : ℕ) : ℕ := (table >>> (8 * n)) % 256

private def options (n : ℕ) : List ℕ :=
  (List.range ((n - 1) / 2)).map fun j => value (j+1) ^^^ value (n-(j+1))

private def valid (n : ℕ) : Bool :=
  let moves := options n
  decide (value n ∉ moves) && (List.range (value n)).all moves.contains

private theorem options_iff {n k : ℕ} : k ∈ options n ↔
    ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ a+b=n ∧ value a ^^^ value b = k := by
  simp only [options, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, hk⟩
    exact ⟨j+1, n-(j+1), by omega, by omega, by omega, hk⟩
  · rintro ⟨a,b,ha,hab,heq,hk⟩
    refine ⟨a-1, by omega, ?_⟩
    rwa [show a-1+1 = a by omega, show n-a = b by omega]

-- Separate the kernel computations to keep each certificate small.
private def block (i : ℕ) : Prop := ∀ j : Fin 20, i*20+j.val ≤ 400 → valid (i*20+j.val) = true
private instance (i : ℕ) : Decidable (block i) := inferInstanceAs (Decidable (∀ j : Fin 20, i*20+j.val ≤ 400 → valid (i*20+j.val) = true))
set_option maxHeartbeats 1000000 in
section
set_option maxRecDepth 5000 in
section
private theorem block0 : block 0 := by decide +kernel
private theorem block1 : block 1 := by decide +kernel
private theorem block2 : block 2 := by decide +kernel
private theorem block3 : block 3 := by decide +kernel
private theorem block4 : block 4 := by decide +kernel
private theorem block5 : block 5 := by decide +kernel
private theorem block6 : block 6 := by decide +kernel
private theorem block7 : block 7 := by decide +kernel
private theorem block8 : block 8 := by decide +kernel
private theorem block9 : block 9 := by decide +kernel
private theorem block10 : block 10 := by decide +kernel
private theorem block11 : block 11 := by decide +kernel
private theorem block12 : block 12 := by decide +kernel
private theorem block13 : block 13 := by decide +kernel
private theorem block14 : block 14 := by decide +kernel
private theorem block15 : block 15 := by decide +kernel
private theorem block16 : block 16 := by decide +kernel
private theorem block17 : block 17 := by decide +kernel
private theorem block18 : block 18 := by decide +kernel
private theorem block19 : block 19 := by decide +kernel
private theorem block20 : block 20 := by decide +kernel

private theorem checked (n : ℕ) (hn : n ≤ 400) : valid n = true := by
  have blocks (i : ℕ) (hi : i ≤ 20) : block i := by
    interval_cases i <;> first | assumption | exact block0 | exact block1 | exact block2 | exact block3 | exact block4 | exact block5 | exact block6 | exact block7 | exact block8 | exact block9 | exact block10 | exact block11 | exact block12 | exact block13 | exact block14 | exact block15 | exact block16 | exact block17 | exact block18 | exact block19 | exact block20
  have h := blocks (n/20) (by omega) ⟨n%20, by omega⟩
  simpa only [show n/20*20+n%20 = n by omega] using h (by dsimp; omega)

private theorem correct (g : ℕ → ℕ) (hg : OMA.S_oeis_a036685.IsGrundyFunction g)
    (n : ℕ) (hn : n ≤ 400) : g n = value n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := checked n hn
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, List.contains_iff_mem] at h
    rw [hg n]
    apply IsLeast.csInf_eq
    constructor
    · intro a b ha hab heq he
      apply h.1
      exact options_iff.mpr ⟨a,b,ha,hab,heq,by rwa [ih a (by omega) (by omega),
        ih b (by omega) (by omega)] at he⟩
    · intro k hk
      by_contra! hlt
      obtain ⟨a,b,ha,hab,heq,he⟩ := options_iff.mp (h.2 k hlt)
      exact hk a b ha hab heq (by rwa [ih a (by omega) (by omega), ih b (by omega) (by omega)])

private theorem zeros : ∀ n : Fin 401, (value n.val = 0 ↔ n.val ∈ ({0, 1, 2, 4, 7, 10, 20, 23, 26, 50, 53, 270, 273, 276, 282, 285, 288,
      316, 334, 337, 340, 346, 359, 362, 365, 386, 389, 392, 566, 630, 633, 636, 639, 673, 676,
      682, 685, 923, 926, 929, 932, 1222} : Set ℕ)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  decide +kernel
end
end


end GrundyCertificate

open GrundyCertificate

theorem OMA.solution : OMA.R_oeis_a036685_R1.H1 := by
  intro g hg n hn
  rw [correct g hg n hn]
  exact zeros ⟨n, by omega⟩
