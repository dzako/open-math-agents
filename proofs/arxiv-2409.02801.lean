import OMAStatements.S_arxiv_2409_02801
import Mathlib

namespace OMA.P_arxiv_2409_02801

open OMA.S_arxiv_2409_02801

/-!
Disproof of the Spin Multipartition Conjecture (`arXiv:2409.02801`, §4) as formalized in
`OMA.S_arxiv_2409_02801.main`.

Counterexample: rank `n = 1` (type `A_2^{(2)}`), `corners = [0]` (highest weight `Λ_0`), and word
`w = [0, 1, 0, 0, 0]`.

- In the Littelmann path model (`crystalWord 1 [0] [0, 1, 0, 0, 0]`), applying `pathStep 1` along
  `[0, 1, 0, 0, 0]` starting from `straight [0]` produces a 4-segment piecewise-linear path with
  breakpoints `0, 1/3, 2/3, 1` ending at weight `Λ_0 - 4α_0 - α_1`, so
  `(crystalWord 1 [0] [0, 1, 0, 0, 0]).isSome = true`.
- In `spinWord 1 [0] [0, 1, 0, 0, 0]`, the intermediate `3`-restricted `3`-strict partitions are
  `[] ↦ [1] ↦ [2] ↦ [2, 1] ↦ [3, 1]`. From `[3, 1]`, the three geometrically addable nodes are
  `(row 0, col 4)` (fails `3`-restrictedness `4 - 1 < 3`), `(row 1, col 2)` (has residue `1 ≠ 0`),
  and `(row 2, col 1)` (fails `3`-strictness `1 = 1` with `1 % 3 ≠ 0`). Thus no addable
  `0`-node exists and `spinWord 1 [0] [0, 1, 0, 0, 0] = none`.
-/

private theorem nodes_0_empty :
    nodes 1 0 0 0 [] = [⟨0, 0, 1, true⟩] := by
  have hinner :
      ((List.range (([]: Partition).length + 1)).flatMap fun row =>
        [true, false].filterMap fun add =>
          let length := ([] : Partition)[row]?.getD 0
          let col := if add then length + 1 else length
          if col != 0 && residue 1 0 (row + 1) col == 0 &&
              valid (2 * 1 + 1) 0 (change [] row add) then some ⟨0, row, col, add⟩
          else none) = ([⟨0, 0, 1, true⟩] : List Node) := by
    decide
  unfold nodes
  rw [hinner, List.mergeSort_singleton]

private theorem nodes_0_1 :
    nodes 1 0 0 0 [1] = [⟨0, 0, 1, false⟩] := by
  have hinner :
      ((List.range ([1].length + 1)).flatMap fun row =>
        [true, false].filterMap fun add =>
          let length := ([1] : Partition)[row]?.getD 0
          let col := if add then length + 1 else length
          if col != 0 && residue 1 0 (row + 1) col == 0 &&
              valid (2 * 1 + 1) 0 (change [1] row add) then some ⟨0, row, col, add⟩
          else none) = ([⟨0, 0, 1, false⟩] : List Node) := by
    decide
  unfold nodes
  rw [hinner, List.mergeSort_singleton]

private theorem nodes_1_1 :
    nodes 1 0 1 0 [1] = [⟨0, 0, 2, true⟩] := by
  have hinner :
      ((List.range ([1].length + 1)).flatMap fun row =>
        [true, false].filterMap fun add =>
          let length := ([1] : Partition)[row]?.getD 0
          let col := if add then length + 1 else length
          if col != 0 && residue 1 0 (row + 1) col == 1 &&
              valid (2 * 1 + 1) 0 (change [1] row add) then some ⟨0, row, col, add⟩
          else none) = ([⟨0, 0, 2, true⟩] : List Node) := by
    decide
  unfold nodes
  rw [hinner, List.mergeSort_singleton]

private theorem nodes_0_2 :
    nodes 1 0 0 0 [2] = [⟨0, 1, 1, true⟩] := by
  have hinner :
      ((List.range ([2].length + 1)).flatMap fun row =>
        [true, false].filterMap fun add =>
          let length := ([2] : Partition)[row]?.getD 0
          let col := if add then length + 1 else length
          if col != 0 && residue 1 0 (row + 1) col == 0 &&
              valid (2 * 1 + 1) 0 (change [2] row add) then some ⟨0, row, col, add⟩
          else none) = ([⟨0, 1, 1, true⟩] : List Node) := by
    decide
  unfold nodes
  rw [hinner, List.mergeSort_singleton]

private theorem nodes_0_21 :
    nodes 1 0 0 0 [2, 1] = [⟨0, 1, 1, false⟩, ⟨0, 0, 3, true⟩] := by
  have hinner :
      ((List.range ([2, 1].length + 1)).flatMap fun row =>
        [true, false].filterMap fun add =>
          let length := ([2, 1] : Partition)[row]?.getD 0
          let col := if add then length + 1 else length
          if col != 0 && residue 1 0 (row + 1) col == 0 &&
              valid (2 * 1 + 1) 0 (change [2, 1] row add) then some ⟨0, row, col, add⟩
          else none) = ([⟨0, 0, 3, true⟩, ⟨0, 1, 1, false⟩] : List Node) := by
    decide
  unfold nodes
  rw [hinner, List.mergeSort.eq_3]
  simp [List.mergeSort_singleton]

private theorem nodes_0_31 :
    nodes 1 0 0 0 [3, 1] = [⟨0, 0, 3, false⟩] := by
  have hinner :
      ((List.range ([3, 1].length + 1)).flatMap fun row =>
        [true, false].filterMap fun add =>
          let length := ([3, 1] : Partition)[row]?.getD 0
          let col := if add then length + 1 else length
          if col != 0 && residue 1 0 (row + 1) col == 0 &&
              valid (2 * 1 + 1) 0 (change [3, 1] row add) then some ⟨0, row, col, add⟩
          else none) = ([⟨0, 0, 3, false⟩] : List Node) := by
    decide
  unfold nodes
  rw [hinner, List.mergeSort_singleton]

private theorem doubleZero_0_21 :
    doubleZero 1 0 [2] ⟨0, 1, 1, true⟩ = false := by
  unfold doubleZero
  dsimp only
  have hch : change [2] 1 true = [2, 1] := rfl
  rw [hch, nodes_0_21]
  decide

private theorem doubleZero_0_2_rev :
    doubleZero 1 0 [2, 1] ⟨0, 1, 1, false⟩ = false := by
  unfold doubleZero
  dsimp only
  have hch : change [2, 1] 1 false = [2] := rfl
  rw [hch, nodes_0_2]
  decide

private theorem doubleZero_0_31 :
    doubleZero 1 0 [2, 1] ⟨0, 0, 3, true⟩ = false := by
  unfold doubleZero
  dsimp only
  have hch : change [2, 1] 0 true = [3, 1] := rfl
  rw [hch, nodes_0_31]
  decide

private theorem doubleZero_0_31_rev :
    doubleZero 1 0 [3, 1] ⟨0, 0, 3, false⟩ = false := by
  unfold doubleZero
  dsimp only
  have hch : change [3, 1] 0 false = [2, 1] := rfl
  rw [hch, nodes_0_21]
  decide

private theorem spinWord_ce :
    spinWord 1 [0] [0, 1, 0, 0, 0] = none := by
  have hs0 : spinStep (completeSignature 1 [0]) 0 [[]] = some [[1]] := by
    simp [spinStep, completeSignature, doubleZero, nodes_0_empty, nodes_0_1, reduce, applyNode,
      change]
  have hs1 : spinStep (completeSignature 1 [0]) 1 [[1]] = some [[2]] := by
    simp [spinStep, completeSignature, nodes_1_1, reduce, applyNode, change]
  have hs2 : spinStep (completeSignature 1 [0]) 0 [[2]] = some [[2, 1]] := by
    simp [spinStep, completeSignature, nodes_0_2, doubleZero_0_21, reduce, applyNode, change]
  have hs3 : spinStep (completeSignature 1 [0]) 0 [[2, 1]] = some [[3, 1]] := by
    simp [spinStep, completeSignature, nodes_0_21, doubleZero_0_2_rev, doubleZero_0_31,
      reduce, applyNode, change]
  have hs4 : spinStep (completeSignature 1 [0]) 0 [[3, 1]] = none := by
    simp [spinStep, completeSignature, nodes_0_31, doubleZero_0_31_rev, reduce]
  change word (spinStep (completeSignature 1 [0])) [[]] [0, 1, 0, 0, 0] = none
  simp only [word, List.foldl_cons, List.foldl_nil, Option.bind_some, hs0, hs1, hs2, hs3, hs4]

private theorem root_1_0_0 : root 1 0 0 = 2 := by norm_num [root, cartan]
private theorem root_1_0_1 : root 1 0 1 = -1 := by norm_num [root, cartan]
private theorem root_1_1_0 : root 1 1 0 = -4 := by norm_num [root, cartan]
private theorem root_1_1_1 : root 1 1 1 = 2 := by norm_num [root, cartan]

private theorem pathStep_step0 :
    ∃ z0 z1, pathStep 1 0 (straight [0]) = some [(0, z0), (1, z1)] ∧
      z0 0 = 0 ∧ z0 1 = 0 ∧ z1 0 = -1 ∧ z1 1 = 1 := by
  dsimp only [pathStep, straight, Bind.bind, Option.bind]
  have hc0 : (↑(List.count 0 [0]) : ℚ) = 1 := by norm_num
  have hc1 : (↑(List.count 1 [0]) : ℚ) = 0 := by norm_num
  have h10 : ((1 : ℚ) == 0) = false := by simp
  have h00 : ((0 : ℚ) == 0) = true := by simp
  norm_num [hc0, List.head?, List.getLast?, List.foldl, List.reverse, List.reverseAux,
    List.find?, h10, h00, List.zip, List.zipWith, List.drop, min_def, Pure.pure]
  norm_num [splitPath]
  refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
  norm_num [hc0, hc1, root_1_0_0, root_1_0_1]

private theorem pathStep_step1 (z0 z1 : Point)
    (hz00 : z0 0 = 0) (hz01 : z0 1 = 0) (hz10 : z1 0 = -1) (hz11 : z1 1 = 1) :
    ∃ a0 a1, pathStep 1 1 [(0, z0), (1, z1)] = some [(0, a0), (1, a1)] ∧
      a0 0 = 0 ∧ a1 0 = 3 := by
  dsimp only [pathStep, Bind.bind, Option.bind]
  have h10 : ((1 : ℚ) == 0) = false := by simp
  have h00 : ((0 : ℚ) == 0) = true := by simp
  norm_num [hz01, hz11, List.head?, List.getLast?, List.foldl, List.reverse, List.reverseAux,
    List.find?, h10, h00, List.zip, List.zipWith, List.drop, min_def, Pure.pure]
  norm_num [splitPath]
  refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
  norm_num [hz00, hz10, hz11, root_1_1_0]

private theorem pathStep_step2 (a0 a1 : Point)
    (ha00 : a0 0 = 0) (ha10 : a1 0 = 3) :
    ∃ b0 b1 b2, pathStep 1 0 [(0, a0), (1, a1)] = some [(0, b0), (1 / 3, b1), (1, b2)] ∧
      b0 0 = 0 ∧ b1 0 = -1 ∧ b2 0 = 1 := by
  dsimp only [pathStep, Bind.bind, Option.bind]
  have h30 : ((3 : ℚ) == 0) = false := by simp
  have h00 : ((0 : ℚ) == 0) = true := by simp
  norm_num [ha00, ha10, List.head?, List.getLast?, List.foldl, List.reverse, List.reverseAux,
    List.find?, h30, h00, List.zip, List.zipWith, List.drop, min_def, Pure.pure]
  norm_num [splitPath]
  refine ⟨_, _, _, ⟨rfl, rfl, rfl⟩, ?_⟩
  norm_num [ha00, ha10, interp, root_1_0_0]

private theorem pathStep_step3 (b0 b1 b2 : Point)
    (hb00 : b0 0 = 0) (hb10 : b1 0 = -1) (hb20 : b2 0 = 1) :
    ∃ c0 c1 c2 c3, pathStep 1 0 [(0, b0), (1 / 3, b1), (1, b2)] =
      some [(0, c0), (1 / 3, c1), (2 / 3, c2), (1, c3)] ∧
      c0 0 = 0 ∧ c1 0 = -1 ∧ c2 0 = -2 ∧ c3 0 = -1 := by
  dsimp only [pathStep, Bind.bind, Option.bind]
  have h1m1 : ((1 : ℚ) == -1) = false := by simp; norm_num
  have hm1 : ((-1 : ℚ) == -1) = true := by simp
  have hd : decide ((1 / 3 : ℚ) ≤ 1 / 3) = true := by simp
  norm_num [hb00, hb10, hb20, List.head?, List.getLast?, List.foldl, List.reverse, List.reverseAux,
    List.find?, h1m1, hm1, List.zip, List.zipWith, List.drop, hd, min_def, Pure.pure]
  norm_num [splitPath]
  refine ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  norm_num [hb00, hb10, hb20, interp, root_1_0_0]

private theorem pathStep_step4 (c0 c1 c2 c3 : Point)
    (hc00 : c0 0 = 0) (hc10 : c1 0 = -1) (hc20 : c2 0 = -2) (hc30 : c3 0 = -1) :
    (pathStep 1 0 [(0, c0), (1 / 3, c1), (2 / 3, c2), (1, c3)]).isSome = true := by
  dsimp only [pathStep, Bind.bind, Option.bind]
  have hm1m2 : ((-1 : ℚ) == -2) = false := by simp
  have hm2 : ((-2 : ℚ) == -2) = true := by simp
  have hd : decide ((2 / 3 : ℚ) ≤ 2 / 3) = true := by simp
  norm_num [hc00, hc10, hc20, hc30, List.head?, List.getLast?, List.foldl, List.reverse,
    List.reverseAux, List.find?, hm1m2, hm2, List.zip, List.zipWith, List.drop, hd, min_def,
    Pure.pure]

private theorem crystalWord_ce_isSome :
    (crystalWord 1 [0] [0, 1, 0, 0, 0]).isSome = true := by
  simp only [crystalWord, Option.isSome_map]
  rcases pathStep_step0 with ⟨z0, z1, hs0, hz00, hz01, hz10, hz11⟩
  rcases pathStep_step1 z0 z1 hz00 hz01 hz10 hz11 with ⟨a0, a1, hs1, ha00, ha10⟩
  rcases pathStep_step2 a0 a1 ha00 ha10 with ⟨b0, b1, b2, hs2, hb00, hb10, hb20⟩
  rcases pathStep_step3 b0 b1 b2 hb00 hb10 hb20 with ⟨c0, c1, c2, c3, hs3, hc00, hc10, hc20, hc30⟩
  have hs4 := pathStep_step4 c0 c1 c2 c3 hc00 hc10 hc20 hc30
  simpa only [word, List.foldl_cons, List.foldl_nil, Option.bind_some, hs0, hs1, hs2, hs3] using hs4

end OMA.P_arxiv_2409_02801

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2409_02801.main) := by
  intro hmain
  have h0 := hmain 1 (by decide) [0] (by decide) (by decide) (by decide)
  have hword := h0.1 [0, 1, 0, 0, 0] (by simp [OMA.S_arxiv_2409_02801.validWord])
  rw [OMA.P_arxiv_2409_02801.spinWord_ce, OMA.P_arxiv_2409_02801.crystalWord_ce_isSome] at hword
  simp at hword
