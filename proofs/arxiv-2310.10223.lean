import OMAStatements.S_arxiv_2310_10223
import Mathlib

open OMA.S_arxiv_2310_10223 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_10223.main := by
  intro a x z ha hx hz hA hB hC
  have a12 : a 12 = a 0 := by simpa using ha 0
  have a13 : a 13 = a 1 := by simpa using ha 1
  have a14 : a 14 = a 2 := by simpa using ha 2
  have a15 : a 15 = a 3 := by simpa using ha 3
  have a16 : a 16 = a 4 := by simpa using ha 4
  have a17 : a 17 = a 5 := by simpa using ha 5
  have a18 : a 18 = a 6 := by simpa using ha 6
  have a19 : a 19 = a 7 := by simpa using ha 7
  have a20 : a 20 = a 8 := by simpa using ha 8
  have a21 : a 21 = a 9 := by simpa using ha 9
  have a22 : a 22 = a 10 := by simpa using ha 10
  have a23 : a 23 = a 11 := by simpa using ha 11
  have x12 : x 12 = x 0 := by simpa using hx 0
  have x13 : x 13 = x 1 := by simpa using hx 1
  have x14 : x 14 = x 2 := by simpa using hx 2
  have x15 : x 15 = x 3 := by simpa using hx 3
  have x16 : x 16 = x 4 := by simpa using hx 4
  have x17 : x 17 = x 5 := by simpa using hx 5
  have x18 : x 18 = x 6 := by simpa using hx 6
  have x19 : x 19 = x 7 := by simpa using hx 7
  have x20 : x 20 = x 8 := by simpa using hx 8
  have x21 : x 21 = x 9 := by simpa using hx 9
  have x22 : x 22 = x 10 := by simpa using hx 10
  have x23 : x 23 = x 11 := by simpa using hx 11
  have z3 : z 3 = z 0 := by simpa using hz 0
  have z4 : z 4 = z 1 := by simpa using hz 1
  have z5 : z 5 = z 2 := by simpa using hz 2
  have z6 : z 6 = z 0 := by rw [← z3]; simpa using hz 3
  have z7 : z 7 = z 1 := by rw [← z4]; simpa using hz 4
  have z8 : z 8 = z 2 := by rw [← z5]; simpa using hz 5
  have z9 : z 9 = z 0 := by rw [← z6]; simpa using hz 6
  have z10 : z 10 = z 1 := by rw [← z7]; simpa using hz 7
  have z11 : z 11 = z 2 := by rw [← z8]; simpa using hz 8
  have z12 : z 12 = z 0 := by rw [← z9]; simpa using hz 9
  have z13 : z 13 = z 1 := by rw [← z10]; simpa using hz 10
  have z14 : z 14 = z 2 := by rw [← z11]; simpa using hz 11
  have hA0 := hA 0
  simp only [Int.reduceAdd, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14] at hA0
  have hA1 := hA 1
  simp only [Int.reduceAdd, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14] at hA1
  have hA6 := hA 6
  simp only [Int.reduceAdd, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14] at hA6
  have hA7 := hA 7
  simp only [Int.reduceAdd, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14] at hA7
  have hA11 := hA 11
  simp only [Int.reduceAdd, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14] at hA11
  have hB0 := hB 0
  simp only [Int.reduceAdd, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14] at hB0
  have hB1 := hB 1
  simp only [Int.reduceAdd, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14] at hB1
  have hB4 := hB 4
  simp only [Int.reduceAdd, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14] at hB4
  have hB10 := hB 10
  simp only [Int.reduceAdd, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14] at hB10
  have hB11 := hB 11
  simp only [Int.reduceAdd, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14] at hB11
  constructor
  · simp only [y, Int.reduceAdd, Int.reduceSub, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14]
    linear_combination (a 0 * x 2) * hA0 - (a 0 * x 1) * hB1 + (x 1 * x 4) * hA11 - (x 2 * z 2 - a 2 * x 1 - a 9 * x 3) * hB0 - (x 1 * x 5) * hB11
  · simp only [u, Int.reduceAdd, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14]
    linear_combination (-a 1) * hA6 + a 2 * hA7 + a 7 * hA0 - a 8 * hA1 - x 1 * hB4 + x 7 * hB10
