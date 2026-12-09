import OMAStatements.S_mse_2494916
import Mathlib

open OMA.S_mse_2494916

private def p0 : P := ⟨![0,1,2,3,4], ![0,1,2,3,4], by decide, by decide⟩
private def p1 : P := ⟨![0,1,3,4,2], ![0,1,4,2,3], by decide, by decide⟩
private def p2 : P := ⟨![0,2,1,4,3], ![0,2,1,4,3], by decide, by decide⟩
private def p3 : P := ⟨![0,3,1,2,4], ![0,2,3,1,4], by decide, by decide⟩
private def p4 : P := ⟨![0,4,1,3,2], ![0,2,4,3,1], by decide, by decide⟩
private def p5 : P := ⟨![1,0,2,4,3], ![1,0,2,4,3], by decide, by decide⟩
private def p6 : P := ⟨![1,2,0,3,4], ![2,0,1,3,4], by decide, by decide⟩
private def p7 : P := ⟨![1,3,0,4,2], ![2,0,4,1,3], by decide, by decide⟩
private def p8 : P := ⟨![1,4,0,2,3], ![2,0,3,4,1], by decide, by decide⟩
private def p9 : P := ⟨![2,0,1,3,4], ![1,2,0,3,4], by decide, by decide⟩
private def p10 : P := ⟨![2,1,0,4,3], ![2,1,0,4,3], by decide, by decide⟩
private def p11 : P := ⟨![2,3,0,1,4], ![2,3,0,1,4], by decide, by decide⟩
private def p12 : P := ⟨![2,4,0,3,1], ![2,4,0,3,1], by decide, by decide⟩
private def p13 : P := ⟨![3,0,1,4,2], ![1,2,4,0,3], by decide, by decide⟩
private def p14 : P := ⟨![3,1,0,2,4], ![2,1,3,0,4], by decide, by decide⟩
private def p15 : P := ⟨![3,2,0,4,1], ![2,4,1,0,3], by decide, by decide⟩
private def p16 : P := ⟨![3,4,0,1,2], ![2,3,4,0,1], by decide, by decide⟩
private def p17 : P := ⟨![4,0,1,2,3], ![1,2,3,4,0], by decide, by decide⟩
private def p18 : P := ⟨![4,1,0,3,2], ![2,1,4,3,0], by decide, by decide⟩
private def p19 : P := ⟨![4,2,0,1,3], ![2,3,1,4,0], by decide, by decide⟩
private def p20 : P := ⟨![4,3,0,2,1], ![2,4,3,1,0], by decide, by decide⟩
private def p21 : P := ⟨![0,1,4,2,3], ![0,1,3,4,2], by decide, by decide⟩
private def p22 : P := ⟨![1,0,3,2,4], ![1,0,3,2,4], by decide, by decide⟩
private def p23 : P := ⟨![1,0,4,3,2], ![1,0,4,3,2], by decide, by decide⟩
private def p24 : P := ⟨![2,0,3,4,1], ![1,4,0,2,3], by decide, by decide⟩
private def p25 : P := ⟨![2,0,4,1,3], ![1,3,0,4,2], by decide, by decide⟩
private def p26 : P := ⟨![0,2,3,1,4], ![0,3,1,2,4], by decide, by decide⟩
private def p27 : P := ⟨![3,0,2,1,4], ![1,3,2,0,4], by decide, by decide⟩
private def p28 : P := ⟨![0,2,4,3,1], ![0,4,1,3,2], by decide, by decide⟩
private def p29 : P := ⟨![4,0,2,3,1], ![1,4,2,3,0], by decide, by decide⟩
private def p30 : P := ⟨![3,0,4,2,1], ![1,4,3,0,2], by decide, by decide⟩
private def p31 : P := ⟨![0,3,2,4,1], ![0,4,2,1,3], by decide, by decide⟩
private def p32 : P := ⟨![4,0,3,1,2], ![1,3,4,2,0], by decide, by decide⟩

def OMA.W2494916 : List (OMA.S_mse_2494916.P × OMA.S_mse_2494916.P) := [
  (p0, p0),
  (p1, p2),
  (p1, p3),
  (p1, p4),
  (p1, p5),
  (p1, p6),
  (p1, p7),
  (p1, p8),
  (p1, p9),
  (p1, p10),
  (p1, p11),
  (p1, p12),
  (p1, p13),
  (p1, p14),
  (p1, p15),
  (p1, p16),
  (p1, p17),
  (p1, p18),
  (p1, p19),
  (p1, p20),
  (p21, p5),
  (p21, p6),
  (p21, p7),
  (p21, p8),
  (p21, p9),
  (p21, p11),
  (p21, p12),
  (p21, p13),
  (p21, p15),
  (p21, p16),
  (p21, p17),
  (p21, p19),
  (p21, p20),
  (p2, p5),
  (p2, p22),
  (p2, p23),
  (p2, p9),
  (p2, p24),
  (p2, p25),
  (p26, p5),
  (p26, p22),
  (p26, p9),
  (p26, p25),
  (p26, p27),
  (p26, p17),
  (p28, p5),
  (p28, p23),
  (p28, p9),
  (p28, p24),
  (p28, p13),
  (p28, p29),
  (p3, p24),
  (p3, p30),
  (p3, p29),
  (p31, p5),
  (p31, p27),
  (p31, p29),
  (p4, p25),
  (p4, p27),
  (p4, p32)]
set_option maxRecDepth 100000 in
theorem OMA.key2494916 : ∀ g : OMA.S_mse_2494916.P, Equiv.Perm.sign g = 1 → ∃ ab ∈ OMA.W2494916, ab.1*ab.2*ab.1⁻¹*ab.2⁻¹ = g := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem OMA.keyS2494916 : ∀ ab ∈ OMA.W2494916, Equiv.Perm.sign ab.1 = 1 ∧ Equiv.Perm.sign ab.2 = 1 := by
  decide +kernel
theorem OMA.solution : type_of% @OMA.S_mse_2494916.main := by
  intro g hg
  obtain ⟨ab, hab, h⟩ := OMA.key2494916 g hg
  exact ⟨ab.1, ab.2, (OMA.keyS2494916 ab hab).1, (OMA.keyS2494916 ab hab).2, h⟩
