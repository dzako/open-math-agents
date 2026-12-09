import OMAStatements.S_mo_285593
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_285593.main := by
  intro C _ S I W e hW diag hdiag swap hswap X f H hH
  refine ⟨⟨fun n => I.obj (X n), fun n => swap (X n) ≫ diag (S.obj (X n)) ≫ I.map (H n)⟩,
    fun b => ⟨⟨fun n => (e b).app (X n), fun n => ?_⟩, fun n => hW b (X n)⟩⟩
  have hnat := (e b).naturality (H n)
  simp only [Functor.id_map] at hnat
  calc S.map ((e b).app (X n)) ≫ swap (X n) ≫ diag (S.obj (X n)) ≫ I.map (H n)
      = (e b).app (S.obj (X n)) ≫ diag (S.obj (X n)) ≫ I.map (H n) := by
        rw [← Category.assoc, hswap]
    _ = (e b).app (S.obj (X n)) ≫ (e b).app (I.obj (S.obj (X n))) ≫ I.map (H n) := by
        rw [← Category.assoc, hdiag, Category.assoc]
    _ = (e b).app (S.obj (X n)) ≫ H n ≫ (e b).app (X (n + 1)) := by
        rw [hnat]
    _ = f b n ≫ (e b).app (X (n + 1)) := by
        rw [← Category.assoc, hH]
