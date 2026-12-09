import OMAStatements.S_mo_445443
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_445443.main := by
  intro X Y Z _ _ _ f g h hf hg hh
  have he : Topology.IsEmbedding (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 => h (f p.1, g p.2)) :=
    hh.comp (hf.prodMap hg)
  exact ⟨he, isCompact_range he.continuous⟩
