import OMAStatements.S_mo_257153
import Mathlib

open OMA.S_mo_257153

theorem OMA.mo257153_toDense {s : BinString} {U : Set BinString} (h : Cover s U) :
    DenseCover s U := by
  induction h with
  | mem hs =>
    intro t ht
    exact ⟨t, List.prefix_refl t, _, hs, ht⟩
  | down hst _ ih =>
    intro t' ht'
    exact ih t' (hst.trans ht')
  | ax f _ ih =>
    intro t ht
    obtain ⟨w, hw, u, hu, huw⟩ := ih t ht (f.val t) (List.prefix_refl _)
    exact ⟨w, (f.property t ht).trans hw, u, hu, huw⟩

theorem OMA.mo257153_ofDense {s : BinString} {U : Set BinString} (h : DenseCover s U) :
    Cover s U := by
  classical
  let f : BinString → BinString := fun t =>
    if ht : s <+: t then (h t ht).choose else t
  have hf : ∀ t, s <+: t → t <+: f t := by
    intro t ht
    simp only [f, dif_pos ht]
    exact (h t ht).choose_spec.1
  apply Cover.ax ⟨f, hf⟩
  intro t ht
  show Cover (f t) U
  simp only [f, dif_pos ht]
  obtain ⟨_, u, hu, huw⟩ := (h t ht).choose_spec
  exact Cover.down huw (Cover.mem hu)

theorem OMA.mo257153_incomp (t w : BinString) (h1 : t ++ [true] <+: w) (h2 : t ++ [false] <+: w) :
    False := by
  obtain ⟨r1, hr1⟩ := h1
  obtain ⟨r2, hr2⟩ := h2
  rw [← hr2, List.append_assoc, List.append_assoc] at hr1
  have := List.append_cancel_left hr1
  simp at this

theorem OMA.solution : type_of% @OMA.S_mo_257153.main := by
  have hiff : ∀ s U, Cover s U ↔ DenseCover s U :=
    fun s U => ⟨OMA.mo257153_toDense, OMA.mo257153_ofDense⟩
  refine ⟨hiff, ?_, ?_, ?_, ?_, ?_⟩
  · intro s U V hs hU
    apply OMA.mo257153_ofDense
    intro t ht
    obtain ⟨w, hw, u, hu, huw⟩ := OMA.mo257153_toDense hs t ht
    obtain ⟨w', hw', v, hv, hvw⟩ := OMA.mo257153_toDense (hU u hu) w huw
    exact ⟨w', hw.trans hw', v, hv, hvw⟩
  · intro s t U hts ht
    apply OMA.mo257153_ofDense
    intro t' ht'
    obtain ⟨w, hw, u, hu, huw⟩ := OMA.mo257153_toDense ht t' (hts.trans ht')
    exact ⟨w, hw, w, ⟨u, hu, ht'.trans hw, huw⟩, List.prefix_refl w⟩
  · intro s hs
    obtain ⟨w, -, u, hu, -⟩ := OMA.mo257153_toDense hs s (List.prefix_refl s)
    exact hu
  · intro s _
    trivial
  · rintro ⟨P, hP0, hPdir, hPcov⟩
    let U : Set BinString := {w | w ∉ P}
    have hd : DenseCover [] U := by
      intro t _
      by_cases htP : t ∈ P
      · by_cases h1 : t ++ [true] ∈ P
        · have h2 : t ++ [false] ∉ P := by
            intro h2
            obtain ⟨w, -, hw1, hw2⟩ := hPdir _ _ h1 h2
            exact OMA.mo257153_incomp t w hw1 hw2
          exact ⟨t ++ [false], List.prefix_append t _, _, h2, List.prefix_refl _⟩
        · exact ⟨t ++ [true], List.prefix_append t _, _, h1, List.prefix_refl _⟩
      · exact ⟨t, List.prefix_refl t, t, htP, List.prefix_refl t⟩
    obtain ⟨u, huP, huU⟩ := hPcov [] U hP0 (OMA.mo257153_ofDense hd)
    exact huU huP
