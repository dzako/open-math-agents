import OMAStatements.S_arxiv_2309_16872

open OMA.S_arxiv_2309_16872

private lemma inner_starProjection_eq {n : ℕ} (W : Submodule ℝ (Space n))
    (x w : Space n) (hw : w ∈ W) :
    inner ℝ (W.starProjection x) w = inner ℝ x w := by
  have hmem : x - W.starProjection x ∈ Wᗮ := W.sub_starProjection_mem_orthogonal x
  have hzero : inner ℝ w (x - W.starProjection x) = 0 := hmem w hw
  rw [inner_sub_right, sub_eq_zero] at hzero
  simpa only [real_inner_comm] using hzero.symm

private lemma mem_exposedFace_proj_iff {n : ℕ} (K : Set (Space n))
    (W : Submodule ℝ (Space n)) {x w : Space n} (hx : x ∈ K) (hw : w ∈ W) :
    W.starProjection x ∈ exposedFace (W.starProjection '' K) w ↔
      x ∈ exposedFace K w := by
  simp only [exposedFace, Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨_, hmax⟩
    refine ⟨hx, fun y hy => ?_⟩
    have h := hmax (W.starProjection y) ⟨y, hy, rfl⟩
    rwa [inner_starProjection_eq W y w hw, inner_starProjection_eq W x w hw] at h
  · rintro ⟨_, hmax⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro z ⟨y, hy, rfl⟩
    rw [inner_starProjection_eq W y w hw, inner_starProjection_eq W x w hw]
    exact hmax y hy

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_16872.main := by
  intro n K _ _ _ W u hu _ P
  ext v
  simp only [Set.mem_inter_iff, SetLike.mem_coe, normalCone, Set.mem_setOf_eq]
  refine and_congr_right fun hv => ?_
  constructor
  · intro hsub x hx
    have h1 : W.starProjection x ∈ exposedFace P u :=
      (mem_exposedFace_proj_iff K W hx.1 hu).mpr hx
    exact (mem_exposedFace_proj_iff K W hx.1 hv).mp (hsub h1)
  · intro hsub z hz
    rcases hz.1 with ⟨x, hxK, rfl⟩
    have hx : x ∈ exposedFace K u :=
      (mem_exposedFace_proj_iff K W hxK hu).mp hz
    exact (mem_exposedFace_proj_iff K W hxK hv).mpr (hsub hx)
