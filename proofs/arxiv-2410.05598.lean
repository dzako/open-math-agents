import OMAStatements.S_arxiv_2410_05598
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_05598.main := by
  intro A B _ _ M unit hinj hstable
  have hmap : ∀ (a : A) (a' : (⊤ : AddSubmonoid A)),
      OMA.S_arxiv_2410_05598.completionMap M (AddLocalization.mk a a') =
        AddLocalization.mk (M a) ⟨M a', AddSubmonoid.mem_top _⟩ := by
    intro a a'
    unfold OMA.S_arxiv_2410_05598.completionMap
    rw [AddLocalization.mk_eq_addMonoidOf_mk', AddSubmonoid.LocalizationMap.map_mk',
      AddLocalization.mk_eq_addMonoidOf_mk']
  intro x y hxy
  induction x using AddLocalization.induction_on with
  | H p =>
  induction y using AddLocalization.induction_on with
  | H q =>
  obtain ⟨a, a'⟩ := p
  obtain ⟨b, b'⟩ := q
  rw [hmap, hmap, AddLocalization.mk_eq_mk_iff, AddLocalization.r_iff_exists] at hxy
  obtain ⟨c, hc⟩ := hxy
  rw [AddLocalization.mk_eq_mk_iff, AddLocalization.r_iff_exists]
  have h1 : ∃ s : B, M ((b' : A) + a) + s = M ((a' : A) + b) + s := by
    refine ⟨(c : B), ?_⟩
    simp only [map_add]
    rw [add_comm _ (c : B), add_comm _ (c : B)]
    exact hc
  obtain ⟨n, hn⟩ := hstable _ _ h1
  refine ⟨⟨n • unit, AddSubmonoid.mem_top _⟩, ?_⟩
  apply hinj
  simp only [map_add, map_nsmul] at hn ⊢
  rw [add_comm (n • M unit), add_comm (n • M unit)]
  simpa [map_add] using hn
