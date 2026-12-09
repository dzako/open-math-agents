import OMAStatements.S_arxiv_2609_31907
import Mathlib

theorem dg_central {G : Type} [Group G] (a b c : G)
    (hgen : Subgroup.closure ({a, b, c} : Set G) = ⊤) (t : G)
    (ht : ∀ g ∈ ({a, b, c} : Set G), g * t = t * g) : t ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  intro g
  have hg : g ∈ Subgroup.closure ({a, b, c} : Set G) := by rw [hgen]; trivial
  have hle : Subgroup.closure ({a, b, c} : Set G) ≤ Subgroup.centralizer ({t} : Set G) := by
    refine (Subgroup.closure_le _).mpr ?_
    intro u hu
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    rw [hh]; exact (ht u hu).symm
  exact ((Subgroup.mem_centralizer_iff.mp (hle hg)) t (by simp)).symm

theorem dg_final {G : Type} [Group G] (a b c : G)
    (hgen : Subgroup.closure ({a, b, c} : Set G) = ⊤)
    (hba : b * a = a * b) (hca : c * a = a * c) (hbc : b * c = c * b) :
    ∀ x y : G, x * y = y * x := by
  have hZ : Subgroup.closure ({a, b, c} : Set G) ≤ Subgroup.center G := by
    refine (Subgroup.closure_le _).mpr ?_
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rw [SetLike.mem_coe]
    rcases hu with hu | hu | hu
    · rw [hu]
      apply dg_central a b c hgen
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg | hg <;> rw [hg] <;>
        first | exact hba | exact hba.symm | exact hca | exact hca.symm | exact hbc | exact hbc.symm
    · rw [hu]
      apply dg_central a b c hgen
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg | hg <;> rw [hg] <;>
        first | exact hba | exact hba.symm | exact hca | exact hca.symm | exact hbc | exact hbc.symm
    · rw [hu]
      apply dg_central a b c hgen
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg | hg <;> rw [hg] <;>
        first | exact hba | exact hba.symm | exact hca | exact hca.symm | exact hbc | exact hbc.symm
  intro u v
  have hu : u ∈ Subgroup.closure ({a, b, c} : Set G) := by rw [hgen]; trivial
  exact ((Subgroup.mem_center_iff.mp (hZ hu)) v).symm

theorem dg_core {G : Type} [Group G] (a b c : G) (h1 : b * c = a * a) (h2 : c * a = b * b)
    (h3 : a * b = c * c)
    (hgen : Subgroup.closure ({a, b, c} : Set G) = ⊤)
    (ha : a ∈ Subgroup.closure ({a * c * b, b * a * c, c * b * a} : Set G)) :
    ∀ x y : G, x * y = y * x := by
  have e1 : a * (a * c * b) = (b * a * c) * a := by
    calc a * (a * c * b) = (a * a) * c * b := by group
      _ = (b * c) * c * b := by rw [h1]
      _ = b * (c * c) * b := by group
      _ = b * (a * b) * b := by rw [h3]
      _ = b * a * (b * b) := by group
      _ = b * a * (c * a) := by rw [h2]
      _ = (b * a * c) * a := by group
  have e2 : a * (b * a * c) = (c * b * a) * a := by
    calc a * (b * a * c) = (a * b) * a * c := by group
      _ = (c * c) * a * c := by rw [h3]
      _ = c * (c * a) * c := by group
      _ = c * (b * b) * c := by rw [h2]
      _ = c * b * (b * c) := by group
      _ = c * b * (a * a) := by rw [h1]
      _ = (c * b * a) * a := by group
  have e3 : a * (c * b * a) = (a * c * b) * a := by group
  have e4 : b * (a * c * b) = (b * a * c) * b := by group
  have e5 : c * (b * a * c) = (c * b * a) * c := by group
  have hy : b * a * c = a * (a * c * b) * a⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]; exact e1.symm
  have xy1 : (a * c * b) * (b * a * c) = a * a * (b * b) * (c * c) := by
    calc (a * c * b) * (b * a * c) = a * c * (b * b) * a * c := by group
      _ = a * c * (c * a) * a * c := by rw [h2]
      _ = a * (c * c) * a * a * c := by group
      _ = a * (a * b) * a * a * c := by rw [h3]
      _ = a * a * b * (a * a) * c := by group
      _ = a * a * b * (b * c) * c := by rw [h1]
      _ = a * a * (b * b) * c * c := by group
      _ = a * a * (b * b) * (c * c) := by group
  have xy2 : (b * a * c) * (a * c * b) = a * a * (b * b) * (c * c) := by
    calc (b * a * c) * (a * c * b) = a * (a * c * b) * a⁻¹ * (a * c * b) := by rw [← hy]
      _ = a * a * c * (b * c) * b := by group
      _ = a * a * c * (a * a) * b := by rw [h1]
      _ = a * a * (c * a) * (a * b) := by group
      _ = a * a * (b * b) * (c * c) := by rw [h2, h3]
  have exy : (a * c * b) * (b * a * c) = (b * a * c) * (a * c * b) := by rw [xy1, xy2]
  generalize a * c * b = x at *
  generalize b * a * c = y at *
  generalize c * b * a = z at *
  have eyz : y * z = z * y := by
    apply mul_right_cancel (b := a)
    calc y * z * a = y * (z * a) := by group
      _ = y * (a * y) := by rw [e2]
      _ = (y * a) * y := by group
      _ = (a * x) * y := by rw [e1]
      _ = a * (x * y) := by group
      _ = a * (y * x) := by rw [exy]
      _ = (a * y) * x := by group
      _ = z * a * x := by rw [e2]
      _ = z * (a * x) := by group
      _ = z * (y * a) := by rw [e1]
      _ = z * y * a := by group
  have ezx : z * x = x * z := by
    apply mul_right_cancel (b := a)
    calc z * x * a = z * (x * a) := by group
      _ = z * (a * z) := by rw [e3]
      _ = (z * a) * z := by group
      _ = (a * y) * z := by rw [e2]
      _ = a * (y * z) := by group
      _ = a * (z * y) := by rw [eyz]
      _ = (a * z) * y := by group
      _ = (x * a) * y := by rw [e3]
      _ = x * (a * y) := by group
      _ = x * (z * a) := by rw [e2]
      _ = x * z * a := by group
  have hS : Subgroup.closure ({x, y, z} : Set G) ≤ Subgroup.centralizer ({x, y, z} : Set G) := by
    refine (Subgroup.closure_le _).mpr ?_
    intro g hg
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro h hh
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg hh
    rcases hg with hg | hg | hg <;> rcases hh with hh | hh | hh <;> rw [hg, hh] <;>
      first | rfl | exact exy | exact exy.symm | exact eyz | exact eyz.symm | exact ezx | exact ezx.symm
  have hc := hS ha
  rw [Subgroup.mem_centralizer_iff] at hc
  have hxa : x * a = a * x := hc x (by simp)
  have hya : y * a = a * y := hc y (by simp)
  have hxy2 : x = y := mul_right_cancel (hxa.trans e1)
  have hyz2 : y = z := mul_right_cancel (hya.trans e2)
  subst hxy2
  subst hyz2
  have hb : Subgroup.closure ({x, x, x} : Set G) ≤ Subgroup.centralizer ({b} : Set G) := by
    refine (Subgroup.closure_le _).mpr ?_
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hg
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    rw [hh, hg]; exact e4
  have hcc : Subgroup.closure ({x, x, x} : Set G) ≤ Subgroup.centralizer ({c} : Set G) := by
    refine (Subgroup.closure_le _).mpr ?_
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hg
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    rw [hh, hg]; exact e5
  have hba : b * a = a * b := (Subgroup.mem_centralizer_iff.mp (hb ha)) b (by simp)
  have hca : c * a = a * c := (Subgroup.mem_centralizer_iff.mp (hcc ha)) c (by simp)
  have haab : a * a * b = b * (a * a) := by
    calc a * a * b = a * (a * b) := by group
      _ = a * (b * a) := by rw [hba]
      _ = (a * b) * a := by group
      _ = (b * a) * a := by rw [hba]
      _ = b * (a * a) := by group
  have hcb : c * b = a * a := by
    calc c * b = b⁻¹ * (b * c) * b := by group
      _ = b⁻¹ * (a * a) * b := by rw [h1]
      _ = b⁻¹ * (a * a * b) := by group
      _ = b⁻¹ * (b * (a * a)) := by rw [haab]
      _ = a * a := by group
  have hbc : b * c = c * b := by rw [h1, hcb]
  exact dg_final a b c hgen hba hca hbc

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31907.main := by
  intro G _ a b c h1 h2 h3 hgen hH
  simp only [pow_two] at h1 h2 h3
  rcases hH with h | h | h
  · exact dg_core a b c h1 h2 h3 hgen h
  · have hg : Subgroup.closure ({b, c, a} : Set G) = ⊤ := by
      rw [← hgen]; congr 1; ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hs : ({a * c * b, b * a * c, c * b * a} : Set G) = {b * a * c, c * b * a, a * c * b} := by
      ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hs] at h
    exact dg_core b c a h2 h3 h1 hg h
  · have hg : Subgroup.closure ({c, a, b} : Set G) = ⊤ := by
      rw [← hgen]; congr 1; ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hs : ({a * c * b, b * a * c, c * b * a} : Set G) = {c * b * a, a * c * b, b * a * c} := by
      ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hs] at h
    exact dg_core c a b h3 h1 h2 hg h
