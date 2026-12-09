import OMAStatements.S_mo_107208

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open ComplexShape DerivedCategory

namespace OMAHelp

variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasZeroObject C]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}

lemma xiso_congr (K : HomologicalComplex C c') (e : c.Embedding c') [e.IsRelIff]
    {k₁ k₂ : ι} {j : ι'} (h₁ : e.f k₁ = j) (h₂ : e.f k₂ = j) :
    K.stupidTruncXIso e h₁ = K.stupidTruncXIso e h₂ := by
  obtain rfl := e.injective_f (h₁.trans h₂.symm)
  rfl

lemma xiso_rfl (K : HomologicalComplex C c') (e : c.Embedding c') [e.IsRelIff] (k : ι) :
    K.stupidTruncXIso e (rfl : e.f k = e.f k) = (K.restriction e).extendXIso e rfl :=
  Iso.ext (Category.comp_id _)

lemma trunc_d (K : HomologicalComplex C c') (e : c.Embedding c') [e.IsRelIff] (k l : ι) :
    (K.stupidTrunc e).d (e.f k) (e.f l) =
      (K.stupidTruncXIso e rfl).hom ≫ K.d (e.f k) (e.f l) ≫ (K.stupidTruncXIso e rfl).inv := by
  rw [xiso_rfl, xiso_rfl]
  exact HomologicalComplex.extend_d_eq _ _ rfl rfl

open Classical in
noncomputable def iMap (K : HomologicalComplex C c') (e : c.Embedding c') [e.IsTruncGE] :
    K.stupidTrunc e ⟶ K where
  f j := if h : ∃ k, e.f k = j then (K.stupidTruncXIso e h.choose_spec).hom else 0
  comm' i j hij := by
    by_cases hi : ∃ k, e.f k = i
    · obtain ⟨k, rfl⟩ := hi
      obtain ⟨l, rfl⟩ := e.mem_next hij
      rw [dif_pos ⟨k, rfl⟩, dif_pos ⟨l, rfl⟩, xiso_congr K e _ (rfl : e.f k = e.f k),
        xiso_congr K e _ (rfl : e.f l = e.f l), trunc_d]
      simp
    · rw [dif_neg hi]
      simp only [zero_comp]
      exact ((K.isZero_stupidTrunc_X e i (fun k hk => hi ⟨k, hk⟩)).eq_of_src _ _)

lemma iMap_f (K : HomologicalComplex C c') (e : c.Embedding c') [e.IsTruncGE]
    (k : ι) (j : ι') (h : e.f k = j) : (iMap K e).f j = (K.stupidTruncXIso e h).hom := by
  simp only [iMap]
  rw [dif_pos ⟨k, h⟩, xiso_congr K e _ h]

open Classical in
noncomputable def pMap (K : HomologicalComplex C c') (e : c.Embedding c') [e.IsTruncLE] :
    K ⟶ K.stupidTrunc e where
  f j := if h : ∃ k, e.f k = j then (K.stupidTruncXIso e h.choose_spec).inv else 0
  comm' i j hij := by
    by_cases hj : ∃ k, e.f k = j
    · obtain ⟨l, rfl⟩ := hj
      obtain ⟨k, rfl⟩ := e.mem_prev hij
      rw [dif_pos ⟨k, rfl⟩, dif_pos ⟨l, rfl⟩, xiso_congr K e _ (rfl : e.f k = e.f k),
        xiso_congr K e _ (rfl : e.f l = e.f l), trunc_d]
      simp
    · rw [dif_neg hj]
      simp only [comp_zero]
      exact ((K.isZero_stupidTrunc_X e j (fun k hk => hj ⟨k, hk⟩)).eq_of_tgt _ _)

lemma pMap_f (K : HomologicalComplex C c') (e : c.Embedding c') [e.IsTruncLE]
    (k : ι) (j : ι') (h : e.f k = j) : (pMap K e).f j = (K.stupidTruncXIso e h).inv := by
  simp only [pMap]
  rw [dif_pos ⟨k, h⟩, xiso_congr K e _ h]

end OMAHelp

lemma ses {A : Type*} [Category A] [Abelian A] (X : CochainComplex A ℤ) (q : ℤ) :
    (ShortComplex.mk (OMAHelp.iMap X (embeddingUpIntGE q)) (OMAHelp.pMap X (embeddingUpIntLE (q - 1)))
      (by
        ext j
        by_cases hj : j < q
        · exact (X.isZero_stupidTrunc_X _ j
            ((notMem_range_embeddingUpIntGE_iff q j).2 hj)).eq_of_src _ _
        · exact (X.isZero_stupidTrunc_X _ j
            ((notMem_range_embeddingUpIntLE_iff (q - 1) j).2 (by omega))).eq_of_tgt _ _)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro j
  by_cases hj : j < q
  · have h1 := X.isZero_stupidTrunc_X _ j ((notMem_range_embeddingUpIntGE_iff q j).2 hj)
    have : ∃ k, (embeddingUpIntLE (q - 1)).f k = j := by
      by_contra hc
      push_neg at hc
      have := (notMem_range_embeddingUpIntLE_iff (q - 1) j).1 hc
      omega
    obtain ⟨k, hk⟩ := this
    have hg : IsIso ((OMAHelp.pMap X (embeddingUpIntLE (q - 1))).f j) := by
      rw [OMAHelp.pMap_f X _ k j hk]; infer_instance
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · rw [ShortComplex.exact_iff_mono _ (h1.eq_of_src _ _)]
      exact (inferInstance : Mono ((OMAHelp.pMap X (embeddingUpIntLE (q - 1))).f j))
    · exact ⟨fun _ _ _ => h1.eq_of_tgt _ _⟩
    · exact (inferInstance : Epi ((OMAHelp.pMap X (embeddingUpIntLE (q - 1))).f j))
  · have h3 := X.isZero_stupidTrunc_X _ j
      ((notMem_range_embeddingUpIntLE_iff (q - 1) j).2 (by omega))
    have : ∃ k, (embeddingUpIntGE q).f k = j := by
      by_contra hc
      push_neg at hc
      exact hj ((notMem_range_embeddingUpIntGE_iff q j).1 hc)
    obtain ⟨k, hk⟩ := this
    have hf : IsIso ((OMAHelp.iMap X (embeddingUpIntGE q)).f j) := by
      rw [OMAHelp.iMap_f X _ k j hk]; infer_instance
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · rw [ShortComplex.exact_iff_epi _ (h3.eq_of_tgt _ _)]
      exact (inferInstance : Epi ((OMAHelp.iMap X (embeddingUpIntGE q)).f j))
    · exact (inferInstance : Mono ((OMAHelp.iMap X (embeddingUpIntGE q)).f j))
    · exact ⟨fun _ _ _ => h3.eq_of_src _ _⟩

theorem OMA.solution : type_of% @OMA.S_mo_107208.main := by
  intro A B _ _ _ _ _ _ F _ _ RF _ _ α _ X _ q
  intro tail head
  have hS := ses X (q : ℤ)
  have hT := RF.map_distinguished _ (triangleOfSES_distinguished hS)
  exact ⟨OMAHelp.iMap X _, OMAHelp.pMap X _, fun k j h => OMAHelp.iMap_f X _ k j h,
    fun k j h => OMAHelp.pMap_f X _ k j h, _, hT⟩
