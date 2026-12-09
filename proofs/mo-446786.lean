import OMAStatements.S_mo_446786

namespace OMA.S_mo_446786
section
open Set MeasureTheory
abbrev Cant := ℕ → Bool
end
end OMA.S_mo_446786

namespace OMA.S_mo_446786
section
open Set MeasureTheory
def readRow (n : ℕ) (p : Cant) : Cant := fun k => p (Nat.pair n k)
end
end OMA.S_mo_446786

namespace OMA.S_mo_446786
section
open Set MeasureTheory
theorem cont_readRow (n : ℕ) : Continuous (readRow n) := by
  exact continuous_pi fun k => continuous_apply (Nat.pair n k)
end
end OMA.S_mo_446786

namespace OMA.S_mo_446786
section
open Set MeasureTheory
theorem readRow_encode (f : ℕ → Cant) : ∃ p, ∀ n, readRow n p = f n := by
  refine ⟨fun k => f k.unpair.1 k.unpair.2, ?_⟩
  intro n
  funext k
  simp [readRow]
end
end OMA.S_mo_446786

open Set MeasureTheory

theorem OMA.S_mo_446786.locallyBorel_of_measurable
    {X : Type*} [TopologicalSpace X] (μ : @Measure X (borel X)) {E : Set X}
    (hE : @MeasurableSet X (borel X) E) : LocallyBorel μ E := by
  intro A hA hμ
  exact hE.inter hA

theorem OMA.S_mo_446786.measurable_of_locallyBorel_of_measure_lt_top
    {X : Type*} [TopologicalSpace X] (μ : @Measure X (borel X)) {E : Set X}
    (hE : LocallyBorel μ E) (hμ : μ Set.univ < ⊤) :
    @MeasurableSet X (borel X) E := by
  simpa using hE Set.univ MeasurableSet.univ hμ

namespace OMA.S_mo_446786
section
open Set MeasureTheory
theorem locallyBorel_inter
    {X : Type*} [TopologicalSpace X]
    (μ : @Measure X (borel X)) {E A : Set X}
    (hE : LocallyBorel μ E)
    (hA : @MeasurableSet X (borel X) A) (hμ : μ A < ⊤) :
    @MeasurableSet X (borel X) (E ∩ A) := by
  exact hE A hA hμ
end
end OMA.S_mo_446786

open MeasureTheory Set

theorem OMA.S_mo_446786.countable_fst_open {D C : Type*} [TopologicalSpace D] [DiscreteTopology D] [TopologicalSpace C]
    [MeasurableSpace (D × C)] [BorelSpace (D × C)] (μ : Measure (D × C)) [μ.IsOpenPosMeasure]
    (U : Set (D × C)) (hU : IsOpen U) (hfin : μ U < ⊤) : (Prod.fst '' U).Countable := by
  let A : D → Set (D × C) := fun d => U ∩ Prod.fst ⁻¹' {d}
  have ho (d) : IsOpen (A d) := hU.inter ((isOpen_discrete _).preimage continuous_fst)
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hij (hx.2.symm.trans hy.2)
  have hc := μ.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top (fun d => (ho d).measurableSet) hd
    (ne_top_of_le_ne_top hfin.ne (measure_mono (iUnion_subset fun d => inter_subset_left)))
  apply hc.mono
  rintro d ⟨x,hx,rfl⟩
  exact (ho _).measure_pos μ ⟨x,hx,rfl⟩

namespace OMA.S_mo_446786
section
open Set MeasureTheory
def ParamFamily {D : Type*} (s : Set (D × Cant)) : Prop :=
  ∃ r : Set (Cant × Cant), @MeasurableSet _ (borel _) r ∧ ∃ f : D → Cant, ∀ d x, (d,x) ∈ s ↔ (f d,x) ∈ r
end
end OMA.S_mo_446786

namespace OMA.S_mo_446786
section
open Set MeasureTheory
theorem paramFamily_iff {D : Type*} (s : Set (D × Cant)) : ParamFamily s ↔
    ∃ r : Set (Cant × Cant), @MeasurableSet _ (borel _) r ∧ ∃ f : D → Cant, ∀ d x, (d,x) ∈ s ↔ (f d,x) ∈ r := by
  rfl
end
end OMA.S_mo_446786

theorem OMA.S_mo_446786.locallyBorel_iff_measurable_of_finite
    {X : Type*} [TopologicalSpace X] (μ : @Measure X (borel X))
    (hμ : μ Set.univ < ⊤) {E : Set X} :
    LocallyBorel μ E ↔ @MeasurableSet X (borel X) E := by
  constructor
  · exact fun hE => measurable_of_locallyBorel_of_measure_lt_top μ hE hμ
  · exact fun hE => locallyBorel_of_measurable μ hE

namespace OMA.S_mo_446786
section
open Set MeasureTheory
theorem paramFamily_refl {D : Type*} (s : Set (D × Cant)) :
    ParamFamily s → ParamFamily s := by
  intro h
  exact h
end
end OMA.S_mo_446786

open Set MeasureTheory

theorem OMA.S_mo_446786.section_local {D C : Type*} [TopologicalSpace D] [DiscreteTopology D] [TopologicalSpace C] :
    letI : MeasurableSpace (D × C) := borel _; ∀ (μ : Measure (D × C)) [μ.IsOpenPosMeasure] [μ.OuterRegular] (E : Set (D × C)),
    (∀ d, @MeasurableSet C (borel C) (Prod.mk d ⁻¹' E)) → LocallyBorel μ E := by
  letI : MeasurableSpace (D × C) := borel _
  letI : MeasurableSpace C := borel _
  letI : BorelSpace (D × C) := ⟨rfl⟩
  letI : BorelSpace C := ⟨rfl⟩
  intro μ _ _ E hs A hA hfin
  obtain ⟨U,hAU,ho,hU⟩ := A.exists_isOpen_lt_of_lt ⊤ hfin
  have hc := countable_fst_open μ U ho hU
  letI := hc.toEncodable
  have heq : E ∩ A = ⋃ d : Prod.fst '' U, (A ∩ Prod.fst ⁻¹' {d.val}) ∩ Prod.snd ⁻¹' (Prod.mk d.val ⁻¹' E) := by
    ext ⟨i,c⟩
    simp only [mem_inter_iff,mem_iUnion,mem_preimage,mem_singleton_iff]
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨⟨i,⟨(i,c),hAU h2,rfl⟩⟩,⟨h2,rfl⟩,h1⟩
    · rintro ⟨d,⟨h,hd⟩,h'⟩
      change i = d.val at hd
      subst i
      exact ⟨h',h⟩
  rw [heq]
  apply MeasurableSet.iUnion
  intro d
  exact (hA.inter (((isOpen_discrete _).preimage continuous_fst).measurableSet)).inter (continuous_snd.measurable (hs _))

namespace OMA.S_mo_446786
section
open Set MeasureTheory
theorem param_compl {D : Type*} {s : Set (D × Cant)} (hs : ParamFamily s) : ParamFamily sᶜ := by
  obtain ⟨r,hr,f,h⟩ := hs
  exact ⟨rᶜ,hr.compl,f,fun d x => not_congr (h d x)⟩
end
end OMA.S_mo_446786

namespace OMA.S_mo_446786
section
open Set MeasureTheory
theorem param_union {D : Type*} {s : ℕ → Set (D × Cant)} (hs : ∀ n, ParamFamily (s n)) : ParamFamily (⋃ n, s n) := by
  classical
  choose r hr f hf using hs
  choose g hg using fun d => readRow_encode (fun n => f n d)
  refine ⟨⋃ n, (fun p : Cant × Cant => (readRow n p.1,p.2)) ⁻¹' r n, ?_, g, ?_⟩
  · apply MeasurableSet.iUnion
    intro n
    exact (((cont_readRow n).comp continuous_fst).prodMk continuous_snd).borel_measurable (hr n)
  · intro d x
    simp only [mem_iUnion,mem_preimage,hg,hf]
end
end OMA.S_mo_446786

open Set MeasureTheory

theorem OMA.S_mo_446786.locallyBorel_empty
    {X : Type*} [TopologicalSpace X] (μ : @Measure X (borel X)) :
    LocallyBorel μ (∅ : Set X) := by
  intro A hA hμ
  simpa using (MeasurableSet.empty : @MeasurableSet X (borel X) (∅ : Set X))

theorem OMA.S_mo_446786.locallyBorel_univ
    {X : Type*} [TopologicalSpace X] (μ : @Measure X (borel X)) :
    LocallyBorel μ (Set.univ : Set X) := by
  intro A hA hμ
  simpa using hA

namespace OMA.S_mo_446786
section
open Set MeasureTheory
theorem param_open {D : Type*} [TopologicalSpace D] (s : Set (D × Cant)) (hs : IsOpen s) : ParamFamily s := by
  classical
  obtain ⟨b, hc, _, hb⟩ := TopologicalSpace.exists_countable_basis Cant
  letI : Countable b := hc.to_subtype
  letI : Encodable b := Encodable.ofCountable b
  let r : Set (Cant × Cant) := ⋃ t : b, {p | p.1 (Encodable.encode t) = true} ∩ Prod.snd ⁻¹' (t : Set Cant)
  refine ⟨r, ?_, fun d n => decide (∃ t : b, Encodable.encode t = n ∧ ∀ x ∈ (t : Set Cant), (d,x) ∈ s), ?_⟩
  · apply MeasurableSpace.measurableSet_generateFrom
    change IsOpen r
    apply isOpen_iUnion
    intro t
    have hbit : Continuous (fun p : Cant × Cant => p.1 (Encodable.encode t)) := (continuous_apply _).comp continuous_fst
    exact ((isOpen_discrete ({true} : Set Bool)).preimage hbit).inter ((hb.isOpen t.property).preimage continuous_snd)
  · intro d x
    simp only [r, mem_iUnion, mem_inter_iff, mem_setOf_eq, mem_preimage, decide_eq_true_eq]
    constructor
    · intro h
      obtain ⟨v,hv,hx,hsub⟩ := hb.exists_subset_of_mem_open (show x ∈ (fun y => (d,y)) ⁻¹' s from h) (hs.preimage (continuous_const.prodMk continuous_id))
      exact ⟨⟨v,hv⟩, ⟨⟨v,hv⟩, rfl, hsub⟩, hx⟩
    · rintro ⟨t,⟨v,he,hv⟩,hx⟩
      exact hv x (Encodable.encode_injective he ▸ hx)
end
end OMA.S_mo_446786

open Set MeasureTheory

theorem OMA.S_mo_446786.no_zero_product {X : Type*} [TopologicalSpace X] (E : Set X)
    (hne : ¬ @MeasurableSet X (borel X) E) : ¬ LocallyBorel (0 : @Measure (X × Unit) (borel _)) (E ×ˢ (univ : Set Unit)) := by
  letI : MeasurableSpace X := borel _
  letI : MeasurableSpace (X × Unit) := borel _
  letI : BorelSpace X := ⟨rfl⟩
  letI : BorelSpace (X × Unit) := ⟨rfl⟩
  intro h
  have hm := measurable_of_locallyBorel_of_measure_lt_top _ h (by simp)
  have hf : Continuous (fun x : X => (x, ())) := continuous_id.prodMk continuous_const
  exact hne (by simpa using hf.measurable hm)

theorem OMA.S_mo_446786.paramFamily_inter_self {D : Type*} {s : Set (D × Cant)}
    (hs : ParamFamily s) : ParamFamily (s ∩ s) := by
  simpa using hs

theorem OMA.S_mo_446786.param_meas_open {D : Type*} [TopologicalSpace D] {s : Set (D × Cant)}
    (hs : IsOpen s) : ParamFamily s := param_open s hs

section
open Set MeasureTheory
open MeasureTheory Set
theorem OMA.S_mo_446786.measurable_of_locallyBorel_of_finite_measure
    {X : Type*} [TopologicalSpace X] (μ : @Measure X (borel X)) {E : Set X}
    (hE : LocallyBorel μ E) (hμ : μ Set.univ < ⊤) :
    @MeasurableSet X (borel X) E := by
  have h := OMA.S_mo_446786.measurable_of_locallyBorel_of_measure_lt_top μ hE hμ
  simpa only [Set.inter_univ] using h
end

section
open Set MeasureTheory
open MeasureTheory Set
theorem OMA.S_mo_446786.locallyBorel_inter_univ
    {X : Type*} [TopologicalSpace X]
    (μ : @Measure X (borel X)) {E : Set X}
    (hE : LocallyBorel μ E) : LocallyBorel μ (E ∩ Set.univ) := by
  simpa only [Set.inter_univ] using hE
end

section
open Set MeasureTheory
open MeasureTheory Set
theorem OMA.S_mo_446786.locallyBorel_compl
    {X : Type*} [TopologicalSpace X] (μ : @Measure X (borel X))
    {E : Set X} (hE : LocallyBorel μ E) : LocallyBorel μ Eᶜ := by
  intro A hA hμ
  have hEA : @MeasurableSet X (borel X) (E ∩ A) := hE A hA hμ
  have hd : @MeasurableSet X (borel X) (A \ (E ∩ A)) := hA.diff hEA
  convert hd using 1
  ext x
  simp [and_assoc, and_left_comm, and_comm]
end

section
open Set MeasureTheory
open MeasureTheory Set
theorem OMA.S_mo_446786.param_of_borel {D : Type*} [TopologicalSpace D] {s : Set (D × Cant)} (hs : @MeasurableSet _ (borel _) s) : ParamFamily s := by
  exact MeasurableSpace.generateFrom_induction {t : Set (D × Cant) | IsOpen t} (fun t _ => ParamFamily t) (fun t ht _ => param_open t ht) (param_open _ isOpen_empty) (fun _ _ h => param_compl h) (fun _ _ h => param_union h) s hs
end

section
open Set MeasureTheory
open MeasureTheory Set
theorem OMA.S_mo_446786.nonborel_universal {D : Type*} [TopologicalSpace D] (s : Set (D × Cant)) (h : ∀ t : Set Cant, @MeasurableSet _ (borel _) t → ∃ d : D, ∀ x, (d,x) ∈ s ↔ x ∈ t) : ¬ @MeasurableSet _ (borel _) s := by
  intro hs
  obtain ⟨r,hr,f,hf⟩ := (paramFamily_iff _).mp (param_of_borel hs)
  letI : MeasurableSpace Cant := borel _
  letI : MeasurableSpace (Cant × Cant) := borel _
  letI : BorelSpace Cant := ⟨rfl⟩
  letI : BorelSpace (Cant × Cant) := ⟨rfl⟩
  have hd : Continuous (fun x : Cant => (x,x)) := continuous_id.prodMk continuous_id
  obtain ⟨d,hd'⟩ := h _ (hd.measurable hr.compl)
  have ha := hf d (f d)
  have hb := hd' (f d)
  change (d, f d) ∈ s ↔ (f d, f d) ∉ r at hb
  tauto
end

section
open Set MeasureTheory
open MeasureTheory Set
theorem OMA.S_mo_446786.paramFamily_section_eq
    {D : Type*} {s : Set (D × Cant)} (hs : ParamFamily s) (d : D) :
    ∃ r : Set (Cant × Cant), @MeasurableSet _ (borel _) r ∧ ∃ f : D → Cant,
      ∀ x, (d,x) ∈ s ↔ (f d,x) ∈ r := by
  obtain ⟨r, hr, f, hf⟩ := (paramFamily_iff s).mp hs
  exact ⟨r, hr, f, fun x => hf d x⟩
end

section
open Set MeasureTheory
open MeasureTheory Set
theorem OMA.S_mo_446786.paramFamily_self_inter
    {D : Type*} {s : Set (D × Cant)} (hs : ParamFamily s) :
    ParamFamily (s ∩ s) := by
  exact OMA.S_mo_446786.paramFamily_inter_self hs
end

open MeasureTheory Set OMA.S_mo_446786 in
theorem haar_section_counter {D : Type*} [AddGroup D] [TopologicalSpace D] [DiscreteTopology D]
    (E : Set (D × Cant)) (hs : ∀ d, @MeasurableSet Cant (borel Cant) (Prod.mk d ⁻¹' E)) :
    letI : MeasurableSpace (D × Cant) := borel _
    ∃ μ : Measure (D × Cant), μ.Regular ∧ LocallyBorel μ E := by
  letI : MeasurableSpace (D × Cant) := borel _
  letI : BorelSpace (D × Cant) := ⟨rfl⟩
  refine ⟨Measure.addHaar, inferInstance, section_local _ E hs⟩

open Set MeasureTheory

namespace OMA.S_mo_446786

noncomputable section

def USet : Set ((Cant → Bool) × Cant) :=
  {p | MeasurableSet {x : Cant | p.1 x = true} ∧ p.1 p.2 = true}

theorem USet_section (d : Cant → Bool) :
    @MeasurableSet Cant (borel Cant) (Prod.mk d ⁻¹' USet) := by
  classical
  by_cases h : MeasurableSet {x : Cant | d x = true}
  · have he : Prod.mk d ⁻¹' USet = {x : Cant | d x = true} := by
      ext x
      change (_ ∧ _) ↔ _
      exact and_iff_right h
    rw [he, ← BorelSpace.measurable_eq (α := Cant)]
    exact h
  · have he : Prod.mk d ⁻¹' USet = ∅ := by
      ext x
      change (_ ∧ _) ↔ False
      tauto
    rw [he, ← BorelSpace.measurable_eq (α := Cant)]; exact MeasurableSet.empty

theorem USet_nonmeasurable (τ : TopologicalSpace (Cant → Bool)) :
    ¬ @MeasurableSet ((Cant → Bool) × Cant) (borel _) USet := by
  classical
  apply nonborel_universal USet
  intro t ht
  let d : Cant → Bool := fun x => if x ∈ t then true else false
  have hd : {x : Cant | d x = true} = t := by ext x; simp [d]
  rw [← BorelSpace.measurable_eq (α := Cant)] at ht
  have hm : MeasurableSet {x : Cant | d x = true} := hd.symm ▸ ht
  refine ⟨d, fun x => ?_⟩
  change (_ ∧ _) ↔ _
  rw [and_iff_right hm]
  simp [d]

end

end OMA.S_mo_446786

open Set MeasureTheory

namespace OMA.S_mo_446786

noncomputable section

theorem zero_regular_unit : (0 : Measure Unit).Regular := by
  infer_instance

end

end OMA.S_mo_446786

section
open Set MeasureTheory
open MeasureTheory Set
theorem OMA.S_mo_446786.zero_rect_regular : (0 : Measure (Unit × Unit)).Regular := by
  infer_instance
end

open OMA.S_mo_446786 Set MeasureTheory in
theorem lifted_haar_bad.{w} : ∃ (D : Type w) (τ : TopologicalSpace D) (_hd : DiscreteTopology D),
    letI : MeasurableSpace (D × Cant) := borel _
    ∃ (μ : Measure (D × Cant)) (E : Set (D × Cant)), μ.Regular ∧ LocallyBorel μ E ∧ ¬ MeasurableSet E := by
  classical
  let D := ULift.{w} (Cant → Bool)
  letI : TopologicalSpace D := ⊥
  letI : DiscreteTopology D := ⟨rfl⟩
  letI : TopologicalSpace (Cant → Bool) := ⊥
  letI : DiscreteTopology (Cant → Bool) := ⟨rfl⟩
  let E : Set (D × Cant) := (fun p => (p.1.down, p.2)) ⁻¹' USet
  obtain ⟨μ, hr, hE⟩ := haar_section_counter (D := D) E (fun d => USet_section d.down)
  refine ⟨D, ⊥, ⟨rfl⟩, μ, E, hr, hE, ?_⟩
  intro hm
  apply USet_nonmeasurable (⊥ : TopologicalSpace (Cant → Bool))
  letI : MeasurableSpace ((Cant → Bool) × Cant) := borel _
  letI : MeasurableSpace (D × Cant) := borel _
  letI : BorelSpace ((Cant → Bool) × Cant) := ⟨rfl⟩
  letI : BorelSpace (D × Cant) := ⟨rfl⟩
  have hc : Continuous (fun p : (Cant → Bool) × Cant => ((ULift.up p.1 : D), p.2)) :=
    (continuous_of_discreteTopology (f := (ULift.up : (Cant → Bool) → D))).comp continuous_fst |>.prodMk continuous_snd
  exact hc.measurable hm

section
open Set MeasureTheory
open MeasureTheory Set
theorem OMA.S_mo_446786.zero_regular_prod (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y] : (0 : Measure (X × Y)).Regular := by
  infer_instance
end

section
open Set MeasureTheory
open MeasureTheory Set
open OMA.S_mo_446786 Set MeasureTheory in
theorem no_zero_nonempty {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (y : Y) (E : Set X) (hne : ¬ @MeasurableSet X (borel X) E) : ¬ LocallyBorel (0 : @Measure (X × Y) (borel _)) (E ×ˢ (univ : Set Y)) := by
  letI : MeasurableSpace X := borel _
  letI : MeasurableSpace (X × Y) := borel _
  letI : BorelSpace X := ⟨rfl⟩
  letI : BorelSpace (X × Y) := ⟨rfl⟩
  intro h
  have hm := measurable_of_locallyBorel_of_measure_lt_top _ h (by simp)
  have hf : Continuous (fun x : X => (x,y)) := continuous_id.prodMk continuous_const
  exact hne (by simpa using hf.measurable hm)
end

section
open Set MeasureTheory
open MeasureTheory Set
theorem OMA.S_mo_446786.zero_rect_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (K : Set X) (L : Set Y) : (0 : Measure (X × Y)) (K ×ˢ L) = 0 := by
  simp
end

section
open Set MeasureTheory
open MeasureTheory Set
theorem OMA.S_mo_446786.zero_measure_regular_of_borel {X : Type*} [TopologicalSpace X] : letI : MeasurableSpace X := borel X; (0 : Measure X).Regular := by
  letI : MeasurableSpace X := borel X
  infer_instance
end

open OMA.S_mo_446786 Set MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446786.main) := by
  classical
  intro h
  obtain ⟨D, τ, hD, μ, E, hr, he, hnm⟩ := lifted_haar_bad.{u_1}
  letI : TopologicalSpace D := τ
  letI : DiscreteTopology D := hD
  let X := D × Cant
  let Y := ULift.{u_2} Unit
  letI : MeasurableSpace X := borel X
  letI : MeasurableSpace Y := borel Y
  letI : MeasurableSpace (X × Y) := borel (X × Y)
  letI : BorelSpace Y := ⟨rfl⟩
  letI : BorelSpace (X × Y) := ⟨rfl⟩
  have hrect : ∀ (K : Set X) (L : Set Y), IsCompact K → IsCompact L →
      (0 : Measure (X × Y)) (K ×ˢ L) = μ K * (0 : Measure Y) L := by
    intros K L hK hL
    simp
  apply no_zero_nonempty (X := X) (Y := Y) default E hnm
  exact h X Y μ 0 0 hr (by infer_instance) (by infer_instance) hrect E (univ : Set Y) he (locallyBorel_univ 0)
