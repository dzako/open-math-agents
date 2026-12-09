import OMAStatements.S_mo_455975

open scoped Cardinal Classical

namespace OMA.P_mo_455975

/-- Regular successor cardinal strictly larger than the continuum. -/
noncomputable def lam : Cardinal.{0} := Order.succ Cardinal.continuum

/-- Ordinal corresponding to `lam`. -/
noncomputable def kap : Ordinal.{0} := lam.ord

/-- Ambient well-ordered type in `Type 0` of order type `kap`. -/
abbrev A : Type := Ordinal.ToType kap

lemma lam_isRegular : lam.IsRegular :=
  Cardinal.isRegular_succ Cardinal.aleph0_le_continuum

lemma aleph0_lt_lam : ℵ₀ < lam :=
  lt_of_le_of_lt Cardinal.aleph0_le_continuum (Order.lt_succ Cardinal.continuum)

lemma exists_gt_A (x : A) : ∃ y : A, x < y := by
  have hx : Ordinal.typein ((· < ·) : A → A → Prop) x < kap := Ordinal.typein_lt_self x
  have hcard : (Ordinal.typein ((· < ·) : A → A → Prop) x + 1).card < lam := by
    rw [Ordinal.card_add, Ordinal.card_one]
    exact Cardinal.add_lt_of_lt (le_of_lt aleph0_lt_lam) (Cardinal.lt_ord.mp hx)
      (lt_of_lt_of_le Cardinal.one_lt_aleph0 (le_of_lt aleph0_lt_lam))
  have h1 : Ordinal.typein ((· < ·) : A → A → Prop) x + 1 < Ordinal.type ((· < ·) : A → A → Prop) := by
    rw [Ordinal.type_toType]
    exact Cardinal.lt_ord.mpr hcard
  refine ⟨Ordinal.enum ((· < ·) : A → A → Prop) ⟨_, Set.mem_Iio.mpr h1⟩, ?_⟩
  rw [← Ordinal.typein_lt_typein (· < ·)]
  erw [Ordinal.typein_enum]
  exact Order.lt_succ _

/-- Immediate successor in `A`. -/
noncomputable def succA (x : A) : A :=
  WellFounded.min wellFounded_lt {z : A | x < z} (exists_gt_A x)

lemma lt_succA (x : A) : x < succA x :=
  WellFounded.min_mem wellFounded_lt {z : A | x < z} (exists_gt_A x)

lemma succA_le_of_lt {x z : A} (h : x < z) : succA x ≤ z := by
  by_contra hlt
  rw [not_le] at hlt
  change z < WellFounded.min wellFounded_lt {w : A | x < w} (exists_gt_A x) at hlt
  exact @WellFounded.not_lt_min A (· < ·) wellFounded_lt {w : A | x < w} z h hlt

lemma succA_strictMono : StrictMono succA := by
  intro x y hxy
  exact lt_of_le_of_lt (succA_le_of_lt hxy) (lt_succA y)

lemma countable_bddAbove (s : ℕ → A) : BddAbove (Set.range s) := by
  let g : ℕ → Ordinal.{0} := fun n => Ordinal.typein ((· < ·) : A → A → Prop) (s n)
  have hg : ∀ n, g n < kap := fun n => Ordinal.typein_lt_self (s n)
  have hsup : ⨆ n, g n < Ordinal.type ((· < ·) : A → A → Prop) := by
    rw [Ordinal.type_toType]
    refine Ordinal.iSup_lt_of_lt_cof ?_ hg
    rw [kap, lam_isRegular.cof_ord]
    exact lt_of_le_of_lt (by simp) aleph0_lt_lam
  refine ⟨Ordinal.enum ((· < ·) : A → A → Prop) ⟨⨆ n, g n, Set.mem_Iio.mpr hsup⟩, ?_⟩
  rintro a ⟨n, rfl⟩
  rw [← not_lt, ← Ordinal.typein_lt_typein (· < ·)]
  erw [Ordinal.typein_enum]
  rw [not_lt]
  exact le_ciSup Ordinal.bddAbove_of_small n

/-- Subset of `A` consisting of `0`, successor elements, and elements of countable cofinality. -/
def GoodPoint (x : A) : Prop :=
  (∀ y : A, x ≤ y) ∨
  (∃ y : A, y < x ∧ ∀ z : A, y < z → x ≤ z) ∨
  (∃ s : ℕ → A, (∀ n, s n < x) ∧ (∀ y : A, y < x → ∃ n, y < s n))

abbrev X : Type := {x : A // GoodPoint x}

lemma card_A_eq : Cardinal.mk A = lam := by
  rw [← Ordinal.card_type ((· < ·) : A → A → Prop), Ordinal.type_toType]
  exact Cardinal.card_ord lam

lemma continuum_lt_card_X : Cardinal.continuum < Cardinal.mk X := by
  have hinj : Function.Injective (fun x : A => (⟨succA x, Or.inr (Or.inl ⟨x, lt_succA x, fun _ hz => succA_le_of_lt hz⟩)⟩ : X)) := by
    intro x y h
    exact succA_strictMono.injective (congrArg Subtype.val h)
  have hle : Cardinal.mk A ≤ Cardinal.mk X := Cardinal.mk_le_of_injective hinj
  rw [card_A_eq] at hle
  exact lt_of_lt_of_le (Order.lt_succ Cardinal.continuum) hle

noncomputable def seqPair (D' : Set A) (hne : ∀ S : Finset A, (D' \ (S : Set A)).Nonempty) :
    ℕ → A × Finset A
  | 0 =>
    let a0 := WellFounded.min wellFounded_lt (D' \ ((∅ : Finset A) : Set A)) (hne ∅)
    (a0, {a0})
  | n + 1 =>
    let S := (seqPair D' hne n).2
    let an := WellFounded.min wellFounded_lt (D' \ (S : Set A)) (hne S)
    (an, insert an S)

lemma seqPair_mem (D' : Set A) (hne : ∀ S : Finset A, (D' \ (S : Set A)).Nonempty) :
    ∀ n, (seqPair D' hne n).1 ∈ D'
  | 0 => (WellFounded.min_mem wellFounded_lt (D' \ ((∅ : Finset A) : Set A)) (hne ∅)).1
  | n + 1 =>
    (WellFounded.min_mem wellFounded_lt (D' \ ((seqPair D' hne n).2 : Set A)) (hne _)).1

lemma seqPair_fst_mem_snd (D' : Set A) (hne : ∀ S : Finset A, (D' \ (S : Set A)).Nonempty) :
    ∀ n, (seqPair D' hne n).1 ∈ (seqPair D' hne n).2
  | 0 => Finset.mem_singleton_self _
  | _ + 1 => Finset.mem_insert_self _ _

lemma seqPair_snd_mono (D' : Set A) (hne : ∀ S : Finset A, (D' \ (S : Set A)).Nonempty) :
    ∀ n, (seqPair D' hne n).2 ⊆ (seqPair D' hne (n + 1)).2 :=
  fun _ => Finset.subset_insert _ _

lemma seqPair_strictMono (D' : Set A) (hne : ∀ S : Finset A, (D' \ (S : Set A)).Nonempty) :
    StrictMono (fun n => (seqPair D' hne n).1) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hmem_succ := WellFounded.min_mem wellFounded_lt
    (D' \ ((seqPair D' hne n).2 : Set A)) (hne _)
  have hnot_in : (seqPair D' hne (n + 1)).1 ∉ (seqPair D' hne n).2 := hmem_succ.2
  have hne_sn : (seqPair D' hne (n + 1)).1 ≠ (seqPair D' hne n).1 :=
    fun h => hnot_in (h ▸ seqPair_fst_mem_snd D' hne n)
  have hle : (seqPair D' hne n).1 ≤ (seqPair D' hne (n + 1)).1 := by
    by_contra hlt
    rw [not_le] at hlt
    cases n with
    | zero =>
      have h0 : (seqPair D' hne 1).1 ∈ D' \ ((∅ : Finset A) : Set A) :=
        ⟨seqPair_mem D' hne 1, by simp⟩
      exact @WellFounded.not_lt_min A (· < ·) wellFounded_lt
        (D' \ ((∅ : Finset A) : Set A)) (seqPair D' hne 1).1 h0 hlt
    | succ m =>
      have hnot_m : (seqPair D' hne (m + 2)).1 ∉ (seqPair D' hne m).2 :=
        fun hm => hnot_in (seqPair_snd_mono D' hne m hm)
      have hm1 : (seqPair D' hne (m + 2)).1 ∈ D' \ ((seqPair D' hne m).2 : Set A) :=
        ⟨seqPair_mem D' hne (m + 2), hnot_m⟩
      exact @WellFounded.not_lt_min A (· < ·) wellFounded_lt
        (D' \ ((seqPair D' hne m).2 : Set A)) (seqPair D' hne (m + 2)).1 hm1 hlt
  exact lt_of_le_of_ne hle hne_sn.symm

theorem solution_body :
    ∃ (X0 : Type) (_ : TopologicalSpace X0),
      T2Space X0 ∧ OMA.S_mo_455975.CountableExtent X0 ∧ OMA.S_mo_455975.PointsGδ X0 ∧
        Cardinal.continuum < Cardinal.mk X0 := by
  let _tA : TopologicalSpace A := Preorder.topology A
  have _oA : OrderTopology A := ⟨rfl⟩
  let _tX : TopologicalSpace X := instTopologicalSpaceSubtype
  refine ⟨X, inferInstance, inferInstance, ?_, ?_, continuum_lt_card_X⟩
  · -- CountableExtent X
    intro D hD_closed hD_disc
    by_contra hD_uncount
    have hD_inf : D.Infinite := fun hfin => hD_uncount hfin.countable
    let D' : Set A := Subtype.val '' D
    have hD'_inf : D'.Infinite := hD_inf.image Subtype.val_injective.injOn
    have hne : ∀ (S : Finset A), (D' \ (S : Set A)).Nonempty := by
      intro S
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty] at h_empty
      have hsub : D' ⊆ (S : Set A) := Set.sdiff_eq_empty.mp h_empty
      exact hD'_inf (S.finite_toSet.subset hsub)
    let seq : ℕ → A := fun n => (seqPair D' hne n).1
    have hseq_mem : ∀ n, seq n ∈ D' := seqPair_mem D' hne
    have hseq_strict : StrictMono seq := seqPair_strictMono D' hne
    rcases countable_bddAbove seq with ⟨B, hB⟩
    have hB_strict : ∃ b : A, ∀ n, seq n < b :=
      ⟨succA B, fun n => lt_of_le_of_lt (hB ⟨n, rfl⟩) (lt_succA B)⟩
    let δ : A := WellFounded.min wellFounded_lt {b : A | ∀ n, seq n < b} hB_strict
    have hδ_gt : ∀ n, seq n < δ := WellFounded.min_mem wellFounded_lt {b : A | ∀ n, seq n < b} hB_strict
    have hδ_cof : ∀ y : A, y < δ → ∃ n, y < seq n := by
      intro y hy
      by_contra hnone
      push Not at hnone
      have hy_ub : ∀ n, seq n < y := fun n => lt_of_lt_of_le (hseq_strict (Nat.lt_succ_self n)) (hnone (n + 1))
      exact @WellFounded.not_lt_min A (· < ·) wellFounded_lt
        {b : A | ∀ n, seq n < b} y hy_ub hy
    let δX : X := ⟨δ, Or.inr (Or.inr ⟨seq, hδ_gt, hδ_cof⟩)⟩
    have hδ_in_closure : δX ∈ closure D := by
      rw [mem_closure_iff]
      intro U hU_open hδ_U
      rw [isOpen_induced_iff] at hU_open
      rcases hU_open with ⟨V, hV_open, rfl⟩
      have hV_nhds : V ∈ nhds δ := hV_open.mem_nhds hδ_U
      rcases exists_Ioc_subset_of_mem_nhds hV_nhds ⟨seq 0, hδ_gt 0⟩ with ⟨y, hyδ, hyV⟩
      rcases hδ_cof y hyδ with ⟨n, hyn⟩
      rcases hseq_mem n with ⟨xn, hxnD, hxn_eq⟩
      refine ⟨xn, ?_, hxnD⟩
      change xn.1 ∈ V
      rw [hxn_eq]
      exact hyV ⟨hyn, le_of_lt (hδ_gt n)⟩
    have hδ_in_D : δX ∈ D := hD_closed.closure_eq ▸ hδ_in_closure
    have hsing_open : IsOpen ({(⟨δX, hδ_in_D⟩ : D)} : Set D) := isOpen_discrete _
    rw [isOpen_induced_iff] at hsing_open
    rcases hsing_open with ⟨U, hU_open, hU_eq⟩
    rw [isOpen_induced_iff] at hU_open
    rcases hU_open with ⟨V, hV_open, rfl⟩
    have hδ_V : δ ∈ V := by
      have : (⟨δX, hδ_in_D⟩ : D) ∈ Subtype.val ⁻¹' (Subtype.val ⁻¹' V) := by
        rw [hU_eq]; exact Set.mem_singleton _
      exact this
    rcases exists_Ioc_subset_of_mem_nhds (hV_open.mem_nhds hδ_V) ⟨seq 0, hδ_gt 0⟩ with ⟨y, hyδ, hyV⟩
    rcases hδ_cof y hyδ with ⟨n, hyn⟩
    rcases hseq_mem n with ⟨xn, hxnD, hxn_eq⟩
    have hxn_in_pre : (⟨xn, hxnD⟩ : D) ∈ Subtype.val ⁻¹' (Subtype.val ⁻¹' V) := by
      change xn.1 ∈ V
      rw [hxn_eq]
      exact hyV ⟨hyn, le_of_lt (hδ_gt n)⟩
    rw [hU_eq, Set.mem_singleton_iff] at hxn_in_pre
    have hval_eq : xn.1 = δ := congrArg (fun z : D => z.1.1) hxn_in_pre
    rw [hxn_eq] at hval_eq
    exact ne_of_lt (hδ_gt n) hval_eq
  · -- PointsGδ X
    intro ⟨x, hx⟩
    rcases hx with hbot | ⟨y, hyx, hy_succ⟩ | ⟨s, hs_lt, hs_cof⟩
    · have hsing_open : IsOpen ({⟨x, Or.inl hbot⟩} : Set X) := by
        rw [isOpen_induced_iff]
        refine ⟨Set.Iio (succA x), isOpen_Iio, ?_⟩
        ext ⟨z, hz⟩
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_singleton_iff]
        constructor
        · intro hzu
          exact Subtype.ext (le_antisymm (not_lt.mp fun hxz => not_le.mpr hzu (succA_le_of_lt hxz)) (hbot z))
        · intro heq
          have hzx : z = x := congrArg Subtype.val heq
          rw [hzx]
          exact lt_succA x
      exact hsing_open.isGδ
    · have hsing_open : IsOpen ({⟨x, Or.inr (Or.inl ⟨y, hyx, hy_succ⟩)⟩} : Set X) := by
        rw [isOpen_induced_iff]
        refine ⟨Set.Ioo y (succA x), isOpen_Ioo, ?_⟩
        ext ⟨z, hz⟩
        simp only [Set.mem_preimage, Set.mem_Ioo, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hyz, hzu⟩
          exact Subtype.ext (le_antisymm (not_lt.mp fun hxz => not_le.mpr hzu (succA_le_of_lt hxz)) (hy_succ z hyz))
        · intro heq
          have hzx : z = x := congrArg Subtype.val heq
          rw [hzx]
          exact ⟨hyx, lt_succA x⟩
      exact hsing_open.isGδ
    · have hset : ({⟨x, Or.inr (Or.inr ⟨s, hs_lt, hs_cof⟩)⟩} : Set X) =
          ⋂ n : ℕ, (Subtype.val ⁻¹' Set.Ioo (s n) (succA x) : Set X) := by
        ext ⟨z, hz⟩
        simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Ioo]
        constructor
        · intro heq n
          have hzx : z = x := congrArg Subtype.val heq
          rw [hzx]
          exact ⟨hs_lt n, lt_succA x⟩
        · intro h_all
          have hzx : z ≤ x := not_lt.mp fun hxz => not_le.mpr (h_all 0).2 (succA_le_of_lt hxz)
          refine Subtype.ext (le_antisymm hzx ?_)
          by_contra hlt
          rw [not_le] at hlt
          rcases hs_cof z hlt with ⟨n, hzn⟩
          exact not_lt.mpr (le_of_lt (h_all n).1) hzn
      rw [hset]
      exact IsGδ.iInter_of_isOpen fun n => isOpen_Ioo.preimage continuous_subtype_val

end OMA.P_mo_455975

theorem OMA.solution : type_of% @OMA.S_mo_455975.main :=
  OMA.P_mo_455975.solution_body
