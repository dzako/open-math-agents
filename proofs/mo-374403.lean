import OMAStatements.S_mo_374403
import Mathlib

namespace OMA.S_mo_374403

universe u v

private lemma cont_mono {α β : Type*} {t1 t2 : TopologicalSpace α} {s1 s2 : TopologicalSpace β}
    (ht : t1 ≤ t2) (hs : s2 ≤ s1) {f : α → β} (hf : @Continuous α β t2 s2 f) :
    @Continuous α β t1 s1 f :=
  @Continuous.mk α β t1 s1 f fun U hU => ht _ (hf.isOpen_preimage U (hs _ hU))

private lemma prod_le_prod {α β : Type*} {t1 t2 : TopologicalSpace α} {s1 s2 : TopologicalSpace β}
    (ht : t1 ≤ t2) (hs : s1 ≤ s2) :
    @instTopologicalSpaceProd α β t1 s1 ≤ @instTopologicalSpaceProd α β t2 s2 :=
  inf_le_inf (fun _ ⟨U, hU, h⟩ => ⟨U, ht _ hU, h⟩) (fun _ ⟨V, hV, h⟩ => ⟨V, hs _ hV, h⟩)

section AlgLoc

variable {G : Type u} [AddCommGroup G] (φ : G →+ G)

private def locRel (a b : G × ℕ) : Prop :=
  ∃ k : ℕ, φ^[b.2 + k] a.1 = φ^[a.2 + k] b.1

private lemma locRel_refl (a : G × ℕ) : locRel φ a a := ⟨0, rfl⟩

private lemma locRel_symm {a b : G × ℕ} (h : locRel φ a b) : locRel φ b a := by
  rcases h with ⟨k, hk⟩
  exact ⟨k, hk.symm⟩

private lemma locRel_trans {a b c : G × ℕ} (h1 : locRel φ a b) (h2 : locRel φ b c) :
    locRel φ a c := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  refine ⟨b.2 + k1 + k2, ?_⟩
  have hA : c.2 + (b.2 + k1 + k2) = (c.2 + k2) + (b.2 + k1) := by omega
  have hB : a.2 + (b.2 + k1 + k2) = (a.2 + k1) + (b.2 + k2) := by omega
  calc φ^[c.2 + (b.2 + k1 + k2)] a.1
      = φ^[c.2 + k2] (φ^[b.2 + k1] a.1) := by rw [hA, Function.iterate_add_apply]
    _ = φ^[c.2 + k2] (φ^[a.2 + k1] b.1) := by rw [hk1]
    _ = φ^[a.2 + k1] (φ^[c.2 + k2] b.1) := by
          rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
    _ = φ^[a.2 + k1] (φ^[b.2 + k2] c.1) := by rw [hk2]
    _ = φ^[a.2 + (b.2 + k1 + k2)] c.1 := by rw [← Function.iterate_add_apply, ← hB]

private def locSetoid : Setoid (G × ℕ) where
  r := locRel φ
  iseqv := ⟨locRel_refl φ, locRel_symm φ, locRel_trans φ⟩

private def Loc : Type u := Quotient (locSetoid φ)

private lemma iter_add (n : ℕ) (x y : G) : φ^[n] (x + y) = φ^[n] x + φ^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

private lemma iter_zero (n : ℕ) : φ^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_zero]

private lemma iter_neg (n : ℕ) (x : G) : φ^[n] (-x) = -(φ^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_neg]

private def locMk (x : G) (n : ℕ) : Loc φ := Quotient.mk (locSetoid φ) (x, n)

private def locAdd : Loc φ → Loc φ → Loc φ :=
  Quotient.lift₂ (fun a b => locMk φ (φ^[b.2] a.1 + φ^[a.2] b.1) (a.2 + b.2)) (by
    rintro ⟨x1, m1⟩ ⟨x2, m2⟩ ⟨y1, n1⟩ ⟨y2, n2⟩ ⟨k1, hk1⟩ ⟨k2, hk2⟩
    apply Quotient.sound
    refine ⟨k1 + k2, ?_⟩
    dsimp only at hk1 hk2 ⊢
    rw [iter_add, iter_add]
    have e1 : n1 + n2 + (k1 + k2) + m2 = (n2 + m2 + k2) + (n1 + k1) := by omega
    have e2 : m1 + m2 + (k1 + k2) + n2 = (n2 + m2 + k2) + (m1 + k1) := by omega
    have e3 : n1 + n2 + (k1 + k2) + m1 = (n1 + m1 + k1) + (n2 + k2) := by omega
    have e4 : m1 + m2 + (k1 + k2) + n1 = (n1 + m1 + k1) + (m2 + k2) := by omega
    have hA : φ^[n1 + n2 + (k1 + k2)] (φ^[m2] x1) = φ^[m1 + m2 + (k1 + k2)] (φ^[n2] y1) := by
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, e1, e2,
        Function.iterate_add_apply (f := φ) (n2 + m2 + k2) (n1 + k1),
        Function.iterate_add_apply (f := φ) (n2 + m2 + k2) (m1 + k1), hk1]
    have hB : φ^[n1 + n2 + (k1 + k2)] (φ^[m1] x2) = φ^[m1 + m2 + (k1 + k2)] (φ^[n1] y2) := by
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, e3, e4,
        Function.iterate_add_apply (f := φ) (n1 + m1 + k1) (n2 + k2),
        Function.iterate_add_apply (f := φ) (n1 + m1 + k1) (m2 + k2), hk2]
    rw [hA, hB])

private def locNeg : Loc φ → Loc φ :=
  Quotient.lift (fun a => locMk φ (-a.1) a.2) (by
    rintro ⟨x, m⟩ ⟨y, n⟩ ⟨k, hk⟩
    apply Quotient.sound
    refine ⟨k, ?_⟩
    dsimp only at hk ⊢
    rw [iter_neg, iter_neg, hk])

private def locZero : Loc φ := locMk φ 0 0

private lemma locAdd_assoc (a b c : Loc φ) :
    locAdd φ (locAdd φ a b) c = locAdd φ a (locAdd φ b c) := by
  refine Quotient.inductionOn₃ a b c fun ⟨x, m⟩ ⟨y, n⟩ ⟨z, p⟩ => ?_
  apply Quotient.sound
  refine ⟨0, ?_⟩
  dsimp only
  simp only [add_zero, iter_add, ← Function.iterate_add_apply, add_assoc]
  rw [add_comm p n, add_comm p m]

private lemma locZero_add (a : Loc φ) : locAdd φ (locZero φ) a = a := by
  refine Quotient.inductionOn a fun ⟨x, m⟩ => ?_
  apply Quotient.sound
  refine ⟨0, ?_⟩
  dsimp only
  rw [iter_zero, zero_add, Function.iterate_zero_apply, zero_add, add_zero]

private lemma locAdd_zero (a : Loc φ) : locAdd φ a (locZero φ) = a := by
  refine Quotient.inductionOn a fun ⟨x, m⟩ => ?_
  apply Quotient.sound
  refine ⟨0, ?_⟩
  dsimp only
  rw [iter_zero, add_zero, Function.iterate_zero_apply, add_zero, add_zero]

private lemma locAdd_comm (a b : Loc φ) : locAdd φ a b = locAdd φ b a := by
  refine Quotient.inductionOn₂ a b fun ⟨x, m⟩ ⟨y, n⟩ => ?_
  apply Quotient.sound
  refine ⟨0, ?_⟩
  dsimp only
  rw [add_comm m n, add_comm (φ^[n] x)]

private lemma locNeg_add_cancel (a : Loc φ) : locAdd φ (locNeg φ a) a = locZero φ := by
  refine Quotient.inductionOn a fun ⟨x, m⟩ => ?_
  apply Quotient.sound
  refine ⟨0, ?_⟩
  dsimp only
  rw [iter_neg, neg_add_cancel, iter_zero, iter_zero]

private def locShiftFun : Loc φ → Loc φ :=
  Quotient.lift (fun a => locMk φ (φ a.1) a.2) (by
    rintro ⟨x, m⟩ ⟨y, n⟩ ⟨k, hk⟩
    apply Quotient.sound
    refine ⟨k, ?_⟩
    dsimp only at hk ⊢
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply',
      ← Function.iterate_succ_apply, Function.iterate_succ_apply', hk])

private def locUnshiftFun : Loc φ → Loc φ :=
  Quotient.lift (fun a => locMk φ a.1 (a.2 + 1)) (by
    rintro ⟨x, m⟩ ⟨y, n⟩ ⟨k, hk⟩
    apply Quotient.sound
    refine ⟨k, ?_⟩
    dsimp only at hk ⊢
    have e1 : n + 1 + k = (n + k) + 1 := by omega
    have e2 : m + 1 + k = (m + k) + 1 := by omega
    rw [e1, e2, Function.iterate_succ_apply', Function.iterate_succ_apply', hk])

private lemma locShiftFun_add (a b : Loc φ) :
    locShiftFun φ (locAdd φ a b) = locAdd φ (locShiftFun φ a) (locShiftFun φ b) := by
  refine Quotient.inductionOn₂ a b fun ⟨x, m⟩ ⟨y, n⟩ => ?_
  apply Quotient.sound
  refine ⟨0, ?_⟩
  dsimp only
  rw [map_add, ← Function.iterate_succ_apply, Function.iterate_succ_apply',
    ← Function.iterate_succ_apply, Function.iterate_succ_apply']

private lemma locShift_unshift (a : Loc φ) : locShiftFun φ (locUnshiftFun φ a) = a := by
  refine Quotient.inductionOn a fun ⟨x, m⟩ => ?_
  apply Quotient.sound
  refine ⟨0, ?_⟩
  dsimp only
  rw [add_zero, add_zero, Function.iterate_succ_apply]

private lemma locUnshift_shift (a : Loc φ) : locUnshiftFun φ (locShiftFun φ a) = a := by
  refine Quotient.inductionOn a fun ⟨x, m⟩ => ?_
  apply Quotient.sound
  refine ⟨0, ?_⟩
  dsimp only
  rw [add_zero, add_zero, Function.iterate_succ_apply]

private lemma locMk_eq_unshift_iter (x : G) (n : ℕ) :
    locMk φ x n = (locUnshiftFun φ)^[n] (locMk φ x 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

end AlgLoc

private lemma invert_endo_universal :
    ∀ (G : Type u) [AddCommGroup G] [TopologicalSpace G]
      [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G]
      (φ : G →+ G), Continuous φ →
      ∃ (L : Type u) (group : AddCommGroup L) (topology : TopologicalSpace L),
        letI := group
        letI := topology
        IsTopologicalAddGroup L ∧ T2Space L ∧
        ∃ (σ : L ≃+ L) (ι : G →+ L),
          Continuous σ ∧ Continuous σ.symm ∧ Continuous ι ∧
          (∀ x, ι (φ x) = σ (ι x)) ∧
          ∀ (H : Type v) [AddCommGroup H] [TopologicalSpace H]
            [IsTopologicalAddGroup H] [T2Space H]
            (τ : H ≃+ H), Continuous τ → Continuous τ.symm →
            ∀ f : G →+ H, Continuous f → (∀ x, f (φ x) = τ (f x)) →
              ∃! g : L →+ H, Continuous g ∧
                (∀ x, g (ι x) = f x) ∧ (∀ x, g (σ x) = τ (g x)) := by
  intro G _ tG _ _ _ φ _
  let : Zero (Loc φ) := ⟨locZero φ⟩
  let : Add (Loc φ) := ⟨locAdd φ⟩
  let : Neg (Loc φ) := ⟨locNeg φ⟩
  let : AddCommGroup (Loc φ) := {
    add := locAdd φ
    zero := locZero φ
    neg := locNeg φ
    nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc := locAdd_assoc φ
    zero_add := locZero_add φ
    add_zero := locAdd_zero φ
    add_comm := locAdd_comm φ
    neg_add_cancel := locNeg_add_cancel φ
  }
  let ι0 : G →+ Loc φ := {
    toFun := fun x => locMk φ x 0
    map_zero' := rfl
    map_add' := fun x y => by
      change locMk φ (x + y) 0 = locAdd φ (locMk φ x 0) (locMk φ y 0)
      apply Quotient.sound
      exact ⟨0, by simp⟩
  }
  let σ0 : Loc φ ≃+ Loc φ := {
    toFun := locShiftFun φ
    invFun := locUnshiftFun φ
    left_inv := locUnshift_shift φ
    right_inv := locShift_unshift φ
    map_add' := locShiftFun_add φ
  }
  have hι0_comm : ∀ x, ι0 (φ x) = σ0 (ι0 x) := fun _ => rfl
  let Compat : Set (TopologicalSpace (Loc φ)) :=
    {t | @IsTopologicalAddGroup (Loc φ) t _ ∧
      @Continuous G (Loc φ) tG t ι0 ∧
      @Continuous (Loc φ) (Loc φ) t t σ0 ∧
      @Continuous (Loc φ) (Loc φ) t t σ0.symm}
  let t0 : TopologicalSpace (Loc φ) := sInf Compat
  have ht0_le : ∀ t ∈ Compat, t0 ≤ t := fun t ht => sInf_le ht
  have ht0_add : @Continuous (Loc φ × Loc φ) (Loc φ) (@instTopologicalSpaceProd _ _ t0 t0) t0
      (fun p => p.1 + p.2) := by
    rw [continuous_sInf_rng]
    intro t ht
    have hprod := prod_le_prod (ht0_le t ht) (ht0_le t ht)
    have hcont : @Continuous (Loc φ × Loc φ) (Loc φ)
        (@instTopologicalSpaceProd _ _ t t) t (fun p => p.1 + p.2) :=
      @continuous_add (Loc φ) t _ (@IsTopologicalAddGroup.toContinuousAdd _ t _ ht.1)
    exact cont_mono hprod le_rfl hcont
  have ht0_neg : @Continuous (Loc φ) (Loc φ) t0 t0 (fun x => -x) := by
    rw [continuous_sInf_rng]
    intro t ht
    have hcont : @Continuous (Loc φ) (Loc φ) t t (fun x => -x) :=
      @continuous_neg (Loc φ) t _ (@IsTopologicalAddGroup.toContinuousNeg _ t _ ht.1)
    exact cont_mono (ht0_le t ht) le_rfl hcont
  let : TopologicalSpace (Loc φ) := t0
  have : IsTopologicalAddGroup (Loc φ) :=
    @IsTopologicalAddGroup.mk (Loc φ) t0 _ ⟨ht0_add⟩ ⟨ht0_neg⟩
  have hι0_cont : Continuous ι0 := by
    rw [continuous_sInf_rng]
    intro t ht
    exact ht.2.1
  have hσ0_cont : Continuous σ0 := by
    rw [continuous_sInf_rng]
    intro t ht
    exact cont_mono (ht0_le t ht) le_rfl ht.2.2.1
  have hσ0s_cont : Continuous σ0.symm := by
    rw [continuous_sInf_rng]
    intro t ht
    exact cont_mono (ht0_le t ht) le_rfl ht.2.2.2
  let N : AddSubgroup (Loc φ) := (⊥ : AddSubgroup (Loc φ)).topologicalClosure
  have : IsClosed (N : Set (Loc φ)) := isClosed_closure
  have hσ0_N : ∀ x ∈ N, σ0 x ∈ N := by
    intro x hx
    have hmem : σ0 x ∈ σ0 '' closure ({0} : Set (Loc φ)) := ⟨x, hx, rfl⟩
    have hsub := image_closure_subset_closure_image (s := ({0} : Set (Loc φ))) hσ0_cont
    have himg : σ0 '' ({0} : Set (Loc φ)) = {0} := by
      ext y; simp [map_zero]
    rw [himg] at hsub
    exact hsub hmem
  have hσ0s_N : ∀ x ∈ N, σ0.symm x ∈ N := by
    intro x hx
    have hmem : σ0.symm x ∈ σ0.symm '' closure ({0} : Set (Loc φ)) := ⟨x, hx, rfl⟩
    have hsub := image_closure_subset_closure_image (s := ({0} : Set (Loc φ))) hσ0s_cont
    have himg : σ0.symm '' ({0} : Set (Loc φ)) = {0} := by
      ext y; simp [map_zero]
    rw [himg] at hsub
    exact hsub hmem
  let L : Type u := Loc φ ⧸ N
  let qmk : Loc φ →+ L := QuotientAddGroup.mk' N
  have hqmk_cont : Continuous qmk := QuotientAddGroup.continuous_mk
  have hqmap : Topology.IsQuotientMap (qmk : Loc φ → L) := QuotientAddGroup.isQuotientMap_mk N
  let σ_fwd : L →+ L := QuotientAddGroup.lift N (qmk.comp σ0.toAddMonoidHom) (fun x hx => by
    change (QuotientAddGroup.mk (σ0 x) : L) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact hσ0_N x hx)
  let σ_bwd : L →+ L := QuotientAddGroup.lift N (qmk.comp σ0.symm.toAddMonoidHom) (fun x hx => by
    change (QuotientAddGroup.mk (σ0.symm x) : L) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact hσ0s_N x hx)
  let σ : L ≃+ L := {
    toFun := σ_fwd
    invFun := σ_bwd
    left_inv := fun x => by
      refine QuotientAddGroup.induction_on x fun a => ?_
      change qmk (σ0.symm (σ0 a)) = qmk a
      rw [AddEquiv.symm_apply_apply]
    right_inv := fun x => by
      refine QuotientAddGroup.induction_on x fun a => ?_
      change qmk (σ0 (σ0.symm a)) = qmk a
      rw [AddEquiv.apply_symm_apply]
    map_add' := σ_fwd.map_add
  }
  let ι : G →+ L := qmk.comp ι0
  have hσ_comp : (σ : L → L) ∘ qmk = qmk ∘ σ0 := rfl
  have hσs_comp : (σ.symm : L → L) ∘ qmk = qmk ∘ σ0.symm := rfl
  have hσ_cont : Continuous σ := by
    rw [hqmap.continuous_iff, hσ_comp]
    exact hqmk_cont.comp hσ0_cont
  have hσs_cont : Continuous σ.symm := by
    rw [hqmap.continuous_iff, hσs_comp]
    exact hqmk_cont.comp hσ0s_cont
  have hι_cont : Continuous ι := hqmk_cont.comp hι0_cont
  have hι_comm : ∀ x, ι (φ x) = σ (ι x) := fun x => by
    change qmk (ι0 (φ x)) = qmk (σ0 (ι0 x))
    rw [hι0_comm]
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance,
    σ, ι, hσ_cont, hσs_cont, hι_cont, hι_comm, ?_⟩
  intro H _ tH hHgrp hHt2 τ hτ hτs f hf_cont hf_comm
  have hf_iter : ∀ n x, f (φ^[n] x) = τ^[n] (f x) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hf_comm, ih]
  have hτ_inv_iter : ∀ n y, (τ.symm)^[n] (τ^[n] y) = y := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
        AddEquiv.symm_apply_apply, ih]
  have hτ_iter_inv : ∀ n y, τ^[n] ((τ.symm)^[n] y) = y := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
        AddEquiv.apply_symm_apply, ih]
  have hτs_iter_add : ∀ n (y z : H), (τ.symm)^[n] (y + z) = (τ.symm)^[n] y + (τ.symm)^[n] z := by
    intro n
    induction n with
    | zero => intro y z; rfl
    | succ n ih =>
      intro y z
      simp only [Function.iterate_succ_apply', ih, map_add]
  have hτ_inj : ∀ n, Function.Injective (τ^[n]) := fun n => τ.injective.iterate n
  let g0Fun : Loc φ → H := Quotient.lift (fun a => (τ.symm)^[a.2] (f a.1)) (by
    rintro ⟨x, m⟩ ⟨y, n⟩ ⟨k, hk⟩
    dsimp only at hk ⊢
    apply hτ_inj (m + n + k)
    have e1 : m + n + k = (n + k) + m := by omega
    have e2 : m + n + k = (m + k) + n := by omega
    calc τ^[m + n + k] ((τ.symm)^[m] (f x))
        = τ^[n + k] (τ^[m] ((τ.symm)^[m] (f x))) := by rw [e1, Function.iterate_add_apply]
      _ = τ^[n + k] (f x) := by rw [hτ_iter_inv]
      _ = f (φ^[n + k] x) := (hf_iter (n + k) x).symm
      _ = f (φ^[m + k] y) := by rw [hk]
      _ = τ^[m + k] (f y) := hf_iter (m + k) y
      _ = τ^[m + k] (τ^[n] ((τ.symm)^[n] (f y))) := by rw [hτ_iter_inv]
      _ = τ^[m + n + k] ((τ.symm)^[n] (f y)) := by rw [← Function.iterate_add_apply, ← e2])
  let g0 : Loc φ →+ H := {
    toFun := g0Fun
    map_zero' := by
      change (τ.symm)^[0] (f 0) = 0
      simp
    map_add' := fun a b => by
      refine Quotient.inductionOn₂ a b fun ⟨x, m⟩ ⟨y, n⟩ => ?_
      change (τ.symm)^[m + n] (f (φ^[n] x + φ^[m] y)) =
        (τ.symm)^[m] (f x) + (τ.symm)^[n] (f y)
      rw [map_add, hf_iter, hf_iter, hτs_iter_add]
      congr 1
      · rw [Function.iterate_add_apply, hτ_inv_iter]
      · rw [add_comm m n, Function.iterate_add_apply, hτ_inv_iter]
  }
  have hg0i : ∀ x, g0 (ι0 x) = f x := fun _ => rfl
  have hg0s : ∀ a, g0 (σ0 a) = τ (g0 a) := fun a => by
    refine Quotient.inductionOn a fun ⟨x, m⟩ => ?_
    change (τ.symm)^[m] (f (φ x)) = τ ((τ.symm)^[m] (f x))
    rw [hf_comm]
    apply hτ_inj m
    rw [hτ_iter_inv, ← Function.iterate_succ_apply (f := τ) m, Function.iterate_succ_apply' (f := τ) m,
      hτ_iter_inv]
  have hg0_cont : Continuous g0 := by
    let t_ind : TopologicalSpace (Loc φ) := TopologicalSpace.induced g0 tH
    have ht_ind_compat : t_ind ∈ Compat := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hadd : @Continuous (Loc φ × Loc φ) (Loc φ)
            (@instTopologicalSpaceProd _ _ t_ind t_ind) t_ind (fun p => p.1 + p.2) := by
          rw [continuous_induced_rng]
          have h1 : @Continuous (Loc φ × Loc φ) H (@instTopologicalSpaceProd _ _ t_ind t_ind) tH
              (fun p => g0 p.1) :=
            continuous_induced_dom.comp continuous_fst
          have h2 : @Continuous (Loc φ × Loc φ) H (@instTopologicalSpaceProd _ _ t_ind t_ind) tH
              (fun p => g0 p.2) :=
            continuous_induced_dom.comp continuous_snd
          have hsum : @Continuous (Loc φ × Loc φ) H (@instTopologicalSpaceProd _ _ t_ind t_ind) tH
              (fun p => g0 p.1 + g0 p.2) := h1.add h2
          convert hsum using 1
          funext p
          exact map_add g0 p.1 p.2
        have hneg : @Continuous (Loc φ) (Loc φ) t_ind t_ind (fun x => -x) := by
          rw [continuous_induced_rng]
          have h1 : @Continuous (Loc φ) H t_ind tH g0 := continuous_induced_dom
          have hng : @Continuous (Loc φ) H t_ind tH (fun x => -(g0 x)) := h1.neg
          convert hng using 1
          funext x
          exact map_neg g0 x
        exact @IsTopologicalAddGroup.mk (Loc φ) t_ind _ ⟨hadd⟩ ⟨hneg⟩
      · rw [continuous_induced_rng]
        have heq : (g0 ∘ ι0 : G → H) = f := funext hg0i
        rw [heq]; exact hf_cont
      · rw [continuous_induced_rng]
        have heq : (g0 ∘ σ0 : Loc φ → H) = τ ∘ g0 := funext hg0s
        rw [heq]
        exact hτ.comp continuous_induced_dom
      · rw [continuous_induced_rng]
        have hg0s' : ∀ a, g0 (σ0.symm a) = τ.symm (g0 a) := fun a => by
          apply τ.injective
          rw [← hg0s, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
        have heq : (g0 ∘ σ0.symm : Loc φ → H) = τ.symm ∘ g0 := funext hg0s'
        rw [heq]
        exact hτs.comp continuous_induced_dom
    exact cont_mono (ht0_le t_ind ht_ind_compat) le_rfl continuous_induced_dom
  have hN_ker : ∀ x ∈ N, g0 x = 0 := by
    have hcl_pre : IsClosed (g0 ⁻¹' ({0} : Set H)) := isClosed_singleton.preimage hg0_cont
    have hsub : closure ({0} : Set (Loc φ)) ⊆ g0 ⁻¹' ({0} : Set H) :=
      closure_minimal (by intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; simp) hcl_pre
    intro x hx
    exact hsub hx
  let g : L →+ H := QuotientAddGroup.lift N g0 hN_ker
  have hg_cont : Continuous g := by
    rw [hqmap.continuous_iff]
    exact hg0_cont
  refine ⟨g, ⟨hg_cont, fun x => hg0i x, fun x => ?_⟩, fun g' ⟨_, hg'i, hg's⟩ => ?_⟩
  · refine QuotientAddGroup.induction_on x fun a => ?_
    exact hg0s a
  · apply AddMonoidHom.ext
    intro x
    refine QuotientAddGroup.induction_on x fun a => ?_
    refine Quotient.inductionOn a fun ⟨y, m⟩ => ?_
    have hstep : ∀ z : Loc φ, g' (qmk (locUnshiftFun φ z)) = τ.symm (g' (qmk z)) := by
      intro z
      apply τ.injective
      have h1 : g' (σ (qmk (locUnshiftFun φ z))) = τ (g' (qmk (locUnshiftFun φ z))) :=
        hg's (qmk (locUnshiftFun φ z))
      have h2 : σ (qmk (locUnshiftFun φ z)) = qmk z := by
        change qmk (locShiftFun φ (locUnshiftFun φ z)) = qmk z
        rw [locShift_unshift]
      rw [h2] at h1
      rw [← h1, AddEquiv.apply_symm_apply]
    have hiter : ∀ n (z : Loc φ),
        g' (qmk ((locUnshiftFun φ)^[n] z)) = (τ.symm)^[n] (g' (qmk z)) := by
      intro n
      induction n with
      | zero => intro z; rfl
      | succ n ih =>
        intro z
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep, ih]
    change g' (qmk (locMk φ y m)) = (τ.symm)^[m] (f y)
    rw [locMk_eq_unshift_iter, hiter]
    exact congrArg ((τ.symm)^[m]) (hg'i y)

end OMA.S_mo_374403

theorem OMA.solution : type_of% @OMA.S_mo_374403.main :=
  OMA.S_mo_374403.invert_endo_universal
