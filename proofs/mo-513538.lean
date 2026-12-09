import OMAStatements.S_mo_513538

namespace MO513538

open OMA.S_mo_513538

/-- Two families agree on every set supported by their shared anchor. -/
def AgreeOn {A B : Finset ℕ} (F : Family A) (G : Family B) (S : Finset ℕ) : Prop :=
  ∀ T : Finset ℕ, T ⊆ S → (T ∈ F.members ↔ T ∈ G.members)

private theorem mixed_inter_mem {A B : Finset ℕ} (F : Family A) (G : Family B)
    (hFA : A ∩ B ∈ F.members) (hGB : A ∩ B ∈ G.members)
    (h : AgreeOn F G (A ∩ B)) {X Y : Finset ℕ}
    (hX : X ∈ F.members) (hY : Y ∈ G.members) :
    X ∩ Y ∈ F.members := by
  have htrace : Y ∩ (A ∩ B) ∈ F.members :=
    (h _ Finset.inter_subset_right).mpr (G.inter_mem hY hGB)
  have he : X ∩ Y = (X ∩ (A ∩ B)) ∩ (Y ∩ (A ∩ B)) := by
    ext x
    simp only [Finset.mem_inter]
    exact ⟨fun ⟨hx, hy⟩ =>
      ⟨⟨hx, F.subset_ground hX hx, G.subset_ground hY hy⟩,
        ⟨hy, F.subset_ground hX hx, G.subset_ground hY hy⟩⟩,
      fun h => ⟨h.1.1, h.2.1⟩⟩
  rw [he]
  exact F.inter_mem (F.inter_mem hX hFA) htrace

private theorem subset_ground_union {A B : Finset ℕ} (F : Family A) (G : Family B)
    {T : Finset ℕ} (hT : T ∈ insert (A ∪ B) (F.members ∪ G.members)) : T ⊆ A ∪ B := by
  rcases Finset.mem_insert.mp hT with rfl | hT
  · exact Finset.Subset.rfl
  · rcases Finset.mem_union.mp hT with hF | hG
    · exact (F.subset_ground hF).trans Finset.subset_union_left
    · exact (G.subset_ground hG).trans Finset.subset_union_right

/-- Glue two families with matching traces on the intersection of their grounds. -/
def amalgam {A B : Finset ℕ} (F : Family A) (G : Family B)
    (hFA : A ∩ B ∈ F.members) (hGB : A ∩ B ∈ G.members)
    (h : AgreeOn F G (A ∩ B)) : Family (A ∪ B) where
  members := insert (A ∪ B) (F.members ∪ G.members)
  empty_mem := Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl F.empty_mem))
  ground_mem := Finset.mem_insert_self _ _
  subset_ground := subset_ground_union F G
  inter_mem := by
    intro X Y hX hY
    have hXu := subset_ground_union F G hX
    have hYu := subset_ground_union F G hY
    rcases Finset.mem_insert.mp hX with rfl | hX
    · rwa [Finset.inter_eq_right.mpr hYu]
    rcases Finset.mem_insert.mp hY with rfl | hY
    · rw [Finset.inter_eq_left.mpr hXu]
      exact Finset.mem_insert_of_mem hX
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union.mpr
    rcases Finset.mem_union.mp hX with hX | hX <;>
      rcases Finset.mem_union.mp hY with hY | hY
    · exact Or.inl (F.inter_mem hX hY)
    · exact Or.inl (mixed_inter_mem F G hFA hGB h hX hY)
    · exact Or.inl (Finset.inter_comm Y X ▸ mixed_inter_mem F G hFA hGB h hY hX)
    · exact Or.inr (G.inter_mem hX hY)

theorem amalgam_trace_left {A B : Finset ℕ} (F : Family A) (G : Family B)
    (hFA : A ∩ B ∈ F.members) (hGB : A ∩ B ∈ G.members)
    (h : AgreeOn F G (A ∩ B)) :
    AgreeOn (amalgam F G hFA hGB h) F A := by
  intro T hT
  constructor
  · intro hm
    rcases Finset.mem_insert.mp hm with rfl | hm
    · have he := Finset.Subset.antisymm hT (Finset.subset_union_left : A ⊆ A ∪ B)
      exact he.symm ▸ F.ground_mem
    · rcases Finset.mem_union.mp hm with hm | hm
      · exact hm
      · exact (h T (fun x hx => Finset.mem_inter.mpr ⟨hT hx, G.subset_ground hm hx⟩)).mpr hm
  · intro hm
    exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl hm))

theorem amalgam_trace_right {A B : Finset ℕ} (F : Family A) (G : Family B)
    (hFA : A ∩ B ∈ F.members) (hGB : A ∩ B ∈ G.members)
    (h : AgreeOn F G (A ∩ B)) :
    AgreeOn (amalgam F G hFA hGB h) G B := by
  intro T hT
  constructor
  · intro hm
    rcases Finset.mem_insert.mp hm with rfl | hm
    · have he := Finset.Subset.antisymm hT (Finset.subset_union_right : B ⊆ A ∪ B)
      exact he.symm ▸ G.ground_mem
    · rcases Finset.mem_union.mp hm with hm | hm
      · exact (h T (fun x hx => Finset.mem_inter.mpr ⟨F.subset_ground hm hx, hT hx⟩)).mp hm
      · exact hm
  · intro hm
    exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr hm))

/-- Transport a finite family along a map that is injective on its ground. -/
def imageFamily {A : Finset ℕ} (F : Family A) (f : ℕ → ℕ)
    (hf : Set.InjOn f (A : Set ℕ)) : Family (A.image f) where
  members := F.members.image (fun T => T.image f)
  empty_mem := Finset.mem_image.mpr ⟨∅, F.empty_mem, Finset.image_empty f⟩
  ground_mem := Finset.mem_image_of_mem _ F.ground_mem
  subset_ground := by
    intro T hT
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hT
    exact Finset.image_subset_image (F.subset_ground hX)
  inter_mem := by
    intro U V hU hV
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hV
    refine Finset.mem_image.mpr ⟨X ∩ Y, F.inter_mem hX hY, ?_⟩
    apply Finset.image_inter_of_injOn X Y
    apply hf.mono
    rw [← Finset.coe_union]
    exact Finset.union_subset (F.subset_ground hX) (F.subset_ground hY)

theorem mem_imageFamily {A : Finset ℕ} (F : Family A) (f : ℕ → ℕ)
    (hf : Set.InjOn f (A : Set ℕ)) {X : Finset ℕ} (hX : X ⊆ A) :
    X ∈ F.members ↔ X.image f ∈ (imageFamily F f hf).members := by
  constructor
  · exact Finset.mem_image_of_mem _
  · intro hm
    obtain ⟨Y, hY, he⟩ := Finset.mem_image.mp hm
    rwa [← (Finset.image_eq_image_iff_of_injOn hf (F.subset_ground hY) hX).mp he]

/-- Extend an anchor isomorphism by placing all new points beyond the current ground. -/
theorem extend_finite {A B S T : Finset ℕ} (F : Family A) (G : Family B)
    (hS : S ∈ F.members) (hT : T ∈ G.members)
    (iso : LocalIso (F.members : Set (Finset ℕ)) (G.members : Set (Finset ℕ)) S T) :
    ∃ (D : Finset ℕ) (H : Family D), B ⊆ D ∧ AgreeOn H G B ∧
      ∃ C ∈ H.members,
        ∃ g : LocalIso (F.members : Set (Finset ℕ)) (H.members : Set (Finset ℕ)) A C,
          Set.EqOn g.pointMap iso.pointMap (S : Set ℕ) := by
  let f (n : ℕ) := if n ∈ S then iso.pointMap n else B.sup id + 1 + n
  have fresh {n : ℕ} (hn : n ∉ S) : f n ∉ B := by
    intro hb
    have hh : f n ≤ B.sup id := Finset.le_sup (f := id) hb
    simp only [f, if_neg hn] at hh
    omega
  have maps {n : ℕ} (hn : n ∈ S) : f n ∈ T := by
    have ht : iso.pointMap n ∈ T := iso.bijOn.mapsTo hn
    simpa only [f, if_pos hn] using ht
  have hf : Set.InjOn f (A : Set ℕ) := by
    intro x hx y hy he
    by_cases hxs : x ∈ S <;> by_cases hys : y ∈ S
    · exact iso.bijOn.injOn hxs hys (by simpa only [f, if_pos hxs, if_pos hys] using he)
    · exact (fresh hys (he ▸ G.subset_ground hT (maps hxs))).elim
    · exact (fresh hxs (he.symm ▸ G.subset_ground hT (maps hys))).elim
    · simp only [f, if_neg hxs, if_neg hys, Nat.add_left_cancel_iff] at he
      exact he
  have hST : S.image f = T := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact maps hy
    · intro hx
      obtain ⟨y, hy, he⟩ := iso.bijOn.surjOn hx
      have hy' : y ∈ S := hy
      exact Finset.mem_image.mpr ⟨y, hy', by simpa only [f, if_pos hy'] using he⟩
  let C := A.image f
  let J := imageFamily F f hf
  have hCT : C ∩ B = T := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx, hxB⟩ := Finset.mem_inter.mp hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact maps (by by_contra hn; exact fresh hn hxB)
    · intro hx
      apply Finset.mem_inter.mpr
      refine ⟨Finset.image_subset_image (F.subset_ground hS) ?_, G.subset_ground hT hx⟩
      rwa [hST]
  have hTJ : T ∈ J.members := by
    rw [← hST]
    exact (mem_imageFamily F f hf (F.subset_ground hS)).mp hS
  have hAgree : AgreeOn J G (C ∩ B) := by
    rw [hCT]
    intro X hX
    have hpre : X ⊆ S.image f := hST.symm ▸ hX
    obtain ⟨Y, hY, rfl⟩ := Finset.subset_image_iff.mp hpre
    have hy : Y.image f = Y.image iso.pointMap :=
      Finset.image_congr (fun n hn => by simp only [f, if_pos (hY hn)])
    exact (mem_imageFamily F f hf (hY.trans (F.subset_ground hS))).symm.trans
      (by rw [hy]; exact iso.mem_iff Y hY)
  let H := amalgam J G (hCT.symm ▸ hTJ) (hCT.symm ▸ hT) hAgree
  have hHC : AgreeOn H J C := amalgam_trace_left _ _ _ _ _
  have hHB : AgreeOn H G B := amalgam_trace_right _ _ _ _ _
  refine ⟨C ∪ B, H, Finset.subset_union_right, hHB, C,
    (hHC C Finset.Subset.rfl).mpr J.ground_mem, ?_⟩
  refine ⟨⟨f, ?_, ?_⟩, fun n hn => if_pos hn⟩
  · exact ⟨fun _ h => Finset.mem_image_of_mem _ h, hf, Finset.surjOn_iff_subset_image.mpr Finset.Subset.rfl⟩
  · intro X hX
    exact (mem_imageFamily F f hf hX).trans
      ((hHC _ (Finset.image_subset_image hX)).symm)

end MO513538

namespace MO513538

open OMA.S_mo_513538

structure Stage where
  ground : Finset ℕ
  family : Family ground

def Stage.Preserves (P Q : Stage) : Prop :=
  P.ground ⊆ Q.ground ∧ AgreeOn Q.family P.family P.ground

theorem Stage.Preserves.refl (P : Stage) : P.Preserves P :=
  ⟨Finset.Subset.rfl, fun _ _ => Iff.rfl⟩

theorem Stage.Preserves.trans {P Q R : Stage} (hPQ : P.Preserves Q)
    (hQR : Q.Preserves R) : P.Preserves R :=
  ⟨hPQ.1.trans hQR.1, fun X hX => (hQR.2 X (hX.trans hPQ.1)).trans (hPQ.2 X hX)⟩

def Stage.addPoint (P : Stage) (n : ℕ) : Stage where
  ground := insert n P.ground
  family :=
    { members := insert (insert n P.ground) P.family.members
      empty_mem := Finset.mem_insert_of_mem P.family.empty_mem
      ground_mem := Finset.mem_insert_self _ _
      subset_ground := by
        intro X hX
        rcases Finset.mem_insert.mp hX with rfl | hX
        · exact Finset.Subset.rfl
        · exact (P.family.subset_ground hX).trans (Finset.subset_insert _ _)
      inter_mem := by
        intro X Y hX hY
        have sub {Z : Finset ℕ} (hZ : Z ∈ P.family.members) :
            Z ⊆ insert n P.ground :=
          (P.family.subset_ground hZ).trans (Finset.subset_insert _ _)
        rcases Finset.mem_insert.mp hX with rfl | hx <;>
          rcases Finset.mem_insert.mp hY with rfl | hy
        · rw [Finset.inter_self]
          exact Finset.mem_insert_self _ _
        · rwa [Finset.inter_eq_right.mpr (sub hy)]
        · rwa [Finset.inter_eq_left.mpr (sub hx)]
        · exact Finset.mem_insert_of_mem (P.family.inter_mem hx hy) }

theorem Stage.addPoint_preserves (P : Stage) (n : ℕ) : P.Preserves (P.addPoint n) := by
  refine ⟨Finset.subset_insert _ _, fun X hX => ⟨?_, Finset.mem_insert_of_mem⟩⟩
  intro hm
  rcases Finset.mem_insert.mp hm with rfl | h
  · have h := Finset.Subset.antisymm hX (Finset.subset_insert n P.ground)
    exact h.symm ▸ P.family.ground_mem
  · exact h

abbrev Request := Finset ℕ × Finset (Finset ℕ) × Finset ℕ × Finset ℕ × Finset (ℕ × ℕ)

def Request.pointMap (r : Request) (n : ℕ) : ℕ :=
  (r.2.2.2.2.filter (fun p => p.1 = n)).sup Prod.snd

def Request.ofIso {A S T : Finset ℕ} (F : Family A) (f : ℕ → ℕ) : Request :=
  (A, F.members, S, T, S.image (fun n => (n, f n)))

theorem Request.ofIso_agrees {A S T : Finset ℕ} (F : Family A) (f : ℕ → ℕ) :
    Set.EqOn (Request.ofIso (S := S) (T := T) F f).pointMap f (S : Set ℕ) := by
  intro n hn
  have he : (S.image (fun m => (m, f m))).filter (fun p => p.1 = n) = {(n, f n)} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨m, hm, rfl⟩, rfl⟩
      rfl
    · rintro rfl
      exact ⟨⟨n, hn, rfl⟩, rfl⟩
  change ((S.image (fun m => (m, f m))).filter (fun p => p.1 = n)).sup Prod.snd = f n
  rw [he, Finset.sup_singleton]

noncomputable def requestAt : ℕ → Request :=
  fun i => (Classical.choose (exists_surjective_nat Request)) (Nat.unpair i).1

theorem exists_requestAt_after (r : Request) (n : ℕ) : ∃ i ≥ n, requestAt i = r := by
  obtain ⟨k, hk⟩ := Classical.choose_spec (exists_surjective_nat Request) r
  exact ⟨Nat.pair k n, Nat.right_le_pair _ _, by simpa only [requestAt, Nat.unpair_pair] using hk⟩

def Stage.Realizes (P : Stage) (r : Request) : Prop :=
  ∃ C ∈ P.family.members,
    ∃ g : LocalIso (r.2.1 : Set (Finset ℕ)) (P.family.members : Set (Finset ℕ)) r.1 C,
      Set.EqOn g.pointMap r.pointMap (r.2.2.1 : Set ℕ)

noncomputable def Stage.serve (P : Stage) (r : Request) : Stage := by
  classical
  exact if h : ∃ Q : Stage, P.Preserves Q ∧ Q.Realizes r then Classical.choose h else P

theorem Stage.serve_preserves (P : Stage) (r : Request) : P.Preserves (P.serve r) := by
  classical
  unfold Stage.serve
  split
  next h => exact (Classical.choose_spec h).1
  · exact Stage.Preserves.refl _

theorem Stage.serve_realizes (P : Stage) (r : Request)
    (h : ∃ Q : Stage, P.Preserves Q ∧ Q.Realizes r) : (P.serve r).Realizes r := by
  classical
  rw [Stage.serve, dif_pos h]
  exact (Classical.choose_spec h).2

def emptyStage : Stage where
  ground := ∅
  family :=
    { members := {∅}
      empty_mem := Finset.mem_singleton_self _
      ground_mem := Finset.mem_singleton_self _
      subset_ground := by simp
      inter_mem := by simp }

noncomputable def stageAt : ℕ → Stage
  | 0 => emptyStage
  | n+1 => ((stageAt n).addPoint n).serve (requestAt n)

theorem stageAt_preserves {i j : ℕ} (h : i ≤ j) : (stageAt i).Preserves (stageAt j) := by
  induction j, h using Nat.le_induction with
  | base => exact Stage.Preserves.refl _
  | succ j _ ih =>
    exact ih.trans (((stageAt j).addPoint_preserves j).trans (Stage.serve_preserves _ _))

theorem Stage.Preserves.mem_mono {P Q : Stage} (h : P.Preserves Q)
    {X : Finset ℕ} (hX : X ∈ P.family.members) : X ∈ Q.family.members :=
  (h.2 X (P.family.subset_ground hX)).mpr hX

def limitFamily : Set (Finset ℕ) := {X | ∃ i, X ∈ (stageAt i).family.members}

theorem mem_limit_iff_stage {i : ℕ} {X : Finset ℕ} (hX : X ⊆ (stageAt i).ground) :
    X ∈ limitFamily ↔ X ∈ (stageAt i).family.members := by
  constructor
  · rintro ⟨j, hj⟩
    have hi := stageAt_preserves (Nat.le_max_left i j)
    have hj' := (stageAt_preserves (Nat.le_max_right i j)).mem_mono hj
    exact (hi.2 X hX).mp hj'
  · exact fun h => ⟨i, h⟩

theorem point_mem_stage (n : ℕ) : n ∈ (stageAt (n+1)).ground :=
  (Stage.serve_preserves _ _).1 (Finset.mem_insert_self _ _)

theorem limit_ground_cofinal (X : Finset ℕ) : ∃ i, X ⊆ (stageAt i).ground := by
  refine ⟨X.sup id + 1, fun n hn => ?_⟩
  have hn' : n ≤ X.sup id := Finset.le_sup (f := id) hn
  exact (stageAt_preserves (Nat.succ_le_succ hn')).1 (point_mem_stage n)

theorem limit_inter {X Y : Finset ℕ} (hX : X ∈ limitFamily) (hY : Y ∈ limitFamily) :
    X ∩ Y ∈ limitFamily := by
  obtain ⟨i, hi⟩ := hX
  obtain ⟨j, hj⟩ := hY
  exact ⟨max i j, (stageAt (max i j)).family.inter_mem
    ((stageAt_preserves (Nat.le_max_left i j)).mem_mono hi)
    ((stageAt_preserves (Nat.le_max_right i j)).mem_mono hj)⟩

theorem limit_extension {A S : Finset ℕ} (F : Family A) (hS : S ∈ F.members)
    {T : Finset ℕ} (hT : T ∈ limitFamily)
    (iso : LocalIso (F.members : Set (Finset ℕ)) limitFamily S T) :
    ∃ C ∈ limitFamily, ∃ g : LocalIso (F.members : Set (Finset ℕ)) limitFamily A C,
      Set.EqOn g.pointMap iso.pointMap (S : Set ℕ) := by
  let r := Request.ofIso (S := S) (T := T) F iso.pointMap
  obtain ⟨j, hj⟩ := hT
  obtain ⟨i, hji, hi⟩ := exists_requestAt_after r j
  let P := (stageAt i).addPoint i
  have hp := ((stageAt_preserves hji).trans ((stageAt i).addPoint_preserves i)).mem_mono hj
  have hl {X : Finset ℕ} (hX : X ⊆ T) :
      X ∈ limitFamily ↔ X ∈ P.family.members := by
    have hXi : X ⊆ (stageAt i).ground :=
      hX.trans ((stageAt i).family.subset_ground ((stageAt_preserves hji).mem_mono hj))
    exact (mem_limit_iff_stage hXi).trans (((stageAt i).addPoint_preserves i).2 X hXi).symm
  let iso' : LocalIso (F.members : Set (Finset ℕ)) (P.family.members : Set (Finset ℕ)) S T :=
    ⟨iso.pointMap, iso.bijOn, fun X hX => (iso.mem_iff X hX).trans
      (hl (Finset.mapsTo_iff_image_subset.mp (iso.bijOn.mapsTo.mono_left hX)))⟩
  obtain ⟨D, H, hD, hAgree, C, hC, g, hg⟩ := extend_finite F P.family hS hp iso'
  have hex : ∃ Q : Stage, P.Preserves Q ∧ Q.Realizes r :=
    ⟨⟨D,H⟩, ⟨hD,hAgree⟩, C, hC, g, fun _ hn =>
      (hg hn).trans (Request.ofIso_agrees (T := T) F iso.pointMap hn).symm⟩
  have hr : (stageAt (i+1)).Realizes r := by
    change (P.serve (requestAt i)).Realizes r
    rw [hi]
    exact Stage.serve_realizes P r hex
  obtain ⟨C, hC, g, hg⟩ := hr
  refine ⟨C, ⟨i+1, hC⟩, ⟨g.pointMap, g.bijOn, ?_⟩, ?_⟩
  · intro X hX
    exact (g.mem_iff X hX).trans (mem_limit_iff_stage
      ((Finset.mapsTo_iff_image_subset.mp (g.bijOn.mapsTo.mono_left hX)).trans
        ((stageAt (i+1)).family.subset_ground hC))).symm
  · intro n hn
    exact (hg hn).trans (Request.ofIso_agrees (T := T) F iso.pointMap hn)

theorem limit_universal (A : Finset ℕ) (F : Family A) :
    ∃ B ∈ limitFamily, Nonempty (LocalIso (F.members : Set (Finset ℕ)) limitFamily A B) := by
  have h0 : (∅ : Finset ℕ) ∈ limitFamily := ⟨0, emptyStage.family.empty_mem⟩
  have iso : LocalIso (F.members : Set (Finset ℕ)) limitFamily ∅ ∅ :=
    ⟨id, by simp, fun X hX => by
      have h := Finset.subset_empty.mp hX
      subst X
      simpa only [Finset.image_empty, Finset.mem_coe] using (iff_of_true F.empty_mem h0)⟩
  obtain ⟨B,hB,g,_⟩ := limit_extension F F.empty_mem h0 iso
  exact ⟨B,hB,⟨g⟩⟩

end MO513538

namespace MO513538

open OMA.S_mo_513538

/-- The family induced by the limit below a member. -/
noncomputable def familyWithin (A : Finset ℕ) (hA : A ∈ limitFamily) : Family A := by
  classical
  refine
    { members := A.powerset.filter (fun X => X ∈ limitFamily)
      empty_mem := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
        ⟨0, emptyStage.family.empty_mem⟩⟩
      ground_mem := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hA⟩
      subset_ground := fun hX => Finset.mem_powerset.mp (Finset.mem_filter.mp hX).1
      inter_mem := ?_ }
  intro X Y hX hY
  obtain ⟨hXs, hXu⟩ := Finset.mem_filter.mp hX
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.inter_subset_left.trans (Finset.mem_powerset.mp hXs)),
      limit_inter hXu (Finset.mem_filter.mp hY).2⟩

theorem mem_familyWithin {A X : Finset ℕ} (hA : A ∈ limitFamily) (hX : X ⊆ A) :
    X ∈ (familyWithin A hA).members ↔ X ∈ limitFamily := by
  classical
  exact ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hX, h⟩⟩

theorem localIso_inverse {F G : Set (Finset ℕ)} {A B : Finset ℕ}
    (f : LocalIso F G A B) :
    ∃ g : LocalIso G F B A,
      Set.InvOn g.pointMap f.pointMap (A : Set ℕ) (B : Set ℕ) := by
  let g := Function.invFunOn f.pointMap (A : Set ℕ)
  have hi : Set.InvOn g f.pointMap (A : Set ℕ) (B : Set ℕ) := f.bijOn.invOn_invFunOn
  have hb : Set.BijOn g (B : Set ℕ) (A : Set ℕ) := f.bijOn.symm hi.symm
  refine ⟨⟨g, hb, ?_⟩, hi⟩
  intro X hX
  have hg : X.image g ⊆ A := Finset.mapsTo_iff_image_subset.mp (hb.mapsTo.mono_left hX)
  have he : (X.image g).image f.pointMap = X := by
    rw [Finset.image_image]
    exact (Finset.image_congr (fun _ hx => hi.2 (hX hx))).trans Finset.image_id
  simpa only [he] using (f.mem_iff _ hg).symm

theorem limit_extend_domain {A B : Finset ℕ} (hA : A ∈ limitFamily) (n : ℕ)
    (hB : B ∈ limitFamily) (f : LocalIso limitFamily limitFamily A B) :
    ∃ D ∈ limitFamily, ∃ E ∈ limitFamily, A ⊆ D ∧ n ∈ D ∧ B ⊆ E ∧
      ∃ g : LocalIso limitFamily limitFamily D E,
        Set.EqOn g.pointMap f.pointMap (A : Set ℕ) := by
  obtain ⟨i, hi⟩ := limit_ground_cofinal (insert n A)
  let D := (stageAt i).ground
  have hD : D ∈ limitFamily := ⟨i, (stageAt i).family.ground_mem⟩
  have hAD : A ⊆ D := (Finset.subset_insert _ _).trans hi
  let F := familyWithin D hD
  let f' : LocalIso (F.members : Set (Finset ℕ)) limitFamily A B :=
    ⟨f.pointMap, f.bijOn, fun X hX =>
      (mem_familyWithin hD (hX.trans hAD)).trans (f.mem_iff X hX)⟩
  obtain ⟨E, hE, g, hg⟩ := limit_extension F ((mem_familyWithin hD hAD).mpr hA) hB f'
  have hBE : B ⊆ E := by
    intro b hb
    obtain ⟨a, ha, he⟩ := f.bijOn.surjOn hb
    have hh := g.bijOn.mapsTo (hAD ha)
    rwa [hg ha, he] at hh
  refine ⟨D, hD, E, hE, hAD, hi (Finset.mem_insert_self _ _), hBE, ⟨g.pointMap, g.bijOn, ?_⟩, hg⟩
  intro X hX
  exact (mem_familyWithin hD hX).symm.trans (g.mem_iff X hX)

structure PartialIso where
  left : Finset ℕ
  right : Finset ℕ
  left_mem : left ∈ limitFamily
  right_mem : right ∈ limitFamily
  iso : LocalIso limitFamily limitFamily left right

def PartialIso.Extends (p q : PartialIso) : Prop :=
  p.left ⊆ q.left ∧ p.right ⊆ q.right ∧ Set.EqOn q.iso.pointMap p.iso.pointMap (p.left : Set ℕ)

theorem PartialIso.Extends.refl (p : PartialIso) : p.Extends p :=
  ⟨Finset.Subset.rfl, Finset.Subset.rfl, fun _ _ => rfl⟩

theorem PartialIso.Extends.trans {p q r : PartialIso} (hpq : p.Extends q)
    (hqr : q.Extends r) : p.Extends r :=
  ⟨hpq.1.trans hqr.1, hpq.2.1.trans hqr.2.1,
    fun _ hx => (hqr.2.2 (hpq.1 hx)).trans (hpq.2.2 hx)⟩

theorem PartialIso.extend_left (p : PartialIso) (n : ℕ) :
    ∃ q, p.Extends q ∧ n ∈ q.left := by
  obtain ⟨D, hD, E, hE, hA, hn, hB, g, hg⟩ :=
    limit_extend_domain p.left_mem n p.right_mem p.iso
  exact ⟨⟨D,E,hD,hE,g⟩, ⟨hA,hB,hg⟩, hn⟩

theorem PartialIso.extend_right (p : PartialIso) (n : ℕ) :
    ∃ q, p.Extends q ∧ n ∈ q.right := by
  obtain ⟨f, hf⟩ := localIso_inverse p.iso
  obtain ⟨q, hq, hn⟩ := PartialIso.extend_left ⟨p.right,p.left,p.right_mem,p.left_mem,f⟩ n
  obtain ⟨g, hg⟩ := localIso_inverse q.iso
  refine ⟨⟨q.right,q.left,q.right_mem,q.left_mem,g⟩, ⟨hq.2.1,hq.1,?_⟩, hn⟩
  intro x hx
  have hy : p.iso.pointMap x ∈ p.right := p.iso.bijOn.mapsTo hx
  have he := (hq.2.2 hy).trans (hf.1 hx)
  simpa only [he] using hg.1 (hq.1 hy)

theorem PartialIso.extend_both (p : PartialIso) (n : ℕ) :
    ∃ q, p.Extends q ∧ n ∈ q.left ∧ n ∈ q.right := by
  obtain ⟨q, hpq, hq⟩ := p.extend_left n
  obtain ⟨r, hqr, hr⟩ := q.extend_right n
  exact ⟨r, hpq.trans hqr, hqr.1 hq, hr⟩

noncomputable def isoAt (p : PartialIso) : ℕ → PartialIso
  | 0 => p
  | n+1 => Classical.choose ((isoAt p n).extend_both n)

theorem isoAt_succ (p : PartialIso) (n : ℕ) :
    (isoAt p n).Extends (isoAt p (n+1)) ∧
      n ∈ (isoAt p (n+1)).left ∧ n ∈ (isoAt p (n+1)).right :=
  Classical.choose_spec ((isoAt p n).extend_both n)

theorem isoAt_extends (p : PartialIso) {i j : ℕ} (h : i ≤ j) :
    (isoAt p i).Extends (isoAt p j) := by
  induction j, h using Nat.le_induction with
  | base => exact PartialIso.Extends.refl _
  | succ j _ ih => exact ih.trans (isoAt_succ p j).1

noncomputable def limitMap (p : PartialIso) (n : ℕ) : ℕ :=
  (isoAt p (n+1)).iso.pointMap n

theorem limitMap_agrees (p : PartialIso) {i n : ℕ} (hn : n ∈ (isoAt p i).left) :
    limitMap p n = (isoAt p i).iso.pointMap n := by
  have h₁ := isoAt_extends p (Nat.le_max_left (n+1) i)
  have h₂ := isoAt_extends p (Nat.le_max_right (n+1) i)
  exact (h₁.2.2 (isoAt_succ p n).2.1).symm.trans (h₂.2.2 hn)

theorem limitMap_bijective (p : PartialIso) : Function.Bijective (limitMap p) := by
  constructor
  · intro x y he
    let i := max (x+1) (y+1)
    have hx : x ∈ (isoAt p i).left :=
      (isoAt_extends p (Nat.le_max_left _ _)).1 (isoAt_succ p x).2.1
    have hy : y ∈ (isoAt p i).left :=
      (isoAt_extends p (Nat.le_max_right _ _)).1 (isoAt_succ p y).2.1
    exact (isoAt p i).iso.bijOn.injOn hx hy
      ((limitMap_agrees p hx).symm.trans (he.trans (limitMap_agrees p hy)))
  · intro n
    obtain ⟨x, hx, he⟩ := (isoAt p (n+1)).iso.bijOn.surjOn (isoAt_succ p n).2.2
    exact ⟨x, (limitMap_agrees p hx).trans he⟩

theorem limit_homogeneous {A B : Finset ℕ} (hA : A ∈ limitFamily) (hB : B ∈ limitFamily)
    (f : LocalIso limitFamily limitFamily A B) :
    ∃ σ : Equiv.Perm ℕ, Set.EqOn σ f.pointMap (A : Set ℕ) ∧
      ∀ S : Finset ℕ, S ∈ limitFamily ↔ S.image σ ∈ limitFamily := by
  let p : PartialIso := ⟨A,B,hA,hB,f⟩
  let σ : Equiv.Perm ℕ := Equiv.ofBijective (limitMap p) (limitMap_bijective p)
  refine ⟨σ, fun n hn => limitMap_agrees p (i := 0) hn, ?_⟩
  intro S
  let i := S.sup id + 1
  have hS : S ⊆ (isoAt p i).left := by
    intro n hn
    have hn' : n ≤ S.sup id := Finset.le_sup (f := id) hn
    exact (isoAt_extends p (Nat.succ_le_succ hn')).1 (isoAt_succ p n).2.1
  have he : S.image σ = S.image (isoAt p i).iso.pointMap :=
    Finset.image_congr (fun _ hn => limitMap_agrees p (hS hn))
  rw [he]
  exact (isoAt p i).iso.mem_iff S hS

end MO513538

theorem OMA.solution : type_of% @OMA.S_mo_513538.main := by
  refine ⟨MO513538.limitFamily, Set.to_countable _, ⟨0, MO513538.emptyStage.family.empty_mem⟩,
    fun _ hX _ hY => MO513538.limit_inter hX hY, MO513538.limit_universal, ?_, ?_⟩
  · exact fun _ F _ hS _ hT iso => MO513538.limit_extension F hS hT iso
  · exact fun _ hA _ hB f => MO513538.limit_homogeneous hA hB f
