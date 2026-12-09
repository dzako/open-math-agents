import OMAStatements.S_mo_187968

/-!
Disproof of OMA.S_mo_187968.main (question by Ali Taghavi, https://mathoverflow.net/questions/187968).
Counterexample: X = {(y, p) ∈ ∏ₙ (S¹ × [0,1]) × P : at most one coordinate of y is not a marked
point (2ⁿ-th root on the bottom circle), and p ≠ 0 forces all coordinates marked},
P = {0} ∪ {1/(k+1)}. Rotating coordinate n gives free ℤ/2ⁿ-actions. Every homeomorphism preserves
the vertex set and the "agree on the first j coordinates" relations, so the divisible Prüfer group
acts trivially on these finite partitions and its element of order 2 fixes a vertex.
-/

open Set Topology Filter

namespace OMA.MO187968

abbrev C1 := AddCircle (1:ℝ)
abbrev L := C1 × ℝ

def A (j : ℕ) : Set L := Set.range (fun g : ZMod (2^j) => ((ZMod.toAddCircle g : C1), (0:ℝ)))

lemma A_finite (j : ℕ) : (A j).Finite := Set.finite_range _

lemma A_closed (j : ℕ) : IsClosed (A j) := (A_finite j).isClosed

lemma A_encard (j : ℕ) : (A j).encard = 2 ^ j := by
  unfold A
  rw [← Set.image_univ, Function.Injective.encard_image, Set.encard_univ]
  · simp
  · intro a b h
    simp only [Prod.mk.injEq, and_true] at h
    exact ZMod.toAddCircle_injective _ h

lemma A_snd {j : ℕ} {q : L} (h : q ∈ A j) : q.2 = 0 := by
  obtain ⟨g, rfl⟩ := h; rfl

def P : Set ℝ := insert 0 (range fun k : ℕ => 1 / ((k:ℝ) + 1))

lemma P_compact : IsCompact P := tendsto_one_div_add_atTop_nhds_zero_nat.isCompact_insert_range

lemma P_countable : P.Countable := (countable_range _).insert 0

lemma P_sub : P ⊆ Icc 0 1 := by
  rintro x (rfl | ⟨k, rfl⟩)
  · simp
  · constructor
    · positivity
    · rw [div_le_one (by positivity)]; simp

def S : Set ((ℕ → L) × ℝ) := {z | (∀ j, (z.1 j).2 ∈ Icc (0:ℝ) 1) ∧ z.2 ∈ P ∧
   (∀ j k, j ≠ k → z.1 j ∈ A j ∨ z.1 k ∈ A k) ∧ (z.2 = 0 ∨ ∀ j, z.1 j ∈ A j)}

lemma S_closed : IsClosed S := by
  have h1 : IsClosed {z : (ℕ → L) × ℝ | ∀ j, (z.1 j).2 ∈ Icc (0:ℝ) 1} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun j => isClosed_Icc.preimage (by fun_prop)
  have h2 : IsClosed {z : (ℕ → L) × ℝ | z.2 ∈ P} := P_compact.isClosed.preimage continuous_snd
  have hAj : ∀ j, IsClosed {z : (ℕ → L) × ℝ | z.1 j ∈ A j} := fun j =>
    (A_closed j).preimage (by fun_prop)
  have h3 : IsClosed {z : (ℕ → L) × ℝ | ∀ j k, j ≠ k → z.1 j ∈ A j ∨ z.1 k ∈ A k} := by
    simp only [ofPred_forall]
    refine isClosed_iInter fun j => isClosed_iInter fun k => ?_
    by_cases h : j = k
    · simp [h]
    · simp only [ne_eq, h, not_false_eq_true, ofPred_or]
      exact isClosed_iInter fun _ => (hAj j).union (hAj k)
  have h4 : IsClosed {z : (ℕ → L) × ℝ | z.2 = 0 ∨ ∀ j, z.1 j ∈ A j} := by
    rw [ofPred_or]
    refine (isClosed_eq continuous_snd continuous_const).union ?_
    simp only [ofPred_forall]
    exact isClosed_iInter hAj
  exact h1.inter (h2.inter (h3.inter h4))

lemma S_compact : IsCompact S := by
  have hK : IsCompact ((univ.pi fun _ : ℕ => (univ : Set C1) ×ˢ Icc (0:ℝ) 1) ×ˢ Icc (0:ℝ) 1) :=
    (isCompact_univ_pi fun _ => isCompact_univ.prod isCompact_Icc).prod isCompact_Icc
  refine hK.of_isClosed_subset S_closed ?_
  rintro z ⟨h1, h2, -, -⟩
  exact ⟨fun j _ => ⟨trivial, h1 j⟩, P_sub h2⟩

abbrev X := ↥S

instance : CompactSpace X := isCompact_iff_compactSpace.mp S_compact


def rotN (n : ℕ) (c : C1) (y : ℕ → L) : ℕ → L :=
  fun j => if j = n then ((y j).1 + c, (y j).2) else y j

lemma mem_A_shift {n : ℕ} (g : ZMod (2^n)) (q : L) :
    ((q.1 + ZMod.toAddCircle g, q.2) ∈ A n ↔ q ∈ A n) := by
  constructor
  · rintro ⟨g', hg'⟩
    simp only [Prod.mk.injEq] at hg'
    refine ⟨g' - g, ?_⟩
    obtain ⟨q1, q2⟩ := q
    simp only [map_sub, Prod.mk.injEq] at hg' ⊢
    exact ⟨by rw [hg'.1]; abel, hg'.2⟩
  · rintro ⟨g', rfl⟩
    exact ⟨g' + g, by simp⟩

lemma rotN_mem_A {n : ℕ} (g : ZMod (2^n)) (y : ℕ → L) (j : ℕ) :
    rotN n (ZMod.toAddCircle g) y j ∈ A j ↔ y j ∈ A j := by
  unfold rotN
  split_ifs with h
  · subst h; exact mem_A_shift g (y j)
  · exact Iff.rfl

lemma rotN_snd {n : ℕ} (c : C1) (y : ℕ → L) (j : ℕ) : (rotN n c y j).2 = (y j).2 := by
  unfold rotN; split_ifs <;> rfl

lemma rotN_mem_S {n : ℕ} (g : ZMod (2^n)) (z : (ℕ → L) × ℝ) (hz : z ∈ S) :
    (rotN n (ZMod.toAddCircle g) z.1, z.2) ∈ S := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  refine ⟨fun j => ?_, h2, fun j k hjk => ?_, ?_⟩
  · simp only [rotN_snd]; exact h1 j
  · simp only [rotN_mem_A]; exact h3 j k hjk
  · simp only [rotN_mem_A]; exact h4

lemma rotN_continuous (n : ℕ) (c : C1) : Continuous (rotN n c) := by
  refine continuous_pi fun j => ?_
  unfold rotN
  by_cases h : j = n
  · simp only [h, if_true]; fun_prop
  · simp only [h, if_false]; fun_prop

noncomputable def actN (n : ℕ) : AddAction (ZMod (2^n)) X where
  vadd g x := ⟨(rotN n (ZMod.toAddCircle g) x.1.1, x.1.2), rotN_mem_S g x.1 x.2⟩
  zero_vadd x := by
    apply Subtype.ext
    refine Prod.ext (funext fun j => ?_) rfl
    show rotN n _ _ j = _
    unfold rotN; split_ifs <;> simp
  add_vadd g h x := by
    apply Subtype.ext
    refine Prod.ext (funext fun j => ?_) rfl
    show rotN n _ _ j = rotN n _ (rotN n _ _) j
    unfold rotN; split_ifs <;> simp only [map_add] <;> first | rfl | (congr 1; abel)

lemma actN_free (n : ℕ) : OMA.S_mo_187968.IsFreeAction (ZMod (2^n)) X (actN n) := by
  let _ := actN n
  refine ⟨fun g => ?_, fun g hg x hx => ?_⟩
  · show Continuous fun x : X => (⟨(rotN n (ZMod.toAddCircle g) x.1.1, x.1.2), _⟩ : X)
    exact Continuous.subtype_mk (((rotN_continuous n _).comp
      (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)) _
  · have h1 := congrArg (fun x : X => (x.1.1 n).1) hx
    change ((rotN n (ZMod.toAddCircle g) x.1.1) n).1 = (x.1.1 n).1 at h1
    simp only [rotN, if_true, add_eq_left] at h1
    exact hg ((ZMod.toAddCircle_eq_zero).mp h1)

def marked (x : X) : Prop := ∀ j, x.1.1 j ∈ A j

def isV (x : X) : Prop := x.1.2 = 0 ∧ marked x

def D : Set X := {x | ∀ C : Set X, IsPreconnected C → x ∈ C → C.Subsingleton}

lemma half_ne_zero : (((1:ℝ) / 2 : ℝ) : C1) ≠ 0 := by
  intro h
  have := AddCircle.addOrderOf_period_div (p := (1:ℝ)) (n := 2) (by norm_num)
  rw [show ((1:ℝ) / ((2:ℕ):ℝ)) = 1/2 by norm_num, h, addOrderOf_zero] at this
  norm_num at this

lemma subsingleton_of_finite {α : Type*} [TopologicalSpace α] [T1Space α] {s t : Set α}
    (hs : IsPreconnected s) (hst : s ⊆ t) (ht : t.Finite) : s.Subsingleton :=
  hs.isDiscrete_iff_subsingleton.mp (ht.subset hst).isDiscrete

lemma subsingleton_of_countable {s t : Set ℝ}
    (hs : IsPreconnected s) (hst : s ⊆ t) (ht : t.Countable) : s.Subsingleton := by
  intro a ha b hb
  by_contra hab
  rcases lt_or_gt_of_ne hab with h | h
  · have := (ht.mono ((hs.Icc_subset ha hb).trans hst))
    rw [Cardinal.Real.Icc_countable_iff] at this; linarith
  · have := (ht.mono ((hs.Icc_subset hb ha).trans hst))
    rw [Cardinal.Real.Icc_countable_iff] at this; linarith

noncomputable def clamp (t : ℝ) : ℝ := max 0 (min t 1)

lemma clamp_mem (t : ℝ) : clamp t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma clamp_of_mem {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) : clamp t = t := by
  unfold clamp; rw [min_eq_left h.2, max_eq_right h.1]

lemma clamp_continuous : Continuous clamp := by unfold clamp; fun_prop

lemma zero_mem_P : (0:ℝ) ∈ P := Set.mem_insert _ _

lemma line_mem (x : X) (j : ℕ) (hx : ∀ k, k ≠ j → x.1.1 k ∈ A k) (q : L) :
    (Function.update x.1.1 j (q.1, clamp q.2), (0:ℝ)) ∈ S := by
  refine ⟨fun k => ?_, zero_mem_P, fun k l hkl => ?_, Or.inl rfl⟩
  · by_cases hk : k = j
    · subst hk; simp only [Function.update_self]; exact clamp_mem _
    · simp only [Function.update_of_ne hk]; exact x.2.1 k
  · by_cases hk : k = j
    · subst hk
      right; show Function.update x.1.1 k (q.1, clamp q.2) l ∈ A l; rw [Function.update_of_ne (Ne.symm hkl)]; exact hx l (Ne.symm hkl)
    · left; show Function.update x.1.1 j (q.1, clamp q.2) k ∈ A k; rw [Function.update_of_ne hk]; exact hx k hk

noncomputable def line (x : X) (j : ℕ) (hx : ∀ k, k ≠ j → x.1.1 k ∈ A k) (q : L) : X :=
  ⟨_, line_mem x j hx q⟩

lemma line_continuous (x : X) (j : ℕ) (hx : ∀ k, k ≠ j → x.1.1 k ∈ A k) :
    Continuous (line x j hx) := by
  unfold line
  refine Continuous.subtype_mk (Continuous.prodMk ?_ continuous_const) _
  exact continuous_const.update j (continuous_fst.prodMk (clamp_continuous.comp continuous_snd))

lemma line_coord_self (x : X) (j : ℕ) (hx : ∀ k, k ≠ j → x.1.1 k ∈ A k) (q : L) :
    (line x j hx q).1.1 j = (q.1, clamp q.2) := by
  simp [line]

lemma line_coord_ne (x : X) (j : ℕ) (hx : ∀ k, k ≠ j → x.1.1 k ∈ A k) (q : L) {k : ℕ}
    (hk : k ≠ j) : (line x j hx q).1.1 k = x.1.1 k := by
  simp [line, Function.update_of_ne hk]

lemma line_snd (x : X) (j : ℕ) (hx : ∀ k, k ≠ j → x.1.1 k ∈ A k) (q : L) :
    (line x j hx q).1.2 = 0 := rfl

lemma X_ext {x y : X} (h1 : ∀ k, x.1.1 k = y.1.1 k) (h2 : x.1.2 = y.1.2) : x = y :=
  Subtype.ext (Prod.ext (funext h1) h2)

lemma line_eq (x : X) (j : ℕ) (hx : ∀ k, k ≠ j → x.1.1 k ∈ A k) (y : X)
    (hy1 : ∀ k, k ≠ j → y.1.1 k = x.1.1 k) (hy2 : y.1.2 = 0) :
    line x j hx (y.1.1 j) = y := by
  refine X_ext (fun k => ?_) (by rw [line_snd, hy2])
  by_cases hk : k = j
  · subst hk; rw [line_coord_self, clamp_of_mem (y.2.1 k)]
  · rw [line_coord_ne _ _ _ _ hk, hy1 k hk]

lemma exists_dir (x : X) : ∃ j, ∀ k, k ≠ j → x.1.1 k ∈ A k := by
  by_cases h : ∃ j, x.1.1 j ∉ A j
  · obtain ⟨j, hj⟩ := h
    refine ⟨j, fun k hk => ?_⟩
    rcases x.2.2.2.1 j k (Ne.symm hk) with h' | h'
    · exact absurd h' hj
    · exact h'
  · push Not at h
    exact ⟨0, fun k _ => h k⟩

lemma mem_D_iff (x : X) : x ∈ D ↔ x.1.2 ≠ 0 := by
  constructor
  · intro hx h0
    obtain ⟨j, hj⟩ := exists_dir x
    let φ : ℝ → X := fun t => line x j hj ((x.1.1 j).1 + (t : C1), (x.1.1 j).2)
    have hφ : Continuous φ := (line_continuous x j hj).comp (by fun_prop)
    have hpc := isPreconnected_range hφ
    have h0' : φ 0 = x := by
      have := line_eq x j hj x (fun _ _ => rfl) h0
      simp only [φ, AddCircle.coe_zero, add_zero]
      exact this
    have hs := hx _ hpc ⟨0, h0'⟩ ⟨0, rfl⟩ ⟨1/2, rfl⟩
    have := congrArg (fun y : X => (y.1.1 j).1) hs
    simp only [φ, line_coord_self, AddCircle.coe_zero, add_zero, left_eq_add] at this
    exact half_ne_zero this
  · intro hp C hC hxC
    have hsnd : ∀ y ∈ C, y.1.2 = x.1.2 := by
      have hs := subsingleton_of_countable (hC.image _ (continuous_snd.comp
        continuous_subtype_val).continuousOn) (t := P) (by
          rintro _ ⟨y, -, rfl⟩; exact y.2.2.1) P_countable
      intro y hy
      exact hs ⟨y, hy, rfl⟩ ⟨x, hxC, rfl⟩
    have hmk : ∀ y ∈ C, marked y := by
      intro y hy
      rcases y.2.2.2.2 with h | h
      · exact absurd ((hsnd y hy).symm.trans h) hp
      · exact h
    intro y hy z hz
    refine X_ext (fun k => ?_) ((hsnd y hy).trans (hsnd z hz).symm)
    have hs := subsingleton_of_finite (hC.image (fun y : X => y.1.1 k)
      ((continuous_apply k).comp (continuous_fst.comp continuous_subtype_val)).continuousOn)
      (t := A k) (by rintro _ ⟨w, hw, rfl⟩; exact hmk w hw k) (A_finite k)
    exact hs ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩

lemma marked_closed : IsClosed {x : X | marked x} := by
  simp only [marked, ofPred_forall]
  exact isClosed_iInter fun j => (A_closed j).preimage
    ((continuous_apply j).comp (continuous_fst.comp continuous_subtype_val))

lemma closure_D_sub {x : X} (hx : x ∈ closure D) : marked x := by
  refine closure_minimal (fun y hy => ?_) marked_closed hx
  rcases y.2.2.2.2 with h | h
  · exact absurd h ((mem_D_iff y).mp hy)
  · exact h

lemma vmem_S (x : X) (hx : marked x) (k : ℕ) :
    (x.1.1, 1 / ((k:ℝ) + 1)) ∈ S :=
  ⟨x.2.1, Set.mem_insert_of_mem _ ⟨k, rfl⟩, x.2.2.2.1, Or.inr hx⟩

lemma marked_mem_closure {x : X} (hx : marked x) : x ∈ closure D := by
  by_cases hp : x.1.2 = 0
  · let s : ℕ → X := fun k => ⟨_, vmem_S x hx k⟩
    have hs : Tendsto s atTop (𝓝 x) := by
      refine tendsto_subtype_rng.2 ?_
      have : x.1 = (x.1.1, 0) := Prod.ext rfl hp
      rw [this]
      exact tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat
    refine mem_closure_of_tendsto hs (Eventually.of_forall fun k => ?_)
    rw [mem_D_iff]
    show 1 / ((k:ℝ) + 1) ≠ 0
    positivity
  · exact subset_closure ((mem_D_iff x).mpr hp)

lemma mem_closure_D_iff (x : X) : x ∈ closure D ↔ marked x :=
  ⟨closure_D_sub, marked_mem_closure⟩

lemma isV_iff (x : X) : isV x ↔ x ∈ closure D \ D := by
  rw [Set.mem_sdiff, mem_closure_D_iff, mem_D_iff]
  unfold isV; tauto

lemma D_map (f : X ≃ₜ X) {x : X} (hx : x ∈ D) : f x ∈ D := by
  intro C hC hxC
  have h1 := hx (f.symm '' C) (hC.image _ f.symm.continuous.continuousOn) ⟨f x, hxC, by simp⟩
  have h2 := h1.image f
  rwa [← Set.image_comp, show (f ∘ f.symm) = id from funext fun y => by simp,
    Set.image_id] at h2

lemma D_map_iff (f : X ≃ₜ X) (x : X) : f x ∈ D ↔ x ∈ D :=
  ⟨fun h => by simpa using D_map f.symm h, D_map f⟩

lemma image_D (f : X ≃ₜ X) : f '' D = D := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact D_map f hx
  · intro hy; exact ⟨f.symm y, (D_map_iff f _).mp (by simpa using hy), by simp⟩

lemma clD_map_iff (f : X ≃ₜ X) (x : X) : f x ∈ closure D ↔ x ∈ closure D := by
  calc f x ∈ closure D ↔ f x ∈ f '' closure D := by rw [f.image_closure, image_D]
    _ ↔ x ∈ closure D := f.injective.mem_set_image

lemma isV_map_iff (f : X ≃ₜ X) (x : X) : isV (f x) ↔ isV x := by
  rw [isV_iff, isV_iff, Set.mem_sdiff, Set.mem_sdiff, clD_map_iff, D_map_iff]

lemma marked_iff_isV_of_not_D {x : X} : ¬ marked x → x.1.2 = 0 := by
  intro h
  rcases x.2.2.2.2 with h' | h'
  · exact h'
  · exact absurd h' h

def Q (i : ℕ) (v w : X) : Prop := ∃ C : Set X, IsPreconnected C ∧ C ⊆ (closure D)ᶜ ∧
  v ∈ closure C ∧ w ∈ closure C ∧ (2:ℕ∞)^i ≤ (closure C ∩ {x | isV x}).encard

lemma Q_map (f : X ≃ₜ X) {i : ℕ} {v w : X} (h : Q i v w) : Q i (f v) (f w) := by
  obtain ⟨C, hC, hCD, hv, hw, hcard⟩ := h
  refine ⟨f '' C, hC.image _ f.continuous.continuousOn, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ hfx; exact hCD hx ((clD_map_iff f x).mp hfx)
  · rw [← f.image_closure]; exact mem_image_of_mem f hv
  · rw [← f.image_closure]; exact mem_image_of_mem f hw
  · have hV : f '' {x | isV x} = {x | isV x} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩; exact (isV_map_iff f x).mpr hx
      · intro hy
        refine ⟨f.symm y, ?_, by simp⟩
        show isV (f.symm y)
        rw [← isV_map_iff f]; simpa using hy
    have : closure (f '' C) ∩ {x | isV x} = f '' (closure C ∩ {x | isV x}) := by
      rw [← f.image_closure, Set.image_inter f.injective, hV]
    rw [this, f.injective.encard_image]; exact hcard

lemma hcoord (k : ℕ) : Continuous (fun y : X => y.1.1 k) :=
  (continuous_apply k).comp (continuous_fst.comp continuous_subtype_val)

lemma Q_agree {i : ℕ} {v w : X} (h : Q i v w) : ∀ k < i, v.1.1 k = w.1.1 k := by
  obtain ⟨C, hC, hCD, hv, hw, hcard⟩ := h
  obtain ⟨c, hc⟩ : C.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, closure_empty] at hv; exact hv
  have hcm : ¬ marked c := fun hm => hCD hc (marked_mem_closure hm)
  obtain ⟨j, hj⟩ : ∃ j, c.1.1 j ∉ A j := by
    unfold marked at hcm; push Not at hcm; exact hcm
  let U : Set X := {y | y.1.1 j ∉ A j}
  let W : Set X := ⋃ k ∈ {k | k ≠ j}, {y | y.1.1 k ∉ A k}
  have hU : IsOpen U := ((A_closed j).preimage (hcoord j)).isOpen_compl
  have hW : IsOpen W := isOpen_biUnion fun k _ => ((A_closed k).preimage (hcoord k)).isOpen_compl
  have hUW : Disjoint U W := by
    rw [Set.disjoint_left]
    intro y hyU hyW
    simp only [W, mem_iUnion, mem_ofPred_eq] at hyW
    obtain ⟨k, hk, hyk⟩ := hyW
    rcases y.2.2.2.1 j k (Ne.symm hk) with h | h
    · exact hyU h
    · exact hyk h
  have hCUW : C ⊆ U ∪ W := by
    intro y hy
    have : ¬ marked y := fun hm => hCD hy (marked_mem_closure hm)
    unfold marked at this; push Not at this
    obtain ⟨k, hk⟩ := this
    by_cases hkj : k = j
    · subst hkj; left; exact hk
    · right; simp only [W, mem_iUnion]; exact ⟨k, hkj, hk⟩
  have hCU : C ⊆ U := hC.subset_left_of_subset_union hU hW hUW hCUW ⟨c, hc, hj⟩
  have hconst : ∀ y ∈ C, ∀ k, k ≠ j → y.1.1 k = c.1.1 k := by
    intro y hy k hk
    have hs := subsingleton_of_finite (hC.image _ (hcoord k).continuousOn) (t := A k) (by
      rintro _ ⟨z, hz, rfl⟩
      rcases z.2.2.2.1 j k (Ne.symm hk) with h | h
      · exact absurd h (hCU hz)
      · exact h) (A_finite k)
    exact hs ⟨y, hy, rfl⟩ ⟨c, hc, rfl⟩
  let T : Set X := {y | ∀ k, k ≠ j → y.1.1 k = c.1.1 k}
  have hT : IsClosed T := by
    simp only [T, ofPred_forall]
    refine isClosed_iInter fun k => ?_
    by_cases hk : k = j
    · simp [hk]
    · simp only [ne_eq, hk, not_false_eq_true]
      exact isClosed_iInter fun _ => isClosed_eq (hcoord k) continuous_const
  have hclT : closure C ⊆ T := closure_minimal hconst hT
  have hle : (closure C ∩ {x | isV x}).encard ≤ (A j).encard := by
    refine Set.encard_le_encard_of_injOn (f := fun y : X => y.1.1 j) ?_ ?_
    · rintro y ⟨-, hy⟩; exact hy.2 j
    · rintro y ⟨hyC, hy⟩ z ⟨hzC, hz⟩ hyz
      refine X_ext (fun k => ?_) (hy.1.trans hz.1.symm)
      by_cases hk : k = j
      · subst hk; exact hyz
      · rw [hclT hyC k hk, hclT hzC k hk]
  rw [A_encard] at hle
  have hij : i ≤ j := by
    have h1 := hcard.trans hle
    have h2 : ((2^i : ℕ) : ℕ∞) ≤ ((2^j : ℕ) : ℕ∞) := by push_cast; exact h1
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp (Nat.cast_le.mp h2)
  intro k hk
  have hkj : k ≠ j := by omega
  rw [hclT hv k hkj, hclT hw k hkj]

lemma Q_of_step (i : ℕ) (v w : X) (hv : isV v) (hw : isV w)
    (h : ∀ k, k ≠ i → v.1.1 k = w.1.1 k) : Q i v w := by
  have hvi : ∀ k, k ≠ i → v.1.1 k ∈ A k := fun k _ => hv.2 k
  have hφ := line_continuous v i hvi
  let s : Set L := univ ×ˢ Ioc 0 1
  have hsub : ∀ a ∈ A i, line v i hvi a ∈ closure (line v i hvi '' s) := by
    intro a ha
    apply image_closure_subset_closure_image hφ
    refine ⟨a, ?_, rfl⟩
    rw [closure_prod_eq, closure_univ, closure_Ioc zero_ne_one]
    exact ⟨trivial, by rw [A_snd ha]; exact ⟨le_refl _, zero_le_one⟩⟩
  have hφv : line v i hvi (v.1.1 i) = v := line_eq v i hvi v (fun _ _ => rfl) hv.1
  have hφw : line v i hvi (w.1.1 i) = w := line_eq v i hvi w (fun k hk => (h k hk).symm) hw.1
  refine ⟨line v i hvi '' s, (isPreconnected_univ.prod isPreconnected_Ioc).image _
    hφ.continuousOn, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩ hcl
    have hm := closure_D_sub hcl i
    rw [line_coord_self] at hm
    have := A_snd hm
    simp only at this
    rw [clamp_of_mem ⟨hq.2.1.le, hq.2.2⟩] at this
    exact hq.2.1.ne' this
  · have := hsub _ (hv.2 i); rwa [hφv] at this
  · have := hsub _ (hw.2 i); rwa [hφw] at this
  · rw [← A_encard i]
    have hinj : InjOn (line v i hvi) (A i) := by
      intro a ha b hb hab
      have := congrArg (fun y : X => y.1.1 i) hab
      simp only [line_coord_self, Prod.mk.injEq] at this
      exact Prod.ext this.1 ((A_snd ha).trans (A_snd hb).symm)
    rw [← hinj.encard_image]
    refine Set.encard_le_encard ?_
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨hsub a ha, line_snd _ _ _ _, fun k => ?_⟩
    by_cases hk : k = i
    · subst hk
      rw [line_coord_self, A_snd ha, show clamp 0 = 0 by simp [clamp]]
      have : a = (a.1, 0) := Prod.ext rfl (A_snd ha)
      rw [← this]; exact ha
    · rw [line_coord_ne _ _ _ _ hk]; exact hv.2 k

lemma vert_mem (y : ℕ → L) (hy : ∀ k, y k ∈ A k) : (y, (0:ℝ)) ∈ S :=
  ⟨fun k => by rw [A_snd (hy k)]; exact ⟨le_refl _, zero_le_one⟩, zero_mem_P,
    fun j _ _ => Or.inl (hy j), Or.inl rfl⟩

lemma pref (f : X ≃ₜ X) (v w : X) (hv : isV v) (hw : isV w) (j : ℕ)
    (hvw : ∀ k < j, v.1.1 k = w.1.1 k) : ∀ k < j, (f v).1.1 k = (f w).1.1 k := by
  have hmem : ∀ N : ℕ, ∀ k, (if k < N then w.1.1 k else v.1.1 k) ∈ A k := by
    intro N k; split_ifs
    · exact hw.2 k
    · exact hv.2 k
  let wN : ℕ → X := fun N => ⟨_, vert_mem _ (hmem N)⟩
  have hwNV : ∀ N, isV (wN N) := fun N => ⟨rfl, hmem N⟩
  have hwN_v : ∀ N, N ≤ j → wN N = v := by
    intro N hN
    refine X_ext (fun k => ?_) hv.1.symm
    show (if k < N then w.1.1 k else v.1.1 k) = v.1.1 k
    split_ifs with hk
    · exact (hvw k (by omega)).symm
    · rfl
  have claim : ∀ N, ∀ k < j, (f (wN N)).1.1 k = (f v).1.1 k := by
    intro N
    induction N with
    | zero => intro k _; rw [hwN_v 0 (Nat.zero_le _)]
    | succ N ih =>
      intro k hk
      by_cases hN : N < j
      · rw [hwN_v (N+1) hN]
      · have hQ : Q N (wN N) (wN (N+1)) := by
          refine Q_of_step N _ _ (hwNV N) (hwNV (N+1)) (fun l hl => ?_)
          show (if l < N then w.1.1 l else v.1.1 l) = (if l < N + 1 then w.1.1 l else v.1.1 l)
          have : l < N ↔ l < N + 1 := by omega
          simp only [this]
        rw [← ih k hk]
        exact (Q_agree (Q_map f hQ) k (by omega)).symm
  have hT : Tendsto wN atTop (𝓝 w) := by
    refine tendsto_subtype_rng.2 ?_
    have : w.1 = (w.1.1, 0) := Prod.ext rfl hw.1
    rw [this]
    refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun k => ?_) tendsto_const_nhds
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop k).mono fun N hN => ?_)
    show w.1.1 k = (if k < N then w.1.1 k else v.1.1 k)
    rw [if_pos hN]
  intro k hk
  have h1 : Tendsto (fun N => (f (wN N)).1.1 k) atTop (𝓝 ((f w).1.1 k)) :=
    ((hcoord k).tendsto _).comp ((f.continuous.tendsto w).comp hT)
  have h2 : Tendsto (fun N => (f (wN N)).1.1 k) atTop (𝓝 ((f v).1.1 k)) := by
    simp only [claim _ k hk]; exact tendsto_const_nhds
  exact tendsto_nhds_unique h2 h1

noncomputable def e (m : ℕ) : OMA.S_mo_187968.Prufer2 :=
  ⟨((1 / 2^(m+1) : ℝ) : AddCircle (1:ℝ)), by
    rw [AddCommGroup.mem_primaryComponent]
    refine ⟨m+1, ?_⟩
    rw [← AddCircle.coe_nsmul (p := (1:ℝ)), nsmul_eq_mul]
    push_cast
    rw [mul_one_div_cancel (by positivity)]
    exact AddCircle.coe_period (p := (1:ℝ))⟩

lemma e_smul (m : ℕ) : (2^m : ℕ) • e m = e 0 := by
  apply Subtype.ext
  show ((2^m : ℕ) • ((1 / 2^(m+1) : ℝ) : AddCircle (1:ℝ))) = ((1 / 2^(0+1) : ℝ) : AddCircle (1:ℝ))
  rw [← AddCircle.coe_nsmul (p := (1:ℝ)), nsmul_eq_mul]
  congr 1
  push_cast
  field_simp
  ring

lemma e_order (m : ℕ) : (2^(m+1) : ℕ) • e m = 0 := by
  apply Subtype.ext
  show ((2^(m+1) : ℕ) • ((1 / 2^(m+1) : ℝ) : AddCircle (1:ℝ))) = 0
  rw [← AddCircle.coe_nsmul (p := (1:ℝ)), nsmul_eq_mul]
  push_cast
  rw [mul_one_div_cancel (by positivity)]
  exact AddCircle.coe_period (p := (1:ℝ))

lemma e_zero_ne : e 0 ≠ 0 := by
  intro h
  have h' : ((1 / 2^(0+1) : ℝ) : AddCircle (1:ℝ)) = 0 := congrArg Subtype.val h
  rw [show (1:ℝ) / 2^(0+1) = 1/2 by norm_num] at h'
  exact half_ne_zero h'

def Sset (j : ℕ) : Set (Fin j → L) := {p | ∃ v : X, isV v ∧ (fun k : Fin j => v.1.1 k) = p}

lemma Sset_finite (j : ℕ) : (Sset j).Finite := by
  refine (Set.Finite.pi (t := fun k : Fin j => A k) fun k => A_finite k).subset ?_
  rintro _ ⟨v, hv, rfl⟩ k -
  exact hv.2 k

theorem key (a : AddAction OMA.S_mo_187968.Prufer2 X)
    (ha : OMA.S_mo_187968.IsFreeAction OMA.S_mo_187968.Prufer2 X a) : False := by
  let _ := a
  obtain ⟨hcont, hfree⟩ := ha
  let F : OMA.S_mo_187968.Prufer2 → X ≃ₜ X := fun g =>
    { toFun := fun x => g +ᵥ x
      invFun := fun x => (-g) +ᵥ x
      left_inv := fun x => neg_vadd_vadd g x
      right_inv := fun x => vadd_neg_vadd g x
      continuous_toFun := hcont g
      continuous_invFun := hcont (-g) }
  have hF : ∀ g x, F g x = g +ᵥ x := fun _ _ => rfl
  have hfix : ∀ j : ℕ, ∀ v : X, isV v → ∀ k : Fin j, (F (e 0) v).1.1 k = v.1.1 k := by
    intro j
    have : Finite (Sset j) := (Sset_finite j).to_subtype
    let pre : X → (Fin j → L) := fun v k => v.1.1 k
    let τ : OMA.S_mo_187968.Prufer2 → Sset j → Sset j := fun g p =>
      ⟨pre (F g (Classical.choose p.2)),
        ⟨F g (Classical.choose p.2), (isV_map_iff _ _).mpr (Classical.choose_spec p.2).1, rfl⟩⟩
    have τ_spec : ∀ g (v : X), isV v → ∀ p : Sset j, pre v = p.1 → (τ g p).1 = pre (F g v) := by
      intro g v hv p hp
      have hc := Classical.choose_spec p.2
      funext k
      refine pref (F g) _ _ hc.1 hv j (fun l hl => ?_) k k.2
      have h1 := congrFun hc.2 ⟨l, hl⟩
      have h2 := congrFun hp ⟨l, hl⟩
      exact h1.trans h2.symm
    have τ_add : ∀ g g' p, τ (g + g') p = τ g (τ g' p) := by
      intro g g' p
      have hc := Classical.choose_spec p.2
      apply Subtype.ext
      rw [τ_spec (g + g') _ hc.1 p hc.2,
        τ_spec g (F g' (Classical.choose p.2)) ((isV_map_iff _ _).mpr hc.1) _
          (τ_spec g' _ hc.1 p hc.2).symm]
      simp only [hF, add_vadd]
    have τ_zero : ∀ p, τ 0 p = p := by
      intro p
      have hc := Classical.choose_spec p.2
      apply Subtype.ext
      rw [τ_spec 0 _ hc.1 p hc.2, hF, zero_vadd]
      exact hc.2
    have τ_nsmul : ∀ g (n : ℕ) p, τ (n • g) p = (τ g)^[n] p := by
      intro g n
      induction n with
      | zero => intro p; rw [zero_smul]; exact τ_zero p
      | succ n ih =>
        intro p
        rw [succ_nsmul, τ_add, ih, Function.iterate_succ_apply]
    let c := Nat.card (Equiv.Perm (Sset j))
    let h := e c
    let σ : Equiv.Perm (Sset j) :=
      { toFun := τ h
        invFun := τ (-h)
        left_inv := fun p => by rw [← τ_add, neg_add_cancel, τ_zero]
        right_inv := fun p => by rw [← τ_add, add_neg_cancel, τ_zero] }
    have hσpow : ∀ n : ℕ, ∀ p, (σ ^ n) p = τ (n • h) p := by
      intro n p
      rw [← Equiv.Perm.iterate_eq_pow, τ_nsmul]
      rfl
    have h1 : σ ^ (2^(c+1)) = 1 := by
      refine Equiv.ext fun p => ?_
      rw [hσpow, e_order, τ_zero]; rfl
    obtain ⟨b, hb, hbo⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h1)
    have h2 : 2^b ≤ c := hbo ▸ orderOf_le_card
    have h3 : 2^b ∣ 2^c := pow_dvd_pow 2 ((Nat.lt_two_pow_self).trans_le h2).le
    have h4 : σ ^ (2^c) = 1 := orderOf_dvd_iff_pow_eq_one.mp (hbo ▸ h3)
    intro v hv k
    let p : Sset j := ⟨pre v, v, hv, rfl⟩
    have h5 : τ (e 0) p = p := by
      rw [← e_smul c, ← hσpow, h4]; rfl
    have h6 := τ_spec (e 0) v hv p rfl
    rw [h5] at h6
    exact (congrFun h6 k).symm
  let v0 : X := ⟨_, vert_mem (fun _ => ((0:C1), (0:ℝ))) fun k => ⟨0, by simp⟩⟩
  have hv0 : isV v0 := ⟨rfl, fun k => ⟨0, by
    show ((ZMod.toAddCircle (0 : ZMod (2^k)) : C1), (0:ℝ)) = ((0:C1), (0:ℝ)); simp⟩⟩
  refine hfree (e 0) e_zero_ne v0 ?_
  rw [← hF]
  refine X_ext (fun k => hfix (k+1) v0 hv0 ⟨k, Nat.lt_succ_self k⟩) ?_
  rw [((isV_map_iff _ _).mpr hv0).1, hv0.1]

end OMA.MO187968

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187968.main) := by
  intro hmain
  obtain ⟨a, ha⟩ := hmain OMA.MO187968.X fun n => ⟨OMA.MO187968.actN n, OMA.MO187968.actN_free n⟩
  exact OMA.MO187968.key a ha
