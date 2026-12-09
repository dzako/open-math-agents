import OMAStatements.S_mo_207694
import Mathlib

namespace OMA.H207694
open OMA.S_mo_207694 Finset

lemma diag_snoc {A B : Type} [LinearOrder A] [LinearOrder B] {n : ℕ} {a : Fin n → A}
    {b : Fin n → B} {x : A} {y : B} (hab : Diagram a b) (h1 : ∀ i, a i < x ↔ b i < y)
    (h2 : ∀ i, x < a i ↔ y < b i) : Diagram (Fin.snoc a x) (Fin.snoc b y) := by
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Fin.snoc_last, Fin.snoc_castSucc, hab _ _, h1, h2]

lemma diag_symm {A B : Type} [LT A] [LT B] {n : ℕ} {a : Fin n → A} {b : Fin n → B}
    (h : Diagram a b) : Diagram b a := fun i j ↦ (h i j).symm

lemma exists_between_fin {B : Type} [LinearOrder B] [DenselyOrdered B] [NoMinOrder B]
    [NoMaxOrder B] [Nonempty B] (S T : Finset B) (h : ∀ s ∈ S, ∀ t ∈ T, s < t) :
    ∃ y, (∀ s ∈ S, s < y) ∧ ∀ t ∈ T, y < t := by
  rcases S.eq_empty_or_nonempty with hS | hS <;> rcases T.eq_empty_or_nonempty with hT | hT
  · obtain ⟨y⟩ := ‹Nonempty B›
    exact ⟨y, by simp [hS], by simp [hT]⟩
  · obtain ⟨y, hy⟩ := exists_lt (T.min' hT)
    exact ⟨y, by simp [hS], fun t ht ↦ hy.trans_le (T.min'_le t ht)⟩
  · obtain ⟨y, hy⟩ := exists_gt (S.max' hS)
    exact ⟨y, fun s hs ↦ (S.le_max' s hs).trans_lt hy, by simp [hT]⟩
  · obtain ⟨y, h1, h2⟩ := exists_between (h _ (S.max'_mem hS) _ (T.min'_mem hT))
    exact ⟨y, fun s hs ↦ (S.le_max' s hs).trans_lt h1, fun t ht ↦ h2.trans_le (T.min'_le t ht)⟩

lemma ext1 {A B : Type} [LinearOrder A] [LinearOrder B] [DenselyOrdered B] [NoMinOrder B]
    [NoMaxOrder B] [Nonempty B] {n : ℕ} (a : Fin n → A) (b : Fin n → B) (hab : Diagram a b)
    (x : A) : ∃ y, Diagram (Fin.snoc a x) (Fin.snoc b y) := by
  classical
  by_cases hx : ∃ k, a k = x
  · obtain ⟨k, rfl⟩ := hx
    exact ⟨b k, diag_snoc hab (fun i ↦ hab i k) (fun i ↦ hab k i)⟩
  · push_neg at hx
    obtain ⟨y, hy1, hy2⟩ := exists_between_fin ((univ.filter fun i ↦ a i < x).image b)
      ((univ.filter fun i ↦ x < a i).image b) (by
        simp only [mem_image, mem_filter, mem_univ, true_and]
        rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
        exact (hab i j).1 (hi.trans hj))
    have hL : ∀ i, a i < x → b i < y := fun i hi ↦
      hy1 _ (mem_image_of_mem _ (by simp [hi]))
    have hR : ∀ i, x < a i → y < b i := fun i hi ↦
      hy2 _ (mem_image_of_mem _ (by simp [hi]))
    refine ⟨y, diag_snoc hab (fun i ↦ ⟨hL i, fun h ↦ ?_⟩) (fun i ↦ ⟨hR i, fun h ↦ ?_⟩)⟩
    · by_contra h'
      have : x < a i := lt_of_le_of_ne (not_lt.1 h') (hx i).symm
      exact lt_asymm h (hR i this)
    · by_contra h'
      have : a i < x := lt_of_le_of_ne (not_lt.1 h') (hx i)
      exact lt_asymm h (hL i this)

lemma holds_iff {A B : Type} [LinearOrder A] [LinearOrder B] [DenselyOrdered A]
    [DenselyOrdered B] [NoMinOrder A] [NoMaxOrder A] [NoMinOrder B] [NoMaxOrder B] [Nonempty A]
    [Nonempty B] {n : ℕ} (f : Form n) :
    ∀ (a : Fin n → A) (b : Fin n → B), Diagram a b → (Holds f a ↔ Holds f b) := by
  induction f with
  | lt i j => intro a b h; simp only [Holds]; exact h i j
  | neg f ih => intro a b h; simp only [Holds]; rw [ih a b h]
  | allOf f ih => intro a b h; simp only [Holds]; exact forall_congr' fun k ↦ ih k a b h
  | ex f ih =>
    intro a b h
    simp only [Holds]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := ext1 a b h x
      exact ⟨y, (ih _ _ hy).1 hx⟩
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx⟩ := ext1 b a (diag_symm h) y
      exact ⟨x, (ih _ _ (diag_symm hx)).2 hy⟩

lemma exists_lo {A : Type} [LinearOrder A] {n : ℕ} (a : Fin n → A) (x : A) :
    ∃ l : Option (Fin n), (∀ v ∈ l.map a, v < x) ∧ ∀ i, a i < x → ∃ v ∈ l.map a, a i ≤ v := by
  classical
  rcases (univ.filter fun i ↦ a i < x).eq_empty_or_nonempty with h | h
  · refine ⟨none, by simp, fun i hi ↦ ?_⟩
    have : i ∈ univ.filter fun i ↦ a i < x := by simp [hi]
    rw [h] at this; simp at this
  · obtain ⟨m, hm, hmax⟩ := (univ.filter fun i ↦ a i < x).exists_max_image a h
    refine ⟨some m, ?_, fun i hi ↦ ⟨a m, by simp, hmax i (by simp [hi])⟩⟩
    simp only [Option.map_some, Option.mem_def, Option.some.injEq, forall_eq']
    simpa using hm

lemma exists_hi {A : Type} [LinearOrder A] {n : ℕ} (a : Fin n → A) (x : A) :
    ∃ r : Option (Fin n), (∀ w ∈ r.map a, x < w) ∧ ∀ i, x < a i → ∃ w ∈ r.map a, w ≤ a i := by
  classical
  rcases (univ.filter fun i ↦ x < a i).eq_empty_or_nonempty with h | h
  · refine ⟨none, by simp, fun i hi ↦ ?_⟩
    have : i ∈ univ.filter fun i ↦ x < a i := by simp [hi]
    rw [h] at this; simp at this
  · obtain ⟨m, hm, hmin⟩ := (univ.filter fun i ↦ x < a i).exists_min_image a h
    refine ⟨some m, ?_, fun i hi ↦ ⟨a m, by simp, hmin i (by simp [hi])⟩⟩
    simp only [Option.map_some, Option.mem_def, Option.some.injEq, forall_eq']
    simpa using hm

end OMA.H207694

open OMA.S_mo_207694 OMA.H207694 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_207694.main := by
  refine ⟨fun a b hab x ↦ ext1 a b hab x, fun f a b h ↦ holds_iff f a b h, ?_⟩
  intro A _ _ _ _ _ n f a
  classical
  set D := {x | Holds f (Fin.snoc a x)} with hD
  let I : Option A → Option A → Set A := fun l r ↦ {x | (∀ v ∈ l, v < x) ∧ (∀ w ∈ r, x < w)}
  let pts : Finset (Set A) := univ.image fun i : Fin n ↦ ({a i} : Set A)
  let ivs : Finset (Set A) :=
    univ.image fun lr : Option (Fin n) × Option (Fin n) ↦ I (lr.1.map a) (lr.2.map a)
  refine ⟨(pts ∪ ivs).filter (· ⊆ D), ?_, ?_⟩
  · intro s hs
    simp only [mem_filter, mem_union, pts, ivs, mem_image, mem_univ, true_and] at hs
    rcases hs.1 with ⟨i, rfl⟩ | ⟨lr, rfl⟩
    · exact Or.inl ⟨a i, rfl⟩
    · exact Or.inr ⟨lr.1.map a, lr.2.map a, rfl⟩
  · ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hx
      by_cases hxa : ∃ k, a k = x
      · obtain ⟨k, rfl⟩ := hxa
        refine ⟨{a k}, ?_, rfl⟩
        simp only [mem_filter, mem_union, pts, ivs, mem_image, mem_univ, true_and]
        refine ⟨Or.inl ⟨k, rfl⟩, ?_⟩
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        rw [hy]; exact hx
      · push_neg at hxa
        obtain ⟨l, hl1, hl2⟩ := exists_lo a x
        obtain ⟨r, hr1, hr2⟩ := exists_hi a x
        refine ⟨I (l.map a) (r.map a), ?_, ⟨hl1, hr1⟩⟩
        simp only [mem_filter, mem_union, pts, ivs, mem_image, mem_univ, true_and]
        refine ⟨Or.inr ⟨(l, r), rfl⟩, ?_⟩
        rintro x' ⟨hx'1, hx'2⟩
        have h1 : ∀ i, a i < x ↔ a i < x' := by
          intro i
          constructor
          · intro hi
            obtain ⟨v, hv, hiv⟩ := hl2 i hi
            exact hiv.trans_lt (hx'1 v hv)
          · intro hi
            by_contra h'
            have : x < a i := lt_of_le_of_ne (not_lt.1 h') (hxa i).symm
            obtain ⟨w, hw, hwi⟩ := hr2 i this
            exact lt_asymm hi ((hx'2 w hw).trans_le hwi)
        have h2 : ∀ i, x < a i ↔ x' < a i := by
          intro i
          constructor
          · intro hi
            obtain ⟨w, hw, hwi⟩ := hr2 i hi
            exact (hx'2 w hw).trans_le hwi
          · intro hi
            by_contra h'
            have : a i < x := lt_of_le_of_ne (not_lt.1 h') (hxa i)
            obtain ⟨v, hv, hiv⟩ := hl2 i this
            exact lt_asymm hi (hiv.trans_lt (hx'1 v hv))
        exact (holds_iff f _ _ (diag_snoc (fun i j ↦ Iff.rfl) h1 h2)).1 hx
    · rintro ⟨s, hs, hxs⟩
      exact (mem_filter.1 hs).2 hxs
