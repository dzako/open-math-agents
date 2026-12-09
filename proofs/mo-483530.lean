import OMAStatements.S_mo_483530
import Mathlib

namespace OMA.Sol483530

open SimpleGraph CategoryTheory Classical

variable {H : Type*} [Group H] {X : SimpleGraph H}

def ec (e : X.end) (K : Finset H) : X.ComponentCompl K := e.1 (Opposite.op K)

lemma ec_hom (e : X.end) {K L : Finset H} (h : K ⊆ L) : (ec e L).hom h = ec e K :=
  e.2 (CategoryTheory.opHomOfLE h)

lemma mem_ec_of_sub (e : X.end) {K L : Finset H} (h : K ⊆ L) {v : H} (hv : v ∈ ec e L) :
    v ∈ ec e K := by
  rw [← ec_hom e h]
  exact ComponentCompl.subset_hom _ h hv

lemma eq_of_mem {K : Finset H} {C D : X.ComponentCompl K} {v : H} (hC : v ∈ C) (hD : v ∈ D) :
    C = D := by
  obtain ⟨_, h1⟩ := ComponentCompl.mem_supp_iff.mp hC
  obtain ⟨_, h2⟩ := ComponentCompl.mem_supp_iff.mp hD
  rw [← h1, ← h2]

lemma end_ext {d e : X.end} (h : ∀ K, ec d K = ec e K) : d = e :=
  Subtype.ext (funext fun K => h K.unop)

lemma same_trans (hX : ∀ g x y : H, X.Adj x y ↔ X.Adj (g*x) (g*y)) (g : H)
    (K K' : Finset H) (hK : ∀ x, g * x ∈ K' ↔ x ∈ K) {v w : H} {C : X.ComponentCompl K}
    (hv : v ∈ C) (hw : w ∈ C) : ∃ D : X.ComponentCompl K', g * v ∈ D ∧ g * w ∈ D := by
  obtain ⟨hv', h1⟩ := ComponentCompl.mem_supp_iff.mp hv
  obtain ⟨hw', h2⟩ := ComponentCompl.mem_supp_iff.mp hw
  have hvw : X.componentComplMk hv' = X.componentComplMk hw' := h1.trans h2.symm
  let φ : X.induce (K : Set H)ᶜ →g X.induce (K' : Set H)ᶜ :=
    { toFun := fun x => ⟨g * x.1, fun h => x.2 ((hK x.1).mp h)⟩
      map_rel' := fun {a b} h => (hX g a.1 b.1).mp h }
  have hr := (ConnectedComponent.exact hvw).map φ
  have hgv : g * v ∉ K' := fun h => hv' ((hK v).mp h)
  have hgw : g * w ∉ K' := fun h => hw' ((hK w).mp h)
  refine ⟨X.componentComplMk hgv, X.componentComplMk_mem hgv, ?_⟩
  exact ComponentCompl.mem_supp_iff.mpr ⟨hgw, (ConnectedComponent.sound hr).symm⟩

lemma mem_of_walk {K : Finset H} {C : X.ComponentCompl K} {u v : H} (p : X.Walk u v)
    (hp : ∀ z ∈ p.support, z ∉ K) (hu : u ∈ C) : v ∈ C := by
  induction p with
  | nil => exact hu
  | @cons a b c h q ih =>
    have hb : b ∉ K := hp b (by simp)
    exact ih (fun z hz => hp z (by simp [hz])) (ComponentCompl.mem_of_adj a b hu hb h)

lemma out_mem {K K2 : Finset H} {C : X.ComponentCompl K} {Q : X.ComponentCompl K2}
    (hKQ : ∀ y ∈ K, y ∈ Q) (hK2C : ∀ y ∈ K2, y ∈ C) :
    ∀ {y z : H} (r : X.Walk y z), z ∈ K → y ∉ C → y ∈ Q := by
  intro y z r
  induction r with
  | nil => intro hz _; exact hKQ _ hz
  | @cons a a' c h r' ih =>
    intro hz hyC
    by_cases haK : a ∈ K
    · exact hKQ a haK
    · have ha'C : a' ∉ C := by
        intro ha'
        by_cases ha'K : a' ∈ K
        · exact ComponentCompl.notMem_of_mem ha' ha'K
        · exact hyC (ComponentCompl.mem_of_adj a' a ha' haK h.symm)
      have := ih hz ha'C
      exact ComponentCompl.mem_of_adj a' a this (fun h' => hyC (hK2C a h')) h.symm

def Trans (g : H) (e e' : X.end) : Prop :=
  ∀ (K K' : Finset H), (∀ x, g * x ∈ K' ↔ x ∈ K) → ∀ v, v ∈ ec e K → g * v ∈ ec e' K'

lemma rel_image' (g : H) (K' : Finset H) :
    ∀ x, g * x ∈ K' ↔ x ∈ K'.image (fun y => g⁻¹ * y) := by
  intro x
  simp only [Finset.mem_image]
  constructor
  · intro h; exact ⟨g * x, h, by simp⟩
  · rintro ⟨y, hy, rfl⟩; simpa using hy

lemma rel_image (g : H) (K : Finset H) : ∀ x, g * x ∈ K.image (fun y => g * y) ↔ x ∈ K := by
  intro x
  simp

lemma exists_trans (hX : ∀ g x y : H, X.Adj x y ↔ X.Adj (g*x) (g*y)) (g : H) (e : X.end) :
    ∃ e' : X.end, Trans g e e' := by
  let Kof : Finset H → Finset H := fun K' => K'.image (fun x => g⁻¹ * x)
  have hKof : ∀ K' x, g * x ∈ K' ↔ x ∈ Kof K' := fun K' => rel_image' g K'
  have hne : ∀ K' : Finset H, ∃ v, v ∈ ec e (Kof K') := fun K' => (ec e (Kof K')).nonempty
  let pick : Finset H → H := fun K' => (hne K').choose
  have hpick : ∀ K', pick K' ∈ ec e (Kof K') := fun K' => (hne K').choose_spec
  have hpickK : ∀ K', g * pick K' ∉ K' := fun K' h =>
    ComponentCompl.notMem_of_mem (hpick K') ((hKof K' _).mp h)
  let s : ∀ K : (Finset H)ᵒᵖ, X.componentComplFunctor.obj K :=
    fun K => X.componentComplMk (hpickK K.unop)
  have hs : s ∈ X.componentComplFunctor.sections := by
    intro K L f
    have hLK : L.unop ⊆ K.unop := CategoryTheory.leOfHom f.unop
    show (X.componentComplMk (hpickK K.unop)).hom hLK = X.componentComplMk (hpickK L.unop)
    rw [ComponentCompl.hom_mk _ (Finset.coe_subset.mpr hLK)]
    have h1 : pick K.unop ∈ ec e (Kof L.unop) :=
      mem_ec_of_sub e (Finset.image_subset_image hLK) (hpick K.unop)
    obtain ⟨D, hD1, hD2⟩ := same_trans hX g (Kof L.unop) L.unop (fun x => hKof _ x) h1
      (hpick L.unop)
    exact (eq_of_mem (X.componentComplMk_mem _) hD1).trans
      (eq_of_mem (X.componentComplMk_mem _) hD2).symm
  refine ⟨⟨s, hs⟩, ?_⟩
  intro K K' hK v hv
  have hKK : Kof K' = K := Finset.ext fun x => (hKof K' x).symm.trans (hK x)
  have hp : pick K' ∈ ec e K := by
    have := hpick K'
    rw [hKK] at this
    exact this
  obtain ⟨D, hD1, hD2⟩ := same_trans hX g K K' hK hv hp
  show g * v ∈ X.componentComplMk (hpickK K')
  rw [eq_of_mem (X.componentComplMk_mem (hpickK K')) hD2]
  exact hD1

lemma iso_trans (hX : ∀ g x y : H, X.Adj x y ↔ X.Adj (g*x) (g*y)) {g : H} {e e' : X.end}
    (ht : Trans g e e') {K : Finset H} (hiso : ∀ d : X.end, ec d K = ec e K → d = e)
    (K' : Finset H) (hK : ∀ x, g * x ∈ K' ↔ x ∈ K) :
    ∀ d' : X.end, ec d' K' = ec e' K' → d' = e' := by
  intro d' hd'
  obtain ⟨d, hd⟩ := exists_trans hX g⁻¹ d'
  have hde : d = e := by
    apply hiso
    obtain ⟨w, hw⟩ := (ec d' K').nonempty
    obtain ⟨v, hv⟩ := (ec e K).nonempty
    have hrel : ∀ x, g⁻¹ * x ∈ K ↔ x ∈ K' := by
      intro x
      rw [← hK]
      simp
    have h1 : g⁻¹ * w ∈ ec d K := hd K' K hrel w hw
    have h2 : g * v ∈ ec d' K' := by rw [hd']; exact ht K K' hK v hv
    obtain ⟨D, hD1, hD2⟩ := same_trans hX g⁻¹ K' K hrel hw h2
    simp only [inv_mul_cancel_left] at hD2
    rw [eq_of_mem h1 hD1, eq_of_mem hD2 hv]
  subst hde
  apply end_ext
  intro L
  obtain ⟨u, hu⟩ := (ec d' L).nonempty
  have h1 : g⁻¹ * u ∈ ec d (L.image (fun y => g⁻¹ * y)) :=
    hd L _ (rel_image g⁻¹ L) u hu
  have h2 := ht _ L (rel_image' g L) _ h1
  simp only [mul_inv_cancel_left] at h2
  exact eq_of_mem hu h2

lemma trans_inj (hX : ∀ g x y : H, X.Adj x y ↔ X.Adj (g*x) (g*y)) {g : H} {e0 e1 e' : X.end}
    (h0 : Trans g e0 e') (h1 : Trans g e1 e') : e0 = e1 := by
  apply end_ext
  intro K
  obtain ⟨v, hv⟩ := (ec e0 K).nonempty
  obtain ⟨w, hw⟩ := (ec e1 K).nonempty
  have a := h0 K _ (rel_image g K) v hv
  have b := h1 K _ (rel_image g K) w hw
  have hrel : ∀ x, g⁻¹ * x ∈ K ↔ x ∈ K.image (fun y => g * y) := by
    intro x
    rw [← rel_image g K]
    simp
  obtain ⟨D, hD1, hD2⟩ := same_trans hX g⁻¹ _ K hrel a b
  simp only [inv_mul_cancel_left] at hD1 hD2
  rw [eq_of_mem hv hD1, eq_of_mem hw hD2]

theorem no_example (H : Type*) [Group H] (X : SimpleGraph H) (hconn : X.Connected)
    (hX : ∀ g x y : H, X.Adj x y ↔ X.Adj (g*x) (g*y)) (hinf : Infinite X.end)
    (hall : ∀ e : X.end, ∃ K : Finset H, ∀ d : X.end,
      d.1 (Opposite.op K) = e.1 (Opposite.op K) → d = e) : False := by
  let f := Infinite.natEmbedding X.end
  set e0 := f 0
  set e1 := f 1
  set e2 := f 2
  have h01 : e0 ≠ e1 := fun h => by simpa using f.injective h
  have h02 : e0 ≠ e2 := fun h => by simpa using f.injective h
  have h12 : e1 ≠ e2 := fun h => by simpa using f.injective h
  obtain ⟨K0, hK0⟩ := hall e0
  obtain ⟨K1, hK1⟩ := hall e1
  let b : H := 1
  let w : ∀ k : H, X.Walk b k := fun k => (hconn.preconnected b k).some
  let K : Finset H := insert b ((K0 ∪ K1).biUnion (fun k => (w k).support.toFinset))
  have hbK : b ∈ K := Finset.mem_insert_self _ _
  have hKw : ∀ y ∈ K, ∃ q : X.Walk b y, ∀ x ∈ q.support, x ∈ K := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨Walk.nil, by simp [hbK]⟩
    · obtain ⟨k, hk, hyk⟩ := Finset.mem_biUnion.mp hy
      have hyk' : y ∈ (w k).support := List.mem_toFinset.mp hyk
      refine ⟨(w k).takeUntil y hyk', fun x hx => ?_⟩
      have := Walk.support_takeUntil_subset_support (w k) hyk' hx
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨k, hk, List.mem_toFinset.mpr this⟩)
  have hK0K : K0 ⊆ K := by
    intro k hk
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨k, Finset.mem_union_left _ hk,
      List.mem_toFinset.mpr (Walk.end_mem_support _)⟩)
  have hK1K : K1 ⊆ K := by
    intro k hk
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨k, Finset.mem_union_right _ hk,
      List.mem_toFinset.mpr (Walk.end_mem_support _)⟩)
  have hiso : ∀ (e : X.end) (K0 : Finset H), K0 ⊆ K →
      (∀ d : X.end, ec d K0 = ec e K0 → d = e) → ∀ d : X.end, ec d K = ec e K → d = e := by
    intro e K0 hsub hK0 d hd
    apply hK0
    rw [← ec_hom d hsub, ← ec_hom e hsub, hd]
  have hiso0 := hiso e0 K0 hK0K hK0
  have hiso1 := hiso e1 K1 hK1K hK1
  set C := ec e0 K with hCdef
  have hCinf : (C : Set H).Infinite := (ec e0 K).infinite_iff_in_all_ranges.mpr
    (fun L h => ⟨ec e0 L, ec_hom e0 h⟩)
  obtain ⟨x, hxC, hxB⟩ := hCinf.exists_notMem_finset
    ((K ×ˢ K).image (fun q : H × H => q.1 * q.2⁻¹ * b))
  set g : H := x * b⁻¹ with hg
  have hgb : g * b = x := by simp [hg, b]
  have hgK : ∀ k ∈ K, ∀ k' ∈ K, g * k ≠ k' := by
    intro k hk k' hk' h
    apply hxB
    refine Finset.mem_image.mpr ⟨(k', k), Finset.mem_product.mpr ⟨hk', hk⟩, ?_⟩
    simp only
    rw [← h, ← hgb]
    group
  let gK : Finset H := K.image (fun y => g * y)
  have hgKdisj : ∀ y ∈ K, y ∉ gK := by
    intro y hy hy'
    obtain ⟨k, hk, hk'⟩ := Finset.mem_image.mp hy'
    exact hgK k hk y hy hk'
  let φ : X →g X := ⟨fun y => g * y, fun h => (hX g _ _).mp h⟩
  have hgKC : ∀ k ∈ K, g * k ∈ C := by
    intro k hk
    obtain ⟨q, hq⟩ := hKw k hk
    refine mem_of_walk (q.map φ) ?_ (by rw [show φ b = x from hgb]; exact hxC)
    intro z hz
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨z', hz', rfl⟩ := hz
    intro hzK
    exact hgK z' (hq z' hz') _ hzK rfl
  have hgKC' : ∀ y ∈ gK, y ∈ C := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    exact hgKC k hk
  have hb : b ∉ gK := hgKdisj b hbK
  let Q := X.componentComplMk hb
  have hKQ : ∀ y ∈ K, y ∈ Q := by
    intro y hy
    obtain ⟨q, hq⟩ := hKw y hy
    exact mem_of_walk q (fun z hz => hgKdisj z (hq z hz)) (X.componentComplMk_mem hb)
  have hQ : ∀ y, y ∉ C → y ∈ Q := by
    intro y hyC
    obtain ⟨r⟩ := hconn.preconnected y b
    exact out_mem hKQ hgKC' r hbK hyC
  have hne : ∀ e : X.end, e ≠ e0 → ec e K ≠ C := fun e he h => he (hiso0 e h)
  have hQe : ∀ e : X.end, e ≠ e0 → ec e gK = Q := by
    intro e he
    obtain ⟨y, hy⟩ := (ec e (K ∪ gK)).nonempty
    have hyK := mem_ec_of_sub e Finset.subset_union_left hy
    have hygK := mem_ec_of_sub e Finset.subset_union_right hy
    have hyC : y ∉ C := fun hyC => hne e he (eq_of_mem hyK hyC)
    exact eq_of_mem hygK (hQ y hyC)
  have hQ1 := hQe e1 (Ne.symm h01)
  have hQ2 := hQe e2 (Ne.symm h02)
  have key : ∀ e e' : X.end, Trans g e e' → (∀ d : X.end, ec d K = ec e K → d = e) →
      e' = e0 := by
    intro e e' ht hisoe
    have hiso' := iso_trans hX ht hisoe gK (rel_image g K)
    have hne' : ec e' gK ≠ Q := by
      intro hq
      apply h12
      rw [hiso' e1 (hQ1.trans hq.symm), hiso' e2 (hQ2.trans hq.symm)]
    apply hiso0
    obtain ⟨y, hy⟩ := (ec e' (K ∪ gK)).nonempty
    have hyK := mem_ec_of_sub e' Finset.subset_union_left hy
    have hygK := mem_ec_of_sub e' Finset.subset_union_right hy
    by_cases hyC : y ∈ C
    · exact eq_of_mem hyK hyC
    · exact absurd (eq_of_mem hygK (hQ y hyC)) hne'
  obtain ⟨e0', ht0⟩ := exists_trans hX g e0
  obtain ⟨e1', ht1⟩ := exists_trans hX g e1
  have k0 := key e0 e0' ht0 hiso0
  have k1 := key e1 e1' ht1 hiso1
  rw [k0] at ht0
  rw [k1] at ht1
  exact h01 (trans_inj hX ht0 ht1)

end OMA.Sol483530

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483530.main) := by
  rintro ⟨H, _, X, hconn, hX, hinf, hall⟩
  exact OMA.Sol483530.no_example H X hconn hX hinf hall
