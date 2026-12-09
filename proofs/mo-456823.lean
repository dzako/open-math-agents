import OMAStatements.S_mo_456823
import Mathlib

namespace OMA.P456823

open CategoryTheory OMA.S_mo_456823

variable {k : Type} [Field k] {ι : Type} (J : ι → Set ℝ)

abbrev DS (k : Type) [Field k] {ι : Type} (J : ι → Set ℝ) (t : ℝ) :=
  DirectSum ι (fun i => intervalFiber k (J i) t)

theorem mem_fib {J0 : Set ℝ} {t : ℝ} (h : t ∈ J0) : (1 : k) ∈ intervalFiber k J0 t := by
  simp [intervalFiber, h]

theorem fib_zero {J0 : Set ℝ} {t : ℝ} (h : t ∉ J0) (x : intervalFiber k J0 t) : (x : k) = 0 := by
  have hx := x.2
  simp only [intervalFiber, if_neg h] at hx
  exact hx

noncomputable def coord (t : ℝ) (i : ι) : DS k J t →ₗ[k] k :=
  (intervalFiber k (J i) t).subtype ∘ₗ
    DirectSum.component k ι (fun i => intervalFiber k (J i) t) i

theorem coord_apply (t : ℝ) (i : ι) (x : DS k J t) : coord J t i x = ((x i : _) : k) := rfl

noncomputable def Dmap (s t : ℝ) : DS k J s →ₗ[k] DS k J t :=
  DirectSum.lmap (fun i => intervalMap k (J i) s t)

open Classical in
theorem coord_Dmap (s t : ℝ) (i : ι) (x : DS k J s) :
    coord J t i (Dmap J s t x) = if s ∈ J i ∧ t ∈ J i then coord J s i x else 0 := by
  rw [coord_apply, coord_apply, Dmap, DirectSum.lmap_apply]
  unfold intervalMap
  by_cases ht : t ∈ J i <;> by_cases hs : s ∈ J i <;> simp [ht, hs]

open Classical in
noncomputable def bvec (t : ℝ) (i : ι) (hi : t ∈ J i) : DS k J t :=
  DirectSum.lof k ι (fun i => intervalFiber k (J i) t) i ⟨1, mem_fib hi⟩

open Classical in
theorem coord_bvec (t : ℝ) (i j : ι) (hi : t ∈ J i) :
    coord J t j (bvec (k := k) J t i hi) = if i = j then 1 else 0 := by
  unfold coord bvec
  classical
  by_cases h : i = j
  · subst h
    simp [DirectSum.component.lof_self]
  · rw [if_neg h]
    show (((DirectSum.of (fun i => intervalFiber k (J i) t) i ⟨1, mem_fib hi⟩ : DS k J t) j : _) : k) = 0
    rw [DirectSum.of_eq_of_ne i j _ (Ne.symm h)]
    rfl

theorem Dmap_bvec (s t : ℝ) (i : ι) (hs : s ∈ J i) (ht : t ∈ J i) :
    Dmap J s t (bvec (k := k) J s i hs) = bvec J t i ht := by
  classical
  unfold Dmap bvec
  rw [DirectSum.lmap_lof]
  congr 1
  unfold intervalMap
  simp [hs, ht]

theorem span_top (t : ℝ) :
    Submodule.span k (Set.range (fun p : {i // t ∈ J i} => bvec (k := k) J t p.1 p.2)) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ i ∈ x.support,
      DirectSum.lof k ι (fun i => intervalFiber k (J i) t) i (x i) := by
    conv_lhs => rw [← DirectSum.sum_support_of x]
    rfl
  rw [hx]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : t ∈ J i
  · have : DirectSum.lof k ι (fun i => intervalFiber k (J i) t) i (x i) =
        ((x i : _) : k) • bvec J t i hi := by
      unfold bvec
      rw [← LinearMap.map_smul]
      congr 1
      apply Subtype.ext
      simp
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  · have : x i = 0 := Subtype.ext (fib_zero hi _)
    rw [this, map_zero]
    exact Submodule.zero_mem _

theorem webb_mem (n : ℕ) (f : ℕ → k) (hf : ∀ m < n, f m = 0) :
    f ∈ webbSubmodule k (-(n : ℝ)) := by
  intro m hm
  apply hf
  have h1 : ⌊(-(n : ℝ))⌋ = -(n : ℤ) := by
    rw [show (-(n : ℝ)) = ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
  rw [h1] at hm
  have : min (-(n : ℤ)) 0 = -(n : ℤ) := min_eq_left (by omega)
  rw [this] at hm
  omega

theorem webb_top : webbSubmodule k 0 = ⊤ := by
  rw [eq_top_iff]
  intro f _ m hm
  simp only [Int.floor_zero, min_self, neg_zero] at hm
  omega

theorem webb_zero (n : ℕ) (f : ℕ → k) (hf : f ∈ webbSubmodule k (-(n : ℝ))) :
    ∀ m < n, f m = 0 := by
  intro m hm
  apply hf m
  have h1 : ⌊(-(n : ℝ))⌋ = -(n : ℤ) := by
    rw [show (-(n : ℝ)) = ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
  rw [h1]
  have : min (-(n : ℤ)) 0 = -(n : ℤ) := min_eq_left (by omega)
  rw [this]
  omega

theorem aleph0_lt_rank_fun : Cardinal.aleph0 < Module.rank k (ℕ → k) := by
  classical
  rw [rank_fun_infinite]
  have hinj : Function.Injective (fun s : Set ℕ => (fun n => if n ∈ s then (1 : k) else 0)) := by
    intro s t hst
    ext n
    have := congrFun hst n
    by_cases hs : n ∈ s <;> by_cases ht : n ∈ t <;> simp_all
  calc Cardinal.aleph0 < 2 ^ Cardinal.aleph0 := Cardinal.cantor _
    _ = Cardinal.mk (Set ℕ) := by rw [Cardinal.mk_set, Cardinal.mk_nat]
    _ ≤ Cardinal.mk (ℕ → k) := Cardinal.mk_le_of_injective hinj

theorem main' (ι : Type) (J : ι → Set ℝ) (hJ : ∀ i, (J i).OrdConnected)
    (e : webbModule k ≅ directSumIntervals k J hJ) : False := by
  classical
  let E : ∀ t : ℝ, webbSubmodule k t ≃ₗ[k] DS k J t := fun t => (e.app t).toLinearEquiv
  have nat : ∀ (s t : ℝ) (h : s ≤ t) (f : webbSubmodule k s) (hf : f.1 ∈ webbSubmodule k t),
      E t ⟨f.1, hf⟩ = Dmap J s t (E s f) := by
    intro s t h f hf
    have := congrArg (fun φ => ModuleCat.Hom.hom φ f) (e.hom.naturality (homOfLE h))
    exact this
  have vanish : ∀ (n : ℕ) (f : webbSubmodule k 0), (∀ m < n, f.1 m = 0) →
      ∀ i, -(n : ℝ) ∉ J i → coord J 0 i (E 0 f) = 0 := by
    intro n f hf i hi
    have h0 : (-(n : ℝ)) ≤ 0 := by simp
    have := nat (-(n : ℝ)) 0 h0 ⟨f.1, webb_mem n f.1 hf⟩ f.2
    have hf' : (⟨f.1, f.2⟩ : webbSubmodule k 0) = f := rfl
    rw [hf'] at this
    rw [this, coord_Dmap, if_neg (fun h => hi h.1)]
  have hA : ∀ i, (0 : ℝ) ∈ J i → ∃ n : ℕ, -(n : ℝ) ∉ J i := by
    intro i hi
    by_contra hall
    push Not at hall
    set g := (E 0).symm (bvec J 0 i hi) with hg
    have hg0 : g = 0 := by
      apply Subtype.ext
      funext m
      have h0 : (-((m + 1 : ℕ) : ℝ)) ≤ 0 := by
        have := Nat.cast_nonneg (α := ℝ) (m + 1); linarith
      set f := (E (-((m + 1 : ℕ) : ℝ))).symm (bvec J _ i (hall (m + 1)))
      have hfm : f.1 ∈ webbSubmodule k 0 := by rw [webb_top]; trivial
      have h1 := nat _ 0 h0 f hfm
      rw [LinearEquiv.apply_symm_apply, Dmap_bvec J _ 0 i (hall (m + 1)) hi] at h1
      have h2 : (⟨f.1, hfm⟩ : webbSubmodule k 0) = g := by
        rw [hg, ← h1, LinearEquiv.symm_apply_apply]
      have h3 := webb_zero (m + 1) f.1 f.2 m (by omega)
      rw [← h2]
      exact h3
    have : bvec (k := k) J 0 i hi = 0 := by
      rw [← (E 0).apply_symm_apply (bvec J 0 i hi), ← hg, hg0, map_zero]
    have h4 := coord_bvec (k := k) J 0 i i hi
    rw [this, map_zero, if_pos rfl] at h4
    exact zero_ne_one h4
  have hB : ∀ n : ℕ, Set.Finite {i | (0 : ℝ) ∈ J i ∧ -(n : ℝ) ∉ J i} := by
    intro n
    by_contra hinf
    obtain ⟨T, hT, hTc⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 1)
    let v : T → (Fin n → k) := fun j m =>
      ((E 0).symm (bvec J 0 j.1 (hT j.2).1)).1 m
    have hnli : ¬ LinearIndependent k v := by
      intro hli
      have := hli.fintype_card_le_finrank
      simp [hTc] at this
    obtain ⟨c, hsum, j0, hj0⟩ := Fintype.not_linearIndependent_iff.1 hnli
    let h : webbSubmodule k 0 := ∑ j : T, c j • (E 0).symm (bvec J 0 j.1 (hT j.2).1)
    have hh : ∀ m < n, h.1 m = 0 := by
      intro m hm
      have := congrFun hsum ⟨m, hm⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simp only [h, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      exact this
    have hv := vanish n h hh j0.1 (hT j0.2).2
    have hE : E 0 h = ∑ j : T, c j • bvec J 0 j.1 (hT j.2).1 := by
      simp only [h, map_sum, map_smul, LinearEquiv.apply_symm_apply]
    rw [hE, map_sum] at hv
    simp only [map_smul, coord_bvec, smul_eq_mul, mul_ite, mul_one, mul_zero] at hv
    rw [Finset.sum_eq_single j0] at hv
    · rw [if_pos rfl] at hv
      exact hj0 hv
    · intro j _ hj
      rw [if_neg]
      intro hjj
      exact hj (Subtype.ext hjj)
    · intro h0; exact absurd (Finset.mem_univ j0) h0
  have hC : Set.Countable {i | (0 : ℝ) ∈ J i} := by
    refine Set.Countable.mono ?_ (Set.countable_iUnion fun n => (hB n).countable)
    intro i hi
    obtain ⟨n, hn⟩ := hA i hi
    exact Set.mem_iUnion.2 ⟨n, hi, hn⟩
  have hrD : Module.rank k (DS k J 0) ≤ Cardinal.aleph0 := by
    have h1 := rank_span_le (R := k)
      (Set.range (fun p : {i // (0 : ℝ) ∈ J i} => bvec (k := k) J 0 p.1 p.2))
    rw [span_top, rank_top] at h1
    refine h1.trans ((Cardinal.mk_range_le).trans ?_)
    have : Countable {i // (0 : ℝ) ∈ J i} := hC.to_subtype
    exact Cardinal.mk_le_aleph0
  have hrW : Module.rank k (webbSubmodule k 0) = Module.rank k (ℕ → k) :=
    (LinearEquiv.ofTop _ webb_top).rank_eq
  have := (E 0).rank_eq
  rw [hrW] at this
  have h5 := aleph0_lt_rank_fun (k := k)
  rw [this] at h5
  exact absurd hrD (not_le.2 h5)

end OMA.P456823

theorem OMA.solution : type_of% @OMA.S_mo_456823.main := by
  intro k _ ⟨ι, J, hJ, ⟨e⟩⟩
  exact OMA.P456823.main' ι J hJ e
