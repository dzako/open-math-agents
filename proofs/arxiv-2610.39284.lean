import OMAStatements.S_arxiv_2610_39284
import Mathlib

namespace OMA.P_arxiv_2610_39284

open OMA.S_arxiv_2610_39284

def IsZ (x : ℚ) : Prop := ∃ n : ℤ, x = n

lemma isZ_zero : IsZ 0 := ⟨0, by simp⟩

lemma isZ_add {a b : ℚ} (ha : IsZ a) (hb : IsZ b) : IsZ (a + b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨x + y, by push_cast; ring⟩

lemma isZ_neg {a : ℚ} (ha : IsZ a) : IsZ (-a) := by
  obtain ⟨x, rfl⟩ := ha
  exact ⟨-x, by push_cast; ring⟩

lemma isZ_sub {a b : ℚ} (ha : IsZ a) (hb : IsZ b) : IsZ (a - b) := by
  rw [sub_eq_add_neg]
  exact isZ_add ha (isZ_neg hb)

lemma isZ_of_eq {a b : ℚ} (h : a = b) (ha : IsZ a) : IsZ b := h ▸ ha

variable {s : ℕ} (m : Fin s → ℕ)

lemma mem_root_iff (v : RootIdx m → ℚ) : v ∈ rootLattice m ↔ ∀ p, IsZ (v p) := by
  constructor
  · intro hv
    refine AddSubgroup.closure_induction (p := fun v _ => ∀ p, IsZ (v p)) ?_ ?_ ?_ ?_ hv
    · rintro x ⟨q, rfl⟩ p
      by_cases h : p = q
      · subst h
        exact ⟨1, by simp [simpleRoot]⟩
      · exact ⟨0, by simp [simpleRoot, h]⟩
    · intro p
      exact ⟨0, by simp⟩
    · intro a b _ _ ha hb p
      exact isZ_add (ha p) (hb p)
    · intro a _ ha p
      exact isZ_neg (ha p)
  · intro hv
    rw [← Finset.univ_sum_single v]
    refine AddSubgroup.sum_mem _ (fun p _ => ?_)
    obtain ⟨n, hn⟩ := hv p
    have : Pi.single p (v p) = n • simpleRoot m p := by
      rw [hn]
      funext q
      by_cases h : q = p
      · subst h
        simp [simpleRoot]
      · simp [simpleRoot, h]
    rw [this]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self p)) n

lemma form_root (y : RootIdx m → ℚ) (q : RootIdx m) :
    form m y (simpleRoot m q) = ∑ p, y p * gram m p q := by
  simp [form, simpleRoot, Matrix.toLinearMap₂'_apply', dotProduct]

lemma mem_dual_iff (y : RootIdx m → ℚ) :
    y ∈ dualLattice m ↔ ∀ q, IsZ (form m y (simpleRoot m q)) := by
  constructor
  · intro hy q
    exact (hy : ∀ r ∈ rootLattice m, ∃ n : ℤ, form m y r = n) _
      (AddSubgroup.subset_closure ⟨q, rfl⟩)
  · intro h
    show ∀ r ∈ rootLattice m, ∃ n : ℤ, form m y r = n
    intro r hr
    refine AddSubgroup.closure_induction (p := fun r _ => ∃ n : ℤ, form m y r = n)
      ?_ ?_ ?_ ?_ hr
    · rintro x ⟨q, rfl⟩
      exact h q
    · exact ⟨0, by simp⟩
    · rintro a b _ _ ⟨x, hx⟩ ⟨z, hz⟩
      exact ⟨x + z, by rw [map_add, hx, hz]; push_cast; ring⟩
    · rintro a _ ⟨x, hx⟩
      exact ⟨-x, by rw [map_neg, hx]; push_cast; ring⟩

def Y (y : RootIdx m → ℚ) (j : Fin s) (k : ℕ) : ℚ :=
  if h : k < 2 * m j - 1 then y ⟨j, ⟨k, h⟩⟩ else 0

lemma Y_fin (y : RootIdx m → ℚ) (j : Fin s) (i : Fin (2 * m j - 1)) :
    Y m y j i.val = y ⟨j, i⟩ := by
  simp [Y, i.isLt]

lemma Y_out (y : RootIdx m → ℚ) (j : Fin s) (k : ℕ) (hk : ¬ k < 2 * m j - 1) :
    Y m y j k = 0 := by
  simp [Y, hk]

lemma form_col (y : RootIdx m → ℚ) (j : Fin s) (i : Fin (2 * m j - 1)) :
    form m y (simpleRoot m ⟨j, i⟩) = -2 * Y m y j i + Y m y j (i + 1) +
      (if (i : ℕ) = 0 then 0 else Y m y j (i - 1)) := by
  rw [form_root, Fintype.sum_sigma, Finset.sum_eq_single j]
  · have key : ∀ i' : Fin (2 * m j - 1), y ⟨j, i'⟩ * gram m ⟨j, i'⟩ ⟨j, i⟩ =
        (if (i' : ℕ) = i then -2 * Y m y j i' else 0)
          + (if (i' : ℕ) = i + 1 then Y m y j i' else 0)
          + (if (i' : ℕ) + 1 = i then Y m y j i' else 0) := by
      intro i'
      rw [← Y_fin m y j i']
      have e : ((⟨j, i'⟩ : RootIdx m) = ⟨j, i⟩) ↔ ((i' : ℕ) = i) := by
        simp [Fin.ext_iff]
      simp only [gram, e, true_and]
      split_ifs <;> first | (exfalso; omega) | ring
    rw [Finset.sum_congr rfl (fun i' _ => key i')]
    rw [← Finset.sum_range (fun k => (if k = (i : ℕ) then -2 * Y m y j k else 0)
      + (if k = (i : ℕ) + 1 then Y m y j k else 0) + (if k + 1 = (i : ℕ) then Y m y j k else 0))]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    have h1 : (i : ℕ) ∈ Finset.range (2 * m j - 1) := Finset.mem_range.2 i.isLt
    rw [if_pos h1]
    have h2 : (if (i : ℕ) + 1 ∈ Finset.range (2 * m j - 1) then Y m y j (i + 1) else 0)
        = Y m y j (i + 1) := by
      split_ifs with h
      · rfl
      · rw [Y_out]
        simpa using h
    rw [h2]
    congr 1
    obtain ⟨i, hi⟩ := i
    cases i with
    | zero => simp
    | succ t =>
      simp [Finset.sum_ite_eq', show t < 2 * m j - 1 by omega]
  · intro j' _ hj'
    apply Finset.sum_eq_zero
    intro i' _
    simp [gram, hj']
  · intro h
    exact absurd (Finset.mem_univ _) h

def hv (c : Fin s → ℤ) : RootIdx m → ℚ :=
  fun p => if p.2.val % 2 = 0 then (c p.1 : ℚ) / 2 else 0

lemma Y_hv (c : Fin s → ℤ) (j : Fin s) (k : ℕ) :
    Y m (hv m c) j k = if k < 2 * m j - 1 ∧ k % 2 = 0 then (c j : ℚ) / 2 else 0 := by
  by_cases hk : k < 2 * m j - 1
  · simp [Y, hv, hk]
  · simp [Y, hk]

lemma hv_mem_dual (c : Fin s → ℤ) : hv m c ∈ dualLattice m := by
  rw [mem_dual_iff]
  rintro ⟨j, ⟨i, hi⟩⟩
  rw [form_col]
  simp only [Y_hv]
  split_ifs <;> (try (exfalso; omega)) <;>
    first
    | (refine ⟨-c j, ?_⟩; push_cast; linarith)
    | (refine ⟨c j, ?_⟩; push_cast; linarith)
    | (refine ⟨0, ?_⟩; push_cast; linarith)

lemma hv_apply (c : Fin s → ℤ) (j : Fin s) (i : Fin (2 * m j - 1)) :
    hv m c ⟨j, i⟩ = if i.val % 2 = 0 then (c j : ℚ) / 2 else 0 := rfl

lemma rel (y : RootIdx m → ℚ) (hy : y ∈ dualLattice m) (j : Fin s) (i : ℕ)
    (hi : i < 2 * m j - 1) :
    IsZ (-2 * Y m y j i + Y m y j (i + 1) + (if i = 0 then 0 else Y m y j (i - 1))) := by
  have h := (mem_dual_iff m y).1 hy ⟨j, ⟨i, hi⟩⟩
  rwa [form_col] at h

lemma half_Y (y : RootIdx m → ℚ) (h2 : ∀ p, IsZ (2 * y p)) (j : Fin s) (k : ℕ) :
    IsZ (2 * Y m y j k) := by
  by_cases hk : k < 2 * m j - 1
  · have := h2 ⟨j, ⟨k, hk⟩⟩
    simpa [Y, hk] using this
  · rw [Y_out m y j k hk, mul_zero]
    exact isZ_zero

lemma odd_Y (y : RootIdx m → ℚ) (hy : y ∈ dualLattice m) (h2 : ∀ p, IsZ (2 * y p))
    (j : Fin s) : ∀ t : ℕ, IsZ (Y m y j (2 * t + 1)) := by
  intro t
  induction t with
  | zero =>
    by_cases h0 : 0 < 2 * m j - 1
    · have h := rel m y hy j 0 h0
      rw [if_pos rfl, add_zero] at h
      show IsZ (Y m y j (0 + 1))
      exact isZ_of_eq (by ring) (isZ_add h (half_Y m y h2 j 0))
    · rw [Y_out m y j _ (by omega)]
      exact isZ_zero
  | succ t ih =>
    by_cases h0 : 2 * t + 2 < 2 * m j - 1
    · have h := rel m y hy j (2 * t + 2) h0
      rw [if_neg (show 2 * t + 2 ≠ 0 by omega), show 2 * t + 2 - 1 = 2 * t + 1 by omega] at h
      rw [show 2 * (t + 1) + 1 = 2 * t + 2 + 1 by ring]
      exact isZ_of_eq (by ring) (isZ_add (isZ_sub h ih) (half_Y m y h2 j (2 * t + 2)))
    · rw [Y_out m y j _ (by omega)]
      exact isZ_zero

lemma even_Y (y : RootIdx m → ℚ) (hy : y ∈ dualLattice m) (h2 : ∀ p, IsZ (2 * y p))
    (j : Fin s) : ∀ t : ℕ, 2 * t < 2 * m j - 1 → IsZ (Y m y j (2 * t) - Y m y j 0) := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [Nat.mul_zero, sub_self]
    exact isZ_zero
  | succ t ih =>
    intro ht
    have h := rel m y hy j (2 * t + 1) (by omega)
    rw [if_neg (show 2 * t + 1 ≠ 0 by omega), show 2 * t + 1 - 1 = 2 * t by omega,
      show 2 * t + 1 + 1 = 2 * (t + 1) by ring] at h
    exact isZ_of_eq (by ring) (isZ_sub (isZ_add (isZ_sub h (ih (by omega)))
      (half_Y m y h2 j (2 * t + 1))) (half_Y m y h2 j 0))

lemma half_aux (a : ℚ) (h2 : IsZ (2 * a)) (h : ¬ IsZ a) : IsZ (a - 1 / 2) := by
  obtain ⟨n, hn⟩ := h2
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact absurd ⟨k, by push_cast at hn; linarith⟩ h
  · exact ⟨k, by push_cast at hn; linarith⟩

def cv (ε : Fin s → ZMod 2) : Fin s → ℤ := fun j => ((ε j).val : ℤ)

def F (ε : Fin s → ZMod 2) : Discr m :=
  QuotientAddGroup.mk (⟨hv m (cv ε), hv_mem_dual m _⟩ : dualLattice m)

lemma mk_eq_iff (a b : dualLattice m) :
    (QuotientAddGroup.mk a : Discr m) = QuotientAddGroup.mk b ↔
      ∀ p, IsZ ((b : RootIdx m → ℚ) p - (a : RootIdx m → ℚ) p) := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, mem_root_iff]
  constructor
  · intro h p
    simpa [neg_add_eq_sub] using h p
  · intro h p
    simpa [neg_add_eq_sub] using h p

lemma zmod2_add (a b : ZMod 2) :
    (((a + b).val : ℤ)) = a.val + b.val - 2 * (((a.val + b.val) / 2 : ℕ) : ℤ) := by
  rw [ZMod.val_add]
  have := Nat.mod_add_div (a.val + b.val) 2
  omega

lemma F_add (ε δ : Fin s → ZMod 2) : F m (ε + δ) = F m ε + F m δ := by
  unfold F
  rw [← QuotientAddGroup.mk_add, mk_eq_iff]
  intro p
  simp only [AddSubgroup.coe_add, Pi.add_apply, hv, cv]
  split_ifs
  · rw [zmod2_add]
    exact ⟨(((ε p.1).val + (δ p.1).val) / 2 : ℕ), by push_cast; ring⟩
  · exact ⟨0, by simp⟩

def fhom : (Fin s → ZMod 2) →+ Discr m := AddMonoidHom.mk' (F m) (F_add m)

lemma zmod2_half (a : ZMod 2) (h : IsZ ((((a.val : ℤ)) : ℚ) / 2)) : a = 0 := by
  have hlt := ZMod.val_lt a
  have : a.val = 0 ∨ a.val = 1 := by omega
  rcases this with h1 | h1
  · exact (ZMod.val_eq_zero a).1 h1
  · exfalso
    obtain ⟨n, hn⟩ := h
    rw [h1] at hn
    push_cast at hn
    have h3 : ((1 : ℤ) : ℚ) = ((2 * n : ℤ) : ℚ) := by push_cast; linarith
    have h4 : (1 : ℤ) = 2 * n := by exact_mod_cast h3
    omega

theorem solution_main : type_of% @OMA.S_arxiv_2610_39284.main := by
  intro s m hm
  classical
  have v1 : (1 : ZMod 2).val = 1 := rfl
  refine ⟨fhom m, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro ε hε
    have hε' : (QuotientAddGroup.mk (⟨hv m (cv ε), hv_mem_dual m _⟩ : dualLattice m) :
        Discr m) = 0 := hε
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, mem_root_iff] at hε'
    funext j
    have hj : 0 < 2 * m j - 1 := by have := hm j; omega
    have h := hε' ⟨j, ⟨0, hj⟩⟩
    dsimp only at h
    rw [hv_apply, if_pos (by simp)] at h
    exact zmod2_half (ε j) h
  · ext z
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ε, rfl⟩
      rw [← map_nsmul]
      have : (2 • ε) = 0 := by
        funext j
        rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
        rw [show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
      rw [this, map_zero]
    · intro hz
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_addSubgroupOf, mem_root_iff] at hz
      have h2 : ∀ p, IsZ (2 * (y : RootIdx m → ℚ) p) := by
        intro p
        have := hz p
        simpa [nsmul_eq_mul] using this
      have hy := y.2
      refine ⟨fun j => if IsZ (Y m y j 0) then 0 else 1, ?_⟩
      show F m _ = _
      unfold F
      rw [mk_eq_iff]
      rintro ⟨j, ⟨i, hi⟩⟩
      rw [← Y_fin m (y : RootIdx m → ℚ) j ⟨i, hi⟩]
      dsimp only
      rw [hv_apply]
      simp only [cv, Fin.val_mk]
      rcases Nat.even_or_odd' i with ⟨t, rfl | rfl⟩
      · rw [if_pos (by omega)]
        by_cases hz0 : IsZ (Y m y j 0)
        · rw [if_pos hz0, ZMod.val_zero]
          exact isZ_of_eq (by push_cast; ring) (isZ_add (even_Y m y hy h2 j t hi) hz0)
        · rw [if_neg hz0, v1]
          exact isZ_of_eq (by push_cast; ring)
            (isZ_add (even_Y m y hy h2 j t hi) (half_aux _ (half_Y m y h2 j 0) hz0))
      · rw [if_neg (by omega)]
        exact isZ_of_eq (by ring) (odd_Y m y hy h2 j t)
  · intro j
    have E : hv m (cv (Pi.single j 1)) = halfOdd m j := by
      funext ⟨j', i⟩
      by_cases h : j' = j
      · subst h
        simp [hv, cv, halfOdd, v1]
      · simp [hv, cv, halfOdd, h]
    refine ⟨E ▸ hv_mem_dual m _, ?_⟩
    show F m _ = _
    unfold F
    rw [mk_eq_iff]
    intro p
    simp only [E, sub_self]
    exact isZ_zero

end OMA.P_arxiv_2610_39284

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_39284.main :=
  OMA.P_arxiv_2610_39284.solution_main
