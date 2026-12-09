import OMAStatements.S_mo_207552
import Mathlib

open OMA.S_mo_207552

theorem OMA.mo207552_mp {n k : ℕ} (a : Fin n → ℝ) (σ : Fin n → Fin k) :
    Multipodal (fun i => vertex a (Finset.univ.filter (fun j => σ j = i))) := by
  constructor
  · intro i i' j
    simp only [vertex]
    split_ifs <;> simp [abs_neg, abs_abs]
  · intro j hj
    obtain ⟨i, hi⟩ := hj
    have hpos : 0 < |a j| := by
      rcases lt_or_eq_of_le (abs_nonneg (a j)) with h | h
      · exact h
      · exfalso; apply hi; simp only [vertex]; split_ifs <;> simp [← h]
    refine ⟨σ j, by simp [vertex, hpos], fun i' hi' => ?_⟩
    by_contra hne
    simp only [vertex, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
    rw [if_neg (fun h => hne h.symm)] at hi'
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_207552.main := by
  intro n k hk f
  classical
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let i2 : Fin k := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  constructor
  · intro H a
    let g : Finset (Fin n) → ℝ := fun s => f (vertex a s)
    have hsum : ∀ σ : Fin n → Fin k,
        ∑ i, g (Finset.univ.filter (fun j => σ j = i)) = 0 :=
      fun σ => H _ (OMA.mo207552_mp a σ)
    have hunion : ∀ s t : Finset (Fin n), Disjoint s t → g (s ∪ t) = g s + g t - g ∅ := by
      intro s t hst
      let σA : Fin n → Fin k := fun j => if j ∈ s then i0 else if j ∈ t then i1 else i2
      let σB : Fin n → Fin k := fun j => if j ∈ s ∪ t then i0 else i2
      have hd : ∑ i, (g (Finset.univ.filter (fun j => σA j = i)) -
          g (Finset.univ.filter (fun j => σB j = i))) = 0 := by
        rw [Finset.sum_sub_distrib, hsum, hsum, sub_zero]
      rw [Fintype.sum_eq_add i0 i1 h01] at hd
      · have eA0 : Finset.univ.filter (fun j => σA j = i0) = s := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, σA]
          split_ifs with h1 h2 <;> simp_all [Ne.symm h01, Ne.symm h02]
        have eA1 : Finset.univ.filter (fun j => σA j = i1) = t := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, σA]
          split_ifs with h1 h2
          · simp only [h01, false_iff]
            exact Finset.disjoint_left.mp hst h1
          · simp [h2]
          · simp [h12.symm, h2]
        have eB0 : Finset.univ.filter (fun j => σB j = i0) = s ∪ t := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, σB]
          split_ifs with h1 <;> simp_all [Ne.symm h02]
        have eB1 : Finset.univ.filter (fun j => σB j = i1) = ∅ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, σB, Finset.notMem_empty,
            iff_false]
          split_ifs <;> simp [h01, h12.symm]
        rw [eA0, eA1, eB0, eB1] at hd
        linarith
      · intro i hi
        have : Finset.univ.filter (fun j => σA j = i) = Finset.univ.filter (fun j => σB j = i) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, σA, σB, Finset.mem_union]
          by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp [hs, ht, Ne.symm hi.1, Ne.symm hi.2]
        rw [this, sub_self]
    have hmod : ∀ s : Finset (Fin n), g s = g ∅ + ∑ j ∈ s, (g {j} - g ∅) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.insert_eq, hunion _ _ (Finset.disjoint_singleton_left.mpr hj),
          Finset.sum_union (Finset.disjoint_singleton_left.mpr hj), Finset.sum_singleton, ih]
        ring
    refine ⟨hmod, ?_⟩
    have h0 := hsum (fun _ => i0)
    have hsplit : ∑ i, g (Finset.univ.filter (fun j : Fin n => i0 = i)) =
        ∑ i, (g (Finset.univ.filter (fun j : Fin n => i0 = i)) - g ∅) + ∑ _i : Fin k, g ∅ := by
      rw [← Finset.sum_add_distrib]; simp
    rw [hsplit, Fintype.sum_eq_single i0] at h0
    · have hu : Finset.univ.filter (fun _j : Fin n => i0 = i0) = Finset.univ := by simp
      rw [hu, hmod Finset.univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h0
      show (k : ℝ) * g ∅ + ∑ j, (g {j} - g ∅) = 0
      linarith
    · intro i hi
      have : Finset.univ.filter (fun _j : Fin n => i0 = i) = ∅ := by
        simp [Ne.symm hi]
      rw [this, sub_self]
  · intro H x hx
    let a : Fin n → ℝ := fun j => |x i0 j|
    let g : Finset (Fin n) → ℝ := fun s => f (vertex a s)
    let s : Fin k → Finset (Fin n) := fun i => Finset.univ.filter (fun j => 0 < x i j)
    have hxe : ∀ i, x i = vertex a (s i) := by
      intro i
      funext j
      simp only [vertex, a, s, Finset.mem_filter, Finset.mem_univ, true_and, abs_abs]
      have habs := hx.1 i i0 j
      split_ifs with hpos
      · rw [← habs, abs_of_pos hpos]
      · rw [← habs, abs_of_nonpos (not_lt.mp hpos), neg_neg]
    obtain ⟨hmod, hlast⟩ := H a
    have hD0 : ∀ j, a j = 0 → g {j} - g ∅ = 0 := by
      intro j hj
      have : vertex a {j} = vertex a ∅ := by
        funext j'
        simp only [vertex, Finset.mem_singleton, Finset.notMem_empty, if_false]
        split_ifs with h
        · subst h; simp [hj]
        · rfl
      simp [g, this]
    have hinner : ∀ j, ∑ i, (if j ∈ s i then g {j} - g ∅ else 0) = g {j} - g ∅ := by
      intro j
      by_cases hj : a j = 0
      · rw [hD0 j hj]; simp
      · have hne : x i0 j ≠ 0 := fun h => hj (by simp [a, h])
        obtain ⟨i', hi', huniq⟩ := hx.2 j ⟨i0, hne⟩
        rw [Fintype.sum_eq_single i']
        · simp [s, hi']
        · intro i hi
          have : ¬ (0 < x i j) := fun h => hi (huniq i h)
          simp [s, this]
    calc ∑ i, f (x i) = ∑ i, g (s i) := by simp only [hxe]; rfl
      _ = ∑ i, (g ∅ + ∑ j ∈ s i, (g {j} - g ∅)) := Finset.sum_congr rfl (fun i _ => hmod (s i))
      _ = (k : ℝ) * g ∅ + ∑ j, ∑ i, (if j ∈ s i then g {j} - g ∅ else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Finset.sum_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = 0 := by simp only [hinner]; exact hlast
