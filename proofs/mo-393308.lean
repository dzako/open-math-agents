import OMAStatements.S_mo_393308

namespace OMA.P_mo_393308
open Finset PowerSeries OMA.S_mo_393308
noncomputable section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0ec33fa095066a575ed14d320eb9e77b4e89e93e/proofs/oeis-a110166.lean#L17-L22 (via LTS Wiki)
lemma invOneSubPow_one_pow (j : ℕ) :
    ((invOneSubPow ℚ 1).val : PowerSeries ℚ) ^ j = (invOneSubPow ℚ j).val := by
  induction j with
  | zero => simp [invOneSubPow_zero]
  | succ j ih =>
    rw [pow_succ, ih, invOneSubPow_add, Units.val_mul]

lemma coeff_invOneSubPow_eq (r k : ℕ) (hr : 0 < r) :
    coeff k (invOneSubPow ℚ r).val = ((r - 1 + k).choose (r - 1) : ℚ) := by
  rw [PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℚ r hr,
    PowerSeries.coeff_mk]

lemma invOneSubPow_one_mul_one_sub_X :
    (invOneSubPow ℚ 1).val * (1 - X) = 1 := by
  ext k
  rw [mul_sub, mul_one, map_sub, mul_comm _ X]
  have hX : (X : PowerSeries ℚ) = X ^ 1 := (pow_one X).symm
  cases k with
  | zero =>
    rw [coeff_zero_X_mul, sub_zero, coeff_invOneSubPow_eq 1 0 zero_lt_one]
    simp
  | succ m =>
    rw [hX, coeff_X_pow_mul', coeff_invOneSubPow_eq 1 (m + 1) zero_lt_one]
    simp [coeff_invOneSubPow_eq 1 m zero_lt_one]

lemma mobius_mul_one_sub_X : mobius * (1 - X) = X := by
  rw [mobius, mul_assoc, invOneSubPow_one_mul_one_sub_X, mul_one]

lemma coeff_mobius_pow (r j : ℕ) (hr : 0 < r) :
    coeff j (mobius ^ r) = if r ≤ j then ((j - 1).choose (r - 1) : ℚ) else 0 := by
  rw [mobius, mul_pow, invOneSubPow_one_pow, coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_invOneSubPow_eq r (j - r) hr]
    congr 2
    omega
  · rfl

lemma projection_transform {n d : ℕ} (f : Profile n) (g : Profile (n + d)) :
    projection (transform d f) g =
      (∑ p : Nat.Partition n, f p * ∑ a : Alloc p d,
        weight p a * g (shape p a) * density (shape p a)) / hall g g := by
  unfold projection hall transform density
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : (∑ q : Nat.Partition (n + d),
      f p * (if shape p a = q then weight p a else 0) * g q *
        (2 ^ q.parts.card * z (n + d) q.parts)) =
      ∑ q : Nat.Partition (n + d),
        if q = shape p a then
          f p * (weight p a * g q * (2 ^ q.parts.card * z (n + d) q.parts))
        else 0 := by
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : q = shape p a
    · simp [hq, mul_assoc]
    · have hq' : shape p a ≠ q := fun h => hq h.symm
      simp [hq, hq']
  rw [h1, Finset.sum_ite_eq']
  simp [mul_assoc]

lemma prod_invOneSubPow {ι : Type*} (s : Finset ι) (g : ι → ℕ) :
    (∏ i ∈ s, (invOneSubPow ℚ (g i)).val) = (invOneSubPow ℚ (∑ i ∈ s, g i)).val := by
  induction s using Finset.cons_induction with
  | empty => simp [invOneSubPow_zero]
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons, ih, invOneSubPow_add, Units.val_mul]

lemma sum_weight {n d : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    ∑ a : Alloc p d, weight p a = ((n + d - 1).choose (n - 1) : ℚ) := by
  have h1 : (∑ a : Alloc p d, weight p a) =
      ∑ a ∈ allocations p d, ∏ i : Idx p, ((part p i - 1 + a i).choose (part p i - 1) : ℚ) := by
    rw [← Finset.sum_coe_sort (allocations p d)]
    rfl
  rw [h1]
  have h2 : (∑ a ∈ allocations p d,
      ∏ i : Idx p, ((part p i - 1 + a i).choose (part p i - 1) : ℚ)) =
      ∑ a ∈ (univ : Finset (Idx p)).finsuppAntidiag d,
        ∏ i ∈ univ, coeff (a i) (invOneSubPow ℚ (part p i)).val := by
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    have hpi : 0 < part p i := p.parts_pos (Multiset.mem_toList.mp (List.get_mem ..))
    rw [coeff_invOneSubPow_eq (part p i) (a i) hpi]
  rw [h2, ← coeff_prod, prod_invOneSubPow]
  have hsum : ∑ i : Idx p, part p i = n := by
    rw [← List.sum_ofFn]
    change (List.ofFn p.parts.toList.get).sum = n
    rw [List.ofFn_get, ← Multiset.sum_coe, Multiset.coe_toList, p.parts_sum]
  rw [hsum, coeff_invOneSubPow_eq n d hn]
  congr 2
  omega

lemma shape_parts_card {n d : ℕ} (p : Nat.Partition n) (a : Alloc p d) :
    (shape p a).parts.card = p.parts.card := by
  simp [shape]

lemma factor_pos (r a : ℕ) (hr : 0 < r) : (0 : ℚ) < factor r a := by
  unfold factor
  positivity

lemma z_pos (N : ℕ) (s : Multiset ℕ) : (0 : ℚ) < z N s := by
  unfold z
  exact Finset.prod_pos fun r hr => factor_pos r (s.count r) (Finset.mem_Icc.mp hr).1

lemma density_pos {n : ℕ} (p : Nat.Partition n) : (0 : ℚ) < density p := by
  unfold density
  have hz := z_pos n p.parts
  positivity

def F (c : ℚ) (n : ℕ) : ℚ :=
  ∑ p : Nat.Partition n, c ^ p.parts.card / z n p.parts

lemma F_zero (c : ℚ) : F c 0 = 1 := by
  unfold F
  have hunique : (univ : Finset (Nat.Partition 0)) = {⟨0, by simp, by simp⟩} := by
    ext p
    simp only [mem_univ, mem_singleton, true_iff]
    exact Nat.Partition.ext (Multiset.eq_zero_iff_forall_notMem.mpr fun x hx => by
      have hxpos : 0 < x := p.parts_pos hx
      have hxle : x ≤ p.parts.sum := Multiset.le_sum_of_mem hx
      rw [p.parts_sum] at hxle
      omega)
  rw [hunique, Finset.sum_singleton]
  simp [z]

lemma multiset_sum_eq_sum_count (s : Multiset ℕ) (N : ℕ)
    (hs : ∀ x ∈ s, x ∈ Icc 1 N) :
    s.sum = ∑ r ∈ Icc 1 N, r * s.count r := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha : a ∈ Icc 1 N := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ x ∈ s, x ∈ Icc 1 N := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.sum_cons, ih hs']
    have hcount : ∀ r ∈ Icc 1 N, r * (a ::ₘ s).count r =
        r * s.count r + if r = a then a else 0 := by
      intro r _
      rw [Multiset.count_cons]
      by_cases hr : r = a
      · subst hr; simp [mul_add]
      · simp [hr, Ne.symm hr]
    rw [Finset.sum_congr rfl hcount, Finset.sum_add_distrib, Finset.sum_ite_eq' _ a]
    simp [ha, add_comm]

lemma z_eq_z_of_le {m N : ℕ} (hm : m ≤ N) (p : Nat.Partition m) :
    z N p.parts = z m p.parts := by
  unfold z
  symm
  refine Finset.prod_subset (Finset.Icc_subset_Icc_right hm) fun r hr1 hr2 => ?_
  simp only [Finset.mem_Icc] at hr1 hr2
  have hrm : m < r := by omega
  have hrnot : r ∉ p.parts := fun h => by
    have hle : r ≤ p.parts.sum := Multiset.le_sum_of_mem h
    rw [p.parts_sum] at hle
    omega
  rw [Multiset.count_eq_zero.mpr hrnot]
  simp [factor]

lemma z_cons {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) (s : Multiset ℕ) :
    z n (r ::ₘ s) = ((r : ℚ) * ((s.count r + 1 : ℕ) : ℚ)) * z n s := by
  unfold z
  have hr : r ∈ Icc 1 n := Finset.mem_Icc.mpr ⟨hr1, hrn⟩
  rw [← Finset.mul_prod_erase (Icc 1 n) (fun x => factor x ((r ::ₘ s).count x)) hr]
  rw [← Finset.mul_prod_erase (Icc 1 n) (fun x => factor x (s.count x)) hr]
  have hprod : (∏ x ∈ (Icc 1 n).erase r, factor x ((r ::ₘ s).count x)) =
      ∏ x ∈ (Icc 1 n).erase r, factor x (s.count x) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    have hxr : x ≠ r := (Finset.mem_erase.mp hx).1
    rw [Multiset.count_cons_of_ne hxr]
  rw [hprod, Multiset.count_cons_self]
  have hfac : factor r (s.count r + 1) =
      ((r : ℚ) * ((s.count r + 1 : ℕ) : ℚ)) * factor r (s.count r) := by
    unfold factor
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    ring
  rw [hfac, mul_assoc]

lemma nat_mul_F (c : ℚ) (n : ℕ) (hn : 0 < n) :
    (n : ℚ) * F c n = c * ∑ j ∈ range n, F c j := by
  unfold F
  rw [Finset.mul_sum]
  have h1 : (∑ p : Nat.Partition n, (n : ℚ) * (c ^ p.parts.card / z n p.parts)) =
      ∑ p : Nat.Partition n,
        ∑ r ∈ Icc 1 n, ((r : ℚ) * (p.parts.count r : ℚ)) * (c ^ p.parts.card / z n p.parts) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    have hs : ∀ x ∈ p.parts, x ∈ Icc 1 n := fun x hx =>
      Finset.mem_Icc.mpr ⟨p.parts_pos hx, p.parts_sum ▸ Multiset.le_sum_of_mem hx⟩
    have hn_sum := multiset_sum_eq_sum_count p.parts n hs
    rw [p.parts_sum] at hn_sum
    have hcast := congr_arg (Nat.cast (R := ℚ)) hn_sum
    simpa using hcast
  rw [h1, Finset.sum_comm]
  have h2 : (∑ r ∈ Icc 1 n, ∑ p : Nat.Partition n,
      ((r : ℚ) * (p.parts.count r : ℚ)) * (c ^ p.parts.card / z n p.parts)) =
      ∑ r ∈ Icc 1 n, c * F c (n - r) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.mp hr
    rw [F, Finset.mul_sum]
    have hfilt : (∑ p : Nat.Partition n,
        ((r : ℚ) * (p.parts.count r : ℚ)) * (c ^ p.parts.card / z n p.parts)) =
        ∑ p ∈ (univ : Finset (Nat.Partition n)).filter (fun p => r ∈ p.parts),
          ((r : ℚ) * (p.parts.count r : ℚ)) * (c ^ p.parts.card / z n p.parts) := by
      symm
      refine Finset.sum_filter_of_ne fun p _ hne => ?_
      by_contra hnot
      apply hne
      rw [Multiset.count_eq_zero.mpr hnot]
      simp
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun q _ =>
        { parts := r ::ₘ q.parts
          parts_pos := fun {x} hx => by
            rcases Multiset.mem_cons.mp hx with rfl | hx
            · exact hr1
            · exact q.parts_pos hx
          parts_sum := by
            rw [Multiset.sum_cons, q.parts_sum]
            omega })
      (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Multiset.mem_cons_self r q.parts⟩)
      (fun q₁ _ q₂ _ heq => by
        have hp : r ::ₘ q₁.parts = r ::ₘ q₂.parts := congr_arg Nat.Partition.parts heq
        exact Nat.Partition.ext (by simpa using hp))
      (fun p hp => by
        have hrp : r ∈ p.parts := (Finset.mem_filter.mp hp).2
        refine ⟨
          { parts := p.parts.erase r
            parts_pos := fun {x} hx => p.parts_pos (Multiset.mem_of_mem_erase hx)
            parts_sum := by
              have hadd := Multiset.sum_cons r (p.parts.erase r)
              rw [Multiset.cons_erase hrp, p.parts_sum] at hadd
              omega },
          Finset.mem_univ _, ?_⟩
        exact Nat.Partition.ext (Multiset.cons_erase hrp))
      (fun q _ => by
        simp only [Multiset.card_cons, pow_succ']
        rw [z_cons hr1 hrn q.parts, Multiset.count_cons_self]
        rw [z_eq_z_of_le (Nat.sub_le n r) q]
        have hzpos : z (n - r) q.parts ≠ 0 := (z_pos (n - r) q.parts).ne'
        have hrpos : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hcpos : ((q.parts.count r + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hzpos, hrpos, hcpos])
  rw [h2, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun r _ => n - r)
    (fun r hr => by
      obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.mp hr
      exact Finset.mem_range.mpr (by omega))
    (fun r₁ hr₁ r₂ hr₂ heq => by
      obtain ⟨_, hr1n⟩ := Finset.mem_Icc.mp hr₁
      obtain ⟨_, hr2n⟩ := Finset.mem_Icc.mp hr₂
      omega)
    (fun j hj => by
      have hjn := Finset.mem_range.mp hj
      refine ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun _ _ => rfl)

lemma F_two (n : ℕ) : F 2 n = (n + 1 : ℚ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [F_zero]
    | succ m =>
      have hmul := nat_mul_F 2 (m + 1) (Nat.succ_pos m)
      have hsum : ∑ j ∈ range (m + 1), F 2 j = ∑ j ∈ range (m + 1), ((j + 1 : ℕ) : ℚ) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simpa using ih j (Finset.mem_range.mp hj)
      rw [hsum] at hmul
      have htri : 2 * ∑ j ∈ range (m + 1), ((j + 1 : ℕ) : ℚ) =
          ((m + 1 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ) := by
        clear hmul ih hsum
        induction m with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ, mul_add, ihk]
          push_cast
          ring
      rw [htri] at hmul
      have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hres := mul_left_cancel₀ hm1 hmul
      push_cast at hres ⊢
      linarith

lemma rowScale_succ (n : ℕ) :
    rowScale (n + 1) = 2 * ((n + 1 : ℕ) : ℚ) * rowScale n := by
  unfold rowScale
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  ring

lemma rowScale_mul_F_half (n : ℕ) :
    rowScale n * F (1 / 2) n = (Nat.doubleFactorial (2 * n - 1) : ℚ) := by
  cases n with
  | zero =>
    simp [rowScale, F_zero]
  | succ m =>
    induction m with
    | zero =>
      have h1 := nat_mul_F (1 / 2) 1 Nat.one_pos
      simp [F_zero] at h1
      norm_num [rowScale] at h1 ⊢
      linarith
    | succ k ih =>
      have hk2 : 0 < k + 2 := Nat.succ_pos (k + 1)
      have h1 := nat_mul_F (1 / 2) (k + 2) hk2
      have h2 := nat_mul_F (1 / 2) (k + 1) (Nat.succ_pos k)
      rw [Finset.sum_range_succ, mul_add, ← h2] at h1
      have hstep : ((k + 2 : ℕ) : ℚ) * F (1 / 2) (k + 2) =
          (((2 * k + 3 : ℕ) : ℚ) / 2) * F (1 / 2) (k + 1) := by
        rw [h1]
        push_cast
        ring
      have hlhs : rowScale (k + 2) * F (1 / 2) (k + 2) =
          2 * rowScale (k + 1) * (((k + 2 : ℕ) : ℚ) * F (1 / 2) (k + 2)) := by
        rw [rowScale_succ (k + 1)]
        ring
      rw [hlhs, hstep]
      have hmid : 2 * rowScale (k + 1) * ((((2 * k + 3 : ℕ) : ℚ) / 2) * F (1 / 2) (k + 1)) =
          ((2 * k + 3 : ℕ) : ℚ) * (rowScale (k + 1) * F (1 / 2) (k + 1)) := by ring
      rw [hmid, ih]
      have hdf : Nat.doubleFactorial (2 * (k + 2) - 1) =
          (2 * k + 3) * Nat.doubleFactorial (2 * (k + 1) - 1) := by
        have heq1 : 2 * (k + 2) - 1 = (2 * k + 1) + 2 := by omega
        have heq2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [heq1, heq2, Nat.doubleFactorial_add_two]
      rw [hdf]
      push_cast
      ring

lemma F_eq_inv_density (m : ℕ) :
    (∑ p : Nat.Partition m, 1 / density p) = F (1 / 2) m := by
  unfold F density
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [one_div_pow, div_div]

lemma hall_row (m : ℕ) :
    hall (row m) (row m) = rowScale m ^ 2 * F (1 / 2) m := by
  unfold hall row
  rw [← F_eq_inv_density m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hd : (2 ^ p.parts.card * z m p.parts : ℚ) ≠ 0 := by
    have hz := z_pos m p.parts
    positivity
  change (rowScale m / density p) * (rowScale m / density p) * density p =
    rowScale m ^ 2 * (1 / density p)
  field_simp [hd]

lemma hall_col (m : ℕ) :
    hall (col m) (col m) = (m.factorial : ℚ) ^ 2 * F 2 m := by
  unfold hall col F
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hz : z m p.parts ≠ 0 := (z_pos m p.parts).ne'
  have hsq : ((-1 : ℚ) ^ (m + p.parts.card)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    simp
  calc
    (-1 : ℚ) ^ (m + p.parts.card) * (m.factorial : ℚ) / z m p.parts *
        ((-1 : ℚ) ^ (m + p.parts.card) * (m.factorial : ℚ) / z m p.parts) *
        (2 ^ p.parts.card * z m p.parts)
      = ((-1 : ℚ) ^ (m + p.parts.card)) ^ 2 * (m.factorial : ℚ) ^ 2 *
          (2 ^ p.parts.card / z m p.parts) := by field_simp [hz]
    _ = (m.factorial : ℚ) ^ 2 * (2 ^ p.parts.card / z m p.parts) := by rw [hsq, one_mul]

lemma rowScale_pos (m : ℕ) : (0 : ℚ) < rowScale m := by
  unfold rowScale
  positivity

lemma projection_row (n d : ℕ) (hn : 0 < n) :
    projection (transform d (row n)) (row (n + d)) =
      ((n + d - 1).choose (n - 1) : ℚ) * Nat.doubleFactorial (2 * n - 1) /
        Nat.doubleFactorial (2 * (n + d) - 1) := by
  rw [projection_transform]
  have hnum : (∑ p : Nat.Partition n, row n p * ∑ a : Alloc p d,
      weight p a * row (n + d) (shape p a) * density (shape p a)) =
      ((n + d - 1).choose (n - 1) : ℚ) * rowScale n * rowScale (n + d) * F (1 / 2) n := by
    have hinner : ∀ p : Nat.Partition n,
        (∑ a : Alloc p d, weight p a * row (n + d) (shape p a) * density (shape p a)) =
          ((n + d - 1).choose (n - 1) : ℚ) * rowScale (n + d) := by
      intro p
      have hterm : ∀ a : Alloc p d,
          weight p a * row (n + d) (shape p a) * density (shape p a) =
            weight p a * rowScale (n + d) := by
        intro a
        unfold row
        have hd : density (shape p a) ≠ 0 := (density_pos (shape p a)).ne'
        change weight p a * (rowScale (n + d) / density (shape p a)) * density (shape p a) =
          weight p a * rowScale (n + d)
        rw [mul_assoc, div_mul_cancel₀ _ hd]
      simp_rw [hterm, ← Finset.sum_mul, sum_weight hn p]
    simp_rw [hinner]
    have hrow : ∀ p : Nat.Partition n,
        row n p * (((n + d - 1).choose (n - 1) : ℚ) * rowScale (n + d)) =
          ((n + d - 1).choose (n - 1) : ℚ) * rowScale n * rowScale (n + d) *
            (1 / density p) := by
      intro p
      unfold row
      change rowScale n / density p * (((n + d - 1).choose (n - 1) : ℚ) * rowScale (n + d)) = _
      ring
    simp_rw [hrow, ← Finset.mul_sum, F_eq_inv_density n]
  rw [hnum, hall_row (n + d)]
  have hrs_nd : rowScale (n + d) ≠ 0 := (rowScale_pos (n + d)).ne'
  have hF_nd : F (1 / 2) (n + d) ≠ 0 := by
    intro h0
    have heq := rowScale_mul_F_half (n + d)
    rw [h0, mul_zero] at heq
    have hpos : (0 : ℚ) < (Nat.doubleFactorial (2 * (n + d) - 1) : ℚ) := by
      exact_mod_cast Nat.doubleFactorial_pos (2 * (n + d) - 1)
    linarith
  have hdiv : ((n + d - 1).choose (n - 1) : ℚ) * rowScale n * rowScale (n + d) * F (1 / 2) n /
      (rowScale (n + d) ^ 2 * F (1 / 2) (n + d)) =
      ((n + d - 1).choose (n - 1) : ℚ) * (rowScale n * F (1 / 2) n) /
        (rowScale (n + d) * F (1 / 2) (n + d)) := by
    field_simp [hrs_nd, hF_nd]
  rw [hdiv, rowScale_mul_F_half n, rowScale_mul_F_half (n + d)]

lemma projection_col (n d : ℕ) (hn : 0 < n) :
    projection (transform d (col n)) (col (n + d)) =
      (-1 : ℚ) ^ (n + (n + d)) * ((n + d - 1).choose (n - 1) : ℚ) * (n + 1).factorial /
        (n + d + 1).factorial := by
  rw [projection_transform]
  have hnum : (∑ p : Nat.Partition n, col n p * ∑ a : Alloc p d,
      weight p a * col (n + d) (shape p a) * density (shape p a)) =
      (-1 : ℚ) ^ (n + (n + d)) * (n.factorial : ℚ) * ((n + d).factorial : ℚ) *
        ((n + d - 1).choose (n - 1) : ℚ) * F 2 n := by
    have hinner : ∀ p : Nat.Partition n,
        (∑ a : Alloc p d, weight p a * col (n + d) (shape p a) * density (shape p a)) =
          ((n + d - 1).choose (n - 1) : ℚ) *
            ((-1 : ℚ) ^ (n + d + p.parts.card) * ((n + d).factorial : ℚ) * 2 ^ p.parts.card) := by
      intro p
      have hterm : ∀ a : Alloc p d,
          weight p a * col (n + d) (shape p a) * density (shape p a) =
            weight p a *
              ((-1 : ℚ) ^ (n + d + p.parts.card) * ((n + d).factorial : ℚ) * 2 ^ p.parts.card) := by
        intro a
        unfold col density
        have hz : z (n + d) (shape p a).parts ≠ 0 := (z_pos (n + d) (shape p a).parts).ne'
        rw [shape_parts_card p a]
        field_simp [hz]
      simp_rw [hterm, ← Finset.sum_mul, sum_weight hn p]
    simp_rw [hinner]
    have hcol : ∀ p : Nat.Partition n,
        col n p * (((n + d - 1).choose (n - 1) : ℚ) *
          ((-1 : ℚ) ^ (n + d + p.parts.card) * ((n + d).factorial : ℚ) * 2 ^ p.parts.card)) =
          (-1 : ℚ) ^ (n + (n + d)) * (n.factorial : ℚ) * ((n + d).factorial : ℚ) *
            ((n + d - 1).choose (n - 1) : ℚ) * (2 ^ p.parts.card / z n p.parts) := by
      intro p
      unfold col
      have hpow : (-1 : ℚ) ^ (n + p.parts.card) * (-1 : ℚ) ^ (n + d + p.parts.card) =
          (-1 : ℚ) ^ (n + (n + d)) := by
        rw [← pow_add]
        have heq : n + p.parts.card + (n + d + p.parts.card) =
            n + (n + d) + 2 * p.parts.card := by omega
        rw [heq, pow_add, pow_mul]
        simp
      calc
        (-1 : ℚ) ^ (n + p.parts.card) * (n.factorial : ℚ) / z n p.parts *
            (((n + d - 1).choose (n - 1) : ℚ) *
              ((-1 : ℚ) ^ (n + d + p.parts.card) * ((n + d).factorial : ℚ) * 2 ^ p.parts.card))
          = ((-1 : ℚ) ^ (n + p.parts.card) * (-1 : ℚ) ^ (n + d + p.parts.card)) *
              (n.factorial : ℚ) * ((n + d).factorial : ℚ) * ((n + d - 1).choose (n - 1) : ℚ) *
              (2 ^ p.parts.card / z n p.parts) := by ring
        _ = _ := by rw [hpow]
    simp_rw [hcol, ← Finset.mul_sum]
    rfl
  rw [hnum, hall_col (n + d), F_two n, F_two (n + d)]
  have hfac_nd : ((n + d).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + d))
  have hnd1 : ((n + d + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + d))
  rw [Nat.factorial_succ n, Nat.factorial_succ (n + d)]
  push_cast
  field_simp [hfac_nd, hnd1]

end
end OMA.P_mo_393308

theorem OMA.solution : type_of% @OMA.S_mo_393308.main := by
  refine ⟨OMA.P_mo_393308.mobius_mul_one_sub_X,
    OMA.P_mo_393308.coeff_mobius_pow,
    fun n d f g => OMA.P_mo_393308.projection_transform f g,
    fun n d hn => OMA.P_mo_393308.projection_row n d hn,
    fun n d hn => OMA.P_mo_393308.projection_col n d hn⟩
