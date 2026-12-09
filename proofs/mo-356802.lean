import OMAStatements.S_mo_356802
import Mathlib

/-!
# Proof that `F(x) ≤ 1` does not imply `|x| ⪆ N` (`mo-356802`)

For each `k ≥ 4`, place `N = m^2 = k^8` distinct points on an `m × m` grid
(`m = k^4`) with spacing `1 / k`. Every point has norm squared at most `2 k^6`,
so `confNorm x ≤ √2 k^7`, while each point's pairwise inverse-square sum splits
over Chebyshev shells `1 ≤ d < m` of size at most `12 d`, giving `F x ≤ 12 / k^2 ≤ 1`.
Choosing `k` large enough that `√2 < c k` and `N₀ ≤ k^8` contradicts `c N ≤ confNorm x`.
-/

namespace OMA.P_mo_356802

open OMA.S_mo_356802

private noncomputable def pt (k a b : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun t : Fin 2 =>
    if t = 0 then (a : ℝ) / (k : ℝ) else (b : ℝ) / (k : ℝ)

private noncomputable def gridConf (k : ℕ) : Fin (k ^ 4 * k ^ 4) → EuclideanSpace ℝ (Fin 2) :=
  fun i => pt k (i.val / k ^ 4) (i.val % k ^ 4)

private lemma pt_apply_zero (k a b : ℕ) : pt k a b 0 = (a : ℝ) / (k : ℝ) := rfl

private lemma pt_apply_one (k a b : ℕ) : pt k a b 1 = (b : ℝ) / (k : ℝ) := by
  simp [pt]

private lemma gridConf_injective {k : ℕ} (hk : 0 < k) : Function.Injective (gridConf k) := by
  intro i j hij
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hij
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hij
  dsimp [gridConf] at h0 h1
  rw [pt_apply_zero, pt_apply_zero] at h0
  rw [pt_apply_one, pt_apply_one] at h1
  have hdiv_r : ((i.val / k ^ 4 : ℕ) : ℝ) = ((j.val / k ^ 4 : ℕ) : ℝ) := by
    field_simp [hkpos.ne'] at h0
    exact h0
  have hmod_r : ((i.val % k ^ 4 : ℕ) : ℝ) = ((j.val % k ^ 4 : ℕ) : ℝ) := by
    field_simp [hkpos.ne'] at h1
    exact h1
  have hdiv : i.val / k ^ 4 = j.val / k ^ 4 := by exact_mod_cast hdiv_r
  have hmod : i.val % k ^ 4 = j.val % k ^ 4 := by exact_mod_cast hmod_r
  apply Fin.ext
  calc
    i.val = k ^ 4 * (i.val / k ^ 4) + i.val % k ^ 4 := (Nat.div_add_mod i.val (k ^ 4)).symm
    _ = k ^ 4 * (j.val / k ^ 4) + j.val % k ^ 4 := by rw [hdiv, hmod]
    _ = j.val := Nat.div_add_mod j.val (k ^ 4)

private lemma norm_sq_pt (k a b : ℕ) :
    ‖pt k a b‖ ^ 2 = ((a : ℝ) / (k : ℝ)) ^ 2 + ((b : ℝ) / (k : ℝ)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, pt_apply_zero, pt_apply_one]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_pt_sub (k a b a' b' : ℕ) :
    ‖pt k a b - pt k a' b'‖ ^ 2 =
      (((a : ℝ) - (a' : ℝ)) / (k : ℝ)) ^ 2 + (((b : ℝ) - (b' : ℝ)) / (k : ℝ)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h0 : (pt k a b - pt k a' b') 0 = ((a : ℝ) - (a' : ℝ)) / (k : ℝ) := by
    change pt k a b 0 - pt k a' b' 0 = _
    rw [pt_apply_zero, pt_apply_zero, sub_div]
  have h1 : (pt k a b - pt k a' b') 1 = ((b : ℝ) - (b' : ℝ)) / (k : ℝ) := by
    change pt k a b 1 - pt k a' b' 1 = _
    rw [pt_apply_one, pt_apply_one, sub_div]
  rw [h0, h1]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma confNorm_gridConf_le {k : ℕ} (hk : 1 ≤ k) :
    confNorm (gridConf k) ≤ Real.sqrt 2 * (k : ℝ) ^ 7 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hmpos : 0 < k ^ 4 := by positivity
  have hpt : ∀ i : Fin (k ^ 4 * k ^ 4), ‖gridConf k i‖ ^ 2 ≤ 2 * (k : ℝ) ^ 6 := by
    intro i
    dsimp [gridConf]
    rw [norm_sq_pt]
    have ha_nat : i.val / k ^ 4 < k ^ 4 := Nat.div_lt_of_lt_mul i.isLt
    have hb_nat : i.val % k ^ 4 < k ^ 4 := Nat.mod_lt _ hmpos
    have ha : ((i.val / k ^ 4 : ℕ) : ℝ) ≤ (k : ℝ) ^ 4 := by exact_mod_cast ha_nat.le
    have hb : ((i.val % k ^ 4 : ℕ) : ℝ) ≤ (k : ℝ) ^ 4 := by exact_mod_cast hb_nat.le
    have ha1 : ((i.val / k ^ 4 : ℕ) : ℝ) / (k : ℝ) ≤ (k : ℝ) ^ 3 := by
      rw [div_le_iff₀ hkpos]
      calc
        ((i.val / k ^ 4 : ℕ) : ℝ) ≤ (k : ℝ) ^ 4 := ha
        _ = (k : ℝ) ^ 3 * (k : ℝ) := by ring
    have hb1 : ((i.val % k ^ 4 : ℕ) : ℝ) / (k : ℝ) ≤ (k : ℝ) ^ 3 := by
      rw [div_le_iff₀ hkpos]
      calc
        ((i.val % k ^ 4 : ℕ) : ℝ) ≤ (k : ℝ) ^ 4 := hb
        _ = (k : ℝ) ^ 3 * (k : ℝ) := by ring
    have hsq1 : (((i.val / k ^ 4 : ℕ) : ℝ) / (k : ℝ)) ^ 2 ≤ ((k : ℝ) ^ 3) ^ 2 := by
      nlinarith [div_nonneg (Nat.cast_nonneg (i.val / k ^ 4)) hkpos.le]
    have hsq2 : (((i.val % k ^ 4 : ℕ) : ℝ) / (k : ℝ)) ^ 2 ≤ ((k : ℝ) ^ 3) ^ 2 := by
      nlinarith [div_nonneg (Nat.cast_nonneg (i.val % k ^ 4)) hkpos.le]
    nlinarith
  have hsum : ∑ i : Fin (k ^ 4 * k ^ 4), ‖gridConf k i‖ ^ 2 ≤
      (k : ℝ) ^ 8 * (2 * (k : ℝ) ^ 6) := by
    calc
      ∑ i : Fin (k ^ 4 * k ^ 4), ‖gridConf k i‖ ^ 2
          ≤ ∑ _i : Fin (k ^ 4 * k ^ 4), (2 * (k : ℝ) ^ 6) :=
        Finset.sum_le_sum (fun i _ => hpt i)
      _ = ((k ^ 4 * k ^ 4 : ℕ) : ℝ) * (2 * (k : ℝ) ^ 6) := by
        simp [Finset.sum_const]
      _ = (k : ℝ) ^ 8 * (2 * (k : ℝ) ^ 6) := by
        push_cast
        ring
  dsimp [confNorm]
  calc
    Real.sqrt (∑ i, ‖gridConf k i‖ ^ 2)
        ≤ Real.sqrt ((k : ℝ) ^ 8 * (2 * (k : ℝ) ^ 6)) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (2 * ((k : ℝ) ^ 7) ^ 2) := by ring_nf
    _ = Real.sqrt 2 * Real.sqrt (((k : ℝ) ^ 7) ^ 2) := Real.sqrt_mul (by norm_num) _
    _ = Real.sqrt 2 * (k : ℝ) ^ 7 := by
      rw [Real.sqrt_sq (by positivity)]

private def box (m : ℕ) (i : Fin (m * m)) (d : ℕ) : Finset (Fin (m * m)) :=
  Finset.univ.filter fun j =>
    (Int.natAbs ((j.val / m : ℤ) - (i.val / m : ℤ)) = d ∧
      Int.natAbs ((j.val % m : ℤ) - (i.val % m : ℤ)) ≤ d) ∨
    (Int.natAbs ((j.val % m : ℤ) - (i.val % m : ℤ)) = d ∧
      Int.natAbs ((j.val / m : ℤ) - (i.val / m : ℤ)) ≤ d)

private lemma box_card_le (m : ℕ) (_hm : 0 < m) (i : Fin (m * m)) (d : ℕ) (hd : 1 ≤ d) :
    (box m i d).card ≤ 12 * d := by
  let a : ℤ := (i.val / m : ℤ)
  let b : ℤ := (i.val % m : ℤ)
  let dz : ℤ := (d : ℤ)
  let T1 : Finset (ℤ × ℤ) :=
    ({a - dz, a + dz} : Finset ℤ) ×ˢ Finset.Icc (b - dz) (b + dz)
  let T2 : Finset (ℤ × ℤ) :=
    Finset.Icc (a - dz) (a + dz) ×ˢ ({b - dz, b + dz} : Finset ℤ)
  let f : Fin (m * m) → ℤ × ℤ := fun j => ((j.val / m : ℤ), (j.val % m : ℤ))
  have hinj : Set.InjOn f (box m i d : Set (Fin (m * m))) := by
    intro u _ v _ huv
    have h1 : (u.val / m : ℤ) = (v.val / m : ℤ) := congr_arg Prod.fst huv
    have h2 : (u.val % m : ℤ) = (v.val % m : ℤ) := congr_arg Prod.snd huv
    have hd_nat : u.val / m = v.val / m := by exact_mod_cast h1
    have hm_nat : u.val % m = v.val % m := by exact_mod_cast h2
    apply Fin.ext
    calc
      u.val = m * (u.val / m) + u.val % m := (Nat.div_add_mod u.val m).symm
      _ = m * (v.val / m) + v.val % m := by rw [hd_nat, hm_nat]
      _ = v.val := Nat.div_add_mod v.val m
  have hmaps : ∀ j ∈ box m i d, f j ∈ T1 ∪ T2 := by
    intro j hj
    rw [Finset.mem_union]
    simp only [box, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have habs : ∀ x y : ℤ, Int.natAbs (x - y) = d → x = y - dz ∨ x = y + dz := by
      intro x y h
      rcases Int.natAbs_eq_iff.mp h with hxy | hxy <;> dsimp [dz] <;> omega
    have hle : ∀ x y : ℤ, Int.natAbs (x - y) ≤ d → y - dz ≤ x ∧ x ≤ y + dz := by
      intro x y h
      rcases Int.natAbs_eq (x - y) with hxy | hxy <;> dsimp [dz] <;> omega
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      simp only [T1, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Icc, f]
      exact ⟨habs _ a h1, hle _ b h2⟩
    · right
      simp only [T2, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Icc, f]
      exact ⟨hle _ a h2, habs _ b h1⟩
  have hcard1 : (box m i d).card ≤ (T1 ∪ T2).card :=
    Finset.card_le_card_of_injOn f hmaps hinj
  have hT1 : T1.card ≤ 2 * (2 * d + 1) := by
    dsimp [T1]
    rw [Finset.card_product]
    have c1 : ({a - dz, a + dz} : Finset ℤ).card ≤ 2 := Finset.card_le_two
    have c2 : (Finset.Icc (b - dz) (b + dz)).card ≤ 2 * d + 1 := by
      rw [Int.card_Icc]
      omega
    exact Nat.mul_le_mul c1 c2
  have hT2 : T2.card ≤ (2 * d + 1) * 2 := by
    dsimp [T2]
    rw [Finset.card_product]
    have c1 : (Finset.Icc (a - dz) (a + dz)).card ≤ 2 * d + 1 := by
      rw [Int.card_Icc]
      omega
    have c2 : ({b - dz, b + dz} : Finset ℤ).card ≤ 2 := Finset.card_le_two
    exact Nat.mul_le_mul c1 c2
  calc
    (box m i d).card ≤ (T1 ∪ T2).card := hcard1
    _ ≤ T1.card + T2.card := Finset.card_union_le T1 T2
    _ ≤ 2 * (2 * d + 1) + (2 * d + 1) * 2 := Nat.add_le_add hT1 hT2
    _ ≤ 12 * d := by omega

private lemma F_gridConf_le {k : ℕ} (hk : 4 ≤ k) : F (gridConf k) ≤ 1 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  let m : ℕ := k ^ 4
  have hmpos : 0 < m := by positivity
  have hinner : ∀ i : Fin (m * m),
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (‖gridConf k i - gridConf k j‖ ^ 2)⁻¹ ≤
        12 * (k : ℝ) ^ 6 := by
    intro i
    have hsub : Finset.univ.filter (fun j : Fin (m * m) => j ≠ i) ⊆
        (Finset.Ico 1 m).biUnion (box m i) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      let da := Int.natAbs ((j.val / m : ℤ) - (i.val / m : ℤ))
      let db := Int.natAbs ((j.val % m : ℤ) - (i.val % m : ℤ))
      let d := max da db
      have hd_pos : 1 ≤ d := by
        by_contra h0
        have hda0 : da = 0 := by omega
        have hdb0 : db = 0 := by omega
        have hdiv : j.val / m = i.val / m := by
          have : (j.val / m : ℤ) = (i.val / m : ℤ) := by omega
          exact_mod_cast this
        have hmod : j.val % m = i.val % m := by
          have : (j.val % m : ℤ) = (i.val % m : ℤ) := by omega
          exact_mod_cast this
        apply hj
        apply Fin.ext
        calc
          j.val = m * (j.val / m) + j.val % m := (Nat.div_add_mod j.val m).symm
          _ = m * (i.val / m) + i.val % m := by rw [hdiv, hmod]
          _ = i.val := Nat.div_add_mod i.val m
      have hi_div : i.val / m < m := Nat.div_lt_of_lt_mul i.isLt
      have hj_div : j.val / m < m := Nat.div_lt_of_lt_mul j.isLt
      have hi_mod : i.val % m < m := Nat.mod_lt _ hmpos
      have hj_mod : j.val % m < m := Nat.mod_lt _ hmpos
      have hda_lt : da < m := by
        have hnat : ∀ u v : ℕ, u < m → v < m → Int.natAbs ((u : ℤ) - (v : ℤ)) < m := by
          intro u v hu hv
          omega
        exact hnat (j.val / m) (i.val / m) hj_div hi_div
      have hdb_lt : db < m := by
        have hnat : ∀ u v : ℕ, u < m → v < m → Int.natAbs ((u : ℤ) - (v : ℤ)) < m := by
          intro u v hu hv
          omega
        exact hnat (j.val % m) (i.val % m) hj_mod hi_mod
      have hd_lt : d < m := max_lt hda_lt hdb_lt
      rw [Finset.mem_biUnion]
      refine ⟨d, Finset.mem_Ico.2 ⟨hd_pos, hd_lt⟩, ?_⟩
      simp only [box, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases le_total da db with h | h
      · right
        exact ⟨by dsimp [d]; omega, by dsimp [d]; omega⟩
      · left
        exact ⟨by dsimp [d]; omega, by dsimp [d]; omega⟩
    have hterm : ∀ d ∈ Finset.Ico 1 m, ∀ j ∈ box m i d,
        (‖gridConf k i - gridConf k j‖ ^ 2)⁻¹ ≤ (k : ℝ) ^ 2 / (d : ℝ) ^ 2 := by
      intro d hd j hj
      have hd_pos : (0 : ℝ) < (d : ℝ) := by
        have : 1 ≤ d := (Finset.mem_Ico.1 hd).1
        exact_mod_cast this
      dsimp [gridConf]
      rw [norm_sq_pt_sub]
      simp only [box, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hdiff_ge : (d : ℝ) ^ 2 / (k : ℝ) ^ 2 ≤
          (((i.val / m : ℕ) : ℝ) - ((j.val / m : ℕ) : ℝ)) ^ 2 / (k : ℝ) ^ 2 +
            (((i.val % m : ℕ) : ℝ) - ((j.val % m : ℕ) : ℝ)) ^ 2 / (k : ℝ) ^ 2 := by
        have hdiv_case :
            Int.natAbs ((j.val / m : ℤ) - (i.val / m : ℤ)) = d →
              (d : ℝ) ^ 2 ≤ (((i.val / m : ℕ) : ℝ) - ((j.val / m : ℕ) : ℝ)) ^ 2 := by
          intro hda
          have hz : ((j.val / m : ℤ) - (i.val / m : ℤ)) = (d : ℤ) ∨
              ((j.val / m : ℤ) - (i.val / m : ℤ)) = -(d : ℤ) := by omega
          rcases hz with hz | hz
          · have hr : ((j.val / m : ℕ) : ℝ) - ((i.val / m : ℕ) : ℝ) = (d : ℝ) := by
              exact_mod_cast hz
            nlinarith
          · have hr : ((j.val / m : ℕ) : ℝ) - ((i.val / m : ℕ) : ℝ) = -(d : ℝ) := by
              exact_mod_cast hz
            nlinarith
        have hmod_case :
            Int.natAbs ((j.val % m : ℤ) - (i.val % m : ℤ)) = d →
              (d : ℝ) ^ 2 ≤ (((i.val % m : ℕ) : ℝ) - ((j.val % m : ℕ) : ℝ)) ^ 2 := by
          intro hdb
          have hz : ((j.val % m : ℤ) - (i.val % m : ℤ)) = (d : ℤ) ∨
              ((j.val % m : ℤ) - (i.val % m : ℤ)) = -(d : ℤ) := by omega
          rcases hz with hz | hz
          · have hr : ((j.val % m : ℕ) : ℝ) - ((i.val % m : ℕ) : ℝ) = (d : ℝ) := by
              exact_mod_cast hz
            nlinarith
          · have hr : ((j.val % m : ℕ) : ℝ) - ((i.val % m : ℕ) : ℝ) = -(d : ℝ) := by
              exact_mod_cast hz
            nlinarith
        rcases hj with ⟨hda, _⟩ | ⟨hdb, _⟩
        · have h1 := div_le_div_of_nonneg_right (hdiv_case hda) (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2)
          have h2 : (0 : ℝ) ≤ (((i.val % m : ℕ) : ℝ) - ((j.val % m : ℕ) : ℝ)) ^ 2 / (k : ℝ) ^ 2 := by
            positivity
          linarith
        · have h1 := div_le_div_of_nonneg_right (hmod_case hdb) (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2)
          have h2 : (0 : ℝ) ≤ (((i.val / m : ℕ) : ℝ) - ((j.val / m : ℕ) : ℝ)) ^ 2 / (k : ℝ) ^ 2 := by
            positivity
          linarith
      have hlhs : 0 < (d : ℝ) ^ 2 / (k : ℝ) ^ 2 := by positivity
      have hrhs :
          ((((i.val / m : ℕ) : ℝ) - ((j.val / m : ℕ) : ℝ)) / (k : ℝ)) ^ 2 +
            ((((i.val % m : ℕ) : ℝ) - ((j.val % m : ℕ) : ℝ)) / (k : ℝ)) ^ 2 =
          (((i.val / m : ℕ) : ℝ) - ((j.val / m : ℕ) : ℝ)) ^ 2 / (k : ℝ) ^ 2 +
            (((i.val % m : ℕ) : ℝ) - ((j.val % m : ℕ) : ℝ)) ^ 2 / (k : ℝ) ^ 2 := by
        ring
      rw [hrhs]
      have hinv := inv_anti₀ hlhs hdiff_ge
      rwa [inv_div] at hinv
    have hlayer : ∀ d ∈ Finset.Ico 1 m,
        ∑ j ∈ box m i d, (‖gridConf k i - gridConf k j‖ ^ 2)⁻¹ ≤ 12 * (k : ℝ) ^ 2 := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Ico.1 hd).1
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have h1 : ∑ j ∈ box m i d, (‖gridConf k i - gridConf k j‖ ^ 2)⁻¹ ≤
          ((box m i d).card : ℝ) * ((k : ℝ) ^ 2 / (d : ℝ) ^ 2) := by
        calc
          ∑ j ∈ box m i d, (‖gridConf k i - gridConf k j‖ ^ 2)⁻¹
              ≤ ∑ _j ∈ box m i d, ((k : ℝ) ^ 2 / (d : ℝ) ^ 2) :=
            Finset.sum_le_sum (fun j hj => hterm d hd j hj)
          _ = ((box m i d).card : ℝ) * ((k : ℝ) ^ 2 / (d : ℝ) ^ 2) := by
            simp [Finset.sum_const]
      have hcard : ((box m i d).card : ℝ) ≤ 12 * (d : ℝ) := by
        exact_mod_cast box_card_le m hmpos i d hd1
      calc
        ∑ j ∈ box m i d, (‖gridConf k i - gridConf k j‖ ^ 2)⁻¹
            ≤ ((box m i d).card : ℝ) * ((k : ℝ) ^ 2 / (d : ℝ) ^ 2) := h1
        _ ≤ (12 * (d : ℝ)) * ((k : ℝ) ^ 2 / (d : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 12 * (k : ℝ) ^ 2 / (d : ℝ) := by field_simp [hd_pos.ne']
        _ ≤ 12 * (k : ℝ) ^ 2 := by
          exact div_le_self (by positivity) hd_ge1
    have hbiUnion_le :
        ∀ (S : Finset ℕ),
          ∑ j ∈ S.biUnion (box m i), (‖gridConf k i - gridConf k j‖ ^ 2)⁻¹ ≤
            ∑ d ∈ S, ∑ j ∈ box m i d, (‖gridConf k i - gridConf k j‖ ^ 2)⁻¹ := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hu := Finset.sum_union_inter (s₁ := box m i a) (s₂ := s.biUnion (box m i))
          (f := fun j => (‖gridConf k i - gridConf k j‖ ^ 2)⁻¹)
        have hinter : 0 ≤ ∑ j ∈ box m i a ∩ s.biUnion (box m i),
            (‖gridConf k i - gridConf k j‖ ^ 2)⁻¹ :=
          Finset.sum_nonneg (fun _ _ => by positivity)
        linarith
    calc
      ∑ j ∈ Finset.univ.filter (fun j : Fin (m * m) => j ≠ i),
          (‖gridConf k i - gridConf k j‖ ^ 2)⁻¹
          ≤ ∑ j ∈ (Finset.Ico 1 m).biUnion (box m i),
              (‖gridConf k i - gridConf k j‖ ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ d ∈ Finset.Ico 1 m, ∑ j ∈ box m i d,
              (‖gridConf k i - gridConf k j‖ ^ 2)⁻¹ := hbiUnion_le (Finset.Ico 1 m)
      _ ≤ ∑ _d ∈ Finset.Ico 1 m, (12 * (k : ℝ) ^ 2) :=
        Finset.sum_le_sum (fun d hd => hlayer d hd)
      _ = ((Finset.Ico 1 m).card : ℝ) * (12 * (k : ℝ) ^ 2) := by
        simp [Finset.sum_const]
      _ ≤ (m : ℝ) * (12 * (k : ℝ) ^ 2) := by
        have hc : ((Finset.Ico 1 m).card : ℝ) ≤ (m : ℝ) := by
          rw [Nat.card_Ico]
          exact_mod_cast Nat.sub_le m 1
        exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 12 * (k : ℝ) ^ 6 := by
        dsimp [m]
        push_cast
        ring
  dsimp [F]
  have houter : ∑ i : Fin (m * m),
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (‖gridConf k i - gridConf k j‖ ^ 2)⁻¹ ≤
      (k : ℝ) ^ 8 * (12 * (k : ℝ) ^ 6) := by
    calc
      ∑ i : Fin (m * m), _ ≤ ∑ _i : Fin (m * m), (12 * (k : ℝ) ^ 6) :=
        Finset.sum_le_sum (fun i _ => hinner i)
      _ = ((m * m : ℕ) : ℝ) * (12 * (k : ℝ) ^ 6) := by simp [Finset.sum_const]
      _ = (k : ℝ) ^ 8 * (12 * (k : ℝ) ^ 6) := by
        dsimp [m]
        push_cast
        ring
  have hN : ((m * m : ℕ) : ℝ) ^ 2 = (k : ℝ) ^ 16 := by
    dsimp [m]
    push_cast
    ring
  rw [hN]
  calc
    1 / (k : ℝ) ^ 16 * _ ≤ 1 / (k : ℝ) ^ 16 * ((k : ℝ) ^ 8 * (12 * (k : ℝ) ^ 6)) :=
      mul_le_mul_of_nonneg_left houter (by positivity)
    _ = 12 / (k : ℝ) ^ 2 := by field_simp [hkpos.ne']
    _ ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hk_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith

private lemma solve_main :
    ¬ ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x : Fin N → EuclideanSpace ℝ (Fin 2),
        Function.Injective x → F x ≤ 1 → c * N ≤ confNorm x := by
  rintro ⟨c, hcpos, N₀, h⟩
  let k : ℕ := max 4 (max N₀ (Nat.ceil (Real.sqrt 2 / c) + 1))
  have hk4 : 4 ≤ k := le_max_left _ _
  have hk1 : 1 ≤ k := by omega
  have hkN0 : N₀ ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hk_pow4 : k ≤ k ^ 4 := by
    calc
      k = 1 * k := (one_mul k).symm
      _ ≤ k ^ 3 * k := Nat.mul_le_mul_right k (Nat.one_le_pow 3 k (by omega))
      _ = k ^ 4 := by ring
  have hk_pow8 : k ≤ k ^ 4 * k ^ 4 :=
    le_trans hk_pow4 (Nat.le_mul_of_pos_right (k ^ 4) (by positivity))
  have hN_ge : N₀ ≤ k ^ 4 * k ^ 4 := le_trans hkN0 hk_pow8
  have hbound := h (k ^ 4 * k ^ 4) hN_ge (gridConf k)
    (gridConf_injective (by omega)) (F_gridConf_le hk4)
  have hnorm := confNorm_gridConf_le hk1
  have hle : c * ((k ^ 4 * k ^ 4 : ℕ) : ℝ) ≤ Real.sqrt 2 * (k : ℝ) ^ 7 :=
    le_trans hbound hnorm
  have hcast : ((k ^ 4 * k ^ 4 : ℕ) : ℝ) = (k : ℝ) ^ 8 := by
    push_cast
    ring
  rw [hcast] at hle
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hck : Real.sqrt 2 < c * (k : ℝ) := by
    have h1 : Real.sqrt 2 / c ≤ (Nat.ceil (Real.sqrt 2 / c) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.sqrt 2 / c) + 1 : ℕ) ≤ k :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have h3 : ((Nat.ceil (Real.sqrt 2 / c) + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2
    push_cast at h3
    have h4 : Real.sqrt 2 / c < (k : ℝ) := by linarith
    calc
      Real.sqrt 2 = c * (Real.sqrt 2 / c) := by field_simp [hcpos.ne']
      _ < c * (k : ℝ) := mul_lt_mul_of_pos_left h4 hcpos
  have hk7pos : (0 : ℝ) < (k : ℝ) ^ 7 := by positivity
  have hlt : Real.sqrt 2 * (k : ℝ) ^ 7 < c * (k : ℝ) ^ 8 := by
    calc
      Real.sqrt 2 * (k : ℝ) ^ 7 < (c * (k : ℝ)) * (k : ℝ) ^ 7 :=
        mul_lt_mul_of_pos_right hck hk7pos
      _ = c * (k : ℝ) ^ 8 := by ring
  linarith

end OMA.P_mo_356802

theorem OMA.solution : type_of% @OMA.S_mo_356802.main :=
  OMA.P_mo_356802.solve_main
