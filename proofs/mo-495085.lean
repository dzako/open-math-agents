import OMAStatements.S_mo_495085
import Mathlib

namespace OMA.S_mo_495085

open Filter
open scoped Topology

private lemma mass_cons (x : ℝ) (xs : List ℝ) : mass (x :: xs) = x ^ 2 + mass xs := by
  simp [mass]

private lemma mass_nonneg : ∀ v : List ℝ, 0 ≤ mass v
  | [] => by simp [mass]
  | x :: xs => by
    rw [mass_cons]
    linarith [sq_nonneg x, mass_nonneg xs]

private lemma mass_append (u w : List ℝ) : mass (u ++ w) = mass u + mass w := by
  simp [mass, List.map_append, List.sum_append]

private lemma getLastD_sq_le_mass : ∀ v : List ℝ, (v.getLastD 0) ^ 2 ≤ mass v
  | [] => by simp [mass]
  | [x] => by simp [mass]
  | x :: y :: xs => by
    have ih := getLastD_sq_le_mass (y :: xs)
    have hlast : (x :: y :: xs).getLastD 0 = (y :: xs).getLastD 0 := rfl
    rw [hlast, mass_cons]
    linarith [sq_nonneg x]

private lemma headD_sq_le_mass : ∀ v : List ℝ, (v.headD 0) ^ 2 ≤ mass v
  | [] => by simp [mass]
  | x :: xs => by
    rw [List.headD_cons, mass_cons]
    linarith [mass_nonneg xs]

private lemma energy_append (c : ℝ) :
    ∀ (k : ℕ) (u w : List ℝ), u ≠ [] →
      energy c k (u ++ w) =
        energy c k u + 2 * u.getLastD 0 * w.headD 0 + energy c (k + u.length) w
  | _, [], _, hu => absurd rfl hu
  | k, [x], w, _ => by
    simp [energy]
  | k, x :: y :: u, w, _ => by
    have ih := energy_append c (k + 1) (y :: u) w (List.cons_ne_nil _ _)
    have hcons : (x :: y :: u) ++ w = x :: ((y :: u) ++ w) := rfl
    have hhead : ((y :: u) ++ w).headD 0 = y := rfl
    have hlast : (x :: y :: u).getLastD 0 = (y :: u).getLastD 0 := rfl
    have hlen : k + (x :: y :: u).length = (k + 1) + (y :: u).length := by
      simp; omega
    rw [hcons, energy, hhead, ih, hlast, hlen]
    simp only [energy, List.headD_cons]
    ring

private lemma energy_nonneg_c_lower {c : ℝ} (hc : 0 ≤ c) :
    ∀ (k : ℕ) (v : List ℝ),
      ((k : ℝ) * c - 2) * mass v + (v.headD 0) ^ 2 ≤ energy c k v
  | _, [] => by simp [mass, energy]
  | k, x :: w => by
    have ih := energy_nonneg_c_lower hc (k + 1) w
    have hmw : 0 ≤ mass w := mass_nonneg w
    rw [mass_cons, List.headD_cons, energy]
    have hsq : 0 ≤ (x + w.headD 0) ^ 2 := sq_nonneg _
    have hcm : 0 ≤ c * mass w := mul_nonneg hc hmw
    push_cast at ih
    linarith

private lemma energy_nonpos_c_lower {c : ℝ} (hc : c ≤ 0) :
    ∀ (k : ℕ) (v : List ℝ),
      (((k + v.length : ℕ) : ℝ) * c - 2) * mass v + (v.headD 0) ^ 2 ≤ energy c k v
  | _, [] => by simp [mass, energy]
  | k, x :: w => by
    have ih := energy_nonpos_c_lower hc (k + 1) w
    have hlen : k + 1 + w.length = k + (x :: w).length := by simp; omega
    rw [hlen] at ih
    rw [mass_cons, List.headD_cons, energy]
    have hsq : 0 ≤ (x + w.headD 0) ^ 2 := sq_nonneg _
    have hkx : (k : ℝ) ≤ ((k + (x :: w).length : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right k (x :: w).length
    have hcx : ((k + (x :: w).length : ℕ) : ℝ) * c * x ^ 2 ≤ (k : ℝ) * c * x ^ 2 := by
      have : ((k + (x :: w).length : ℕ) : ℝ) * c ≤ (k : ℝ) * c :=
        mul_le_mul_of_nonpos_right hkx hc
      exact mul_le_mul_of_nonneg_right this (sq_nonneg x)
    linarith

private lemma rayleigh_bddBelow_nonneg {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    ∀ q ∈ RayleighValues c n, -2 ≤ q := by
  rintro q ⟨v, _, hmv, rfl⟩
  rw [le_div_iff₀ hmv]
  have h := energy_nonneg_c_lower hc 0 v
  simp only [Nat.cast_zero, zero_mul, zero_sub] at h
  linarith [sq_nonneg (v.headD 0)]

private lemma rayleigh_bddBelow_nonpos {c : ℝ} (hc : c ≤ 0) (n : ℕ) :
    ∀ q ∈ RayleighValues c n, ((n + 1 : ℕ) : ℝ) * c - 2 ≤ q := by
  rintro q ⟨v, hlen, hmv, rfl⟩
  rw [le_div_iff₀ hmv]
  have h := energy_nonpos_c_lower hc 0 v
  rw [zero_add, hlen] at h
  linarith [sq_nonneg (v.headD 0)]

private lemma energy_replicate_zero (c : ℝ) :
    ∀ (k m : ℕ), energy c k (List.replicate m 0) = 0
  | _, 0 => by simp [energy]
  | k, m + 1 => by
    simp only [List.replicate_succ, energy, sq, mul_zero, zero_mul, zero_add]
    exact energy_replicate_zero c (k + 1) m

private lemma mass_replicate_zero : ∀ m : ℕ, mass (List.replicate m 0) = 0
  | 0 => by simp [mass]
  | m + 1 => by rw [List.replicate_succ, mass_cons, mass_replicate_zero m]; ring

private lemma headD_replicate_zero : ∀ n : ℕ, (List.replicate n (0 : ℝ)).headD 0 = 0
  | 0 => rfl
  | _ + 1 => rfl

private lemma getLastD_replicate_zero : ∀ n : ℕ, (List.replicate n (0 : ℝ)).getLastD 0 = 0
  | 0 => rfl
  | 1 => rfl
  | n + 2 => getLastD_replicate_zero (n + 1)

private lemma zero_mem_rayleigh (c : ℝ) (n : ℕ) : 0 ∈ RayleighValues c n := by
  refine ⟨1 :: List.replicate n 0, by simp, ?_, ?_⟩
  · rw [mass_cons, mass_replicate_zero]; norm_num
  · rw [energy, headD_replicate_zero, energy_replicate_zero, mass_cons, mass_replicate_zero]
    norm_num

private lemma basis_mem_rayleigh (c : ℝ) (n : ℕ) : (n : ℝ) * c ∈ RayleighValues c n := by
  refine ⟨List.replicate n 0 ++ [1], by simp, ?_, ?_⟩
  · rw [mass_append, mass_replicate_zero]; simp [mass]
  · rw [mass_append, mass_replicate_zero]
    have hmass1 : mass [1] = 1 := by simp [mass]
    rw [hmass1, zero_add, div_one]
    cases n with
    | zero => simp [energy]
    | succ m =>
      rw [energy_append c 0 (List.replicate (m + 1) 0) [1] (by simp),
        energy_replicate_zero, List.length_replicate, zero_add, getLastD_replicate_zero]
      simp [energy]

private def altSign (s : ℝ) : ℕ → List ℝ
  | 0 => [s]
  | n + 1 => s :: altSign (-s) n

private lemma altSign_length (s : ℝ) : ∀ n : ℕ, (altSign s n).length = n + 1
  | 0 => rfl
  | n + 1 => by simp [altSign, altSign_length (-s) n]

private lemma altSign_headD (s : ℝ) : ∀ n : ℕ, (altSign s n).headD 0 = s
  | 0 => rfl
  | _ + 1 => rfl

private lemma mass_altSign : ∀ (n : ℕ) (s : ℝ), mass (altSign s n) = ((n + 1 : ℕ) : ℝ) * s ^ 2
  | 0, s => by simp [altSign, mass]
  | n + 1, s => by
    simp only [altSign, mass, List.map_cons, List.sum_cons]
    have ih := mass_altSign n (-s)
    unfold mass at ih
    rw [ih]
    push_cast
    ring

private lemma energy_zero_altSign :
    ∀ (n k : ℕ) (s : ℝ), energy 0 k (altSign s n) = -2 * (n : ℝ) * s ^ 2
  | 0, k, s => by simp [altSign, energy]
  | n + 1, k, s => by
    simp only [altSign, energy, altSign_headD, energy_zero_altSign n (k + 1) (-s)]
    push_cast
    ring

private lemma part_neg (c : ℝ) (hc : c < 0) : Tendsto (smallest c) atTop atBot := by
  rw [tendsto_atTop_atBot]
  intro M
  obtain ⟨N, hN⟩ := exists_nat_gt (M / c)
  refine ⟨N, fun n hn => ?_⟩
  have hle : smallest c n ≤ (n : ℝ) * c :=
    csInf_le ⟨((n + 1 : ℕ) : ℝ) * c - 2, rayleigh_bddBelow_nonpos (le_of_lt hc) n⟩
      (basis_mem_rayleigh c n)
  have hnc : (n : ℝ) * c ≤ M := by
    have hgt : M / c < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
    have := mul_lt_mul_of_neg_right hgt hc
    rw [div_mul_cancel₀ _ (ne_of_lt hc)] at this
    exact le_of_lt this
  exact le_trans hle hnc

private lemma part_zero : Tendsto (smallest 0) atTop (𝓝 (-2)) := by
  have hlo : ∀ n : ℕ, -2 ≤ smallest 0 n := fun n =>
    le_csInf ⟨0, zero_mem_rayleigh 0 n⟩ (rayleigh_bddBelow_nonneg le_rfl n)
  have hhi : ∀ n : ℕ, smallest 0 n ≤ -2 + 2 / ((n + 1 : ℕ) : ℝ) := by
    intro n
    have hmem : -2 * (n : ℝ) / ((n + 1 : ℕ) : ℝ) ∈ RayleighValues 0 n := by
      refine ⟨altSign 1 n, altSign_length 1 n, ?_, ?_⟩
      · rw [mass_altSign]; positivity
      · rw [energy_zero_altSign, mass_altSign]; ring
    have hle : smallest 0 n ≤ -2 * (n : ℝ) / ((n + 1 : ℕ) : ℝ) :=
      csInf_le ⟨-2, rayleigh_bddBelow_nonneg le_rfl n⟩ hmem
    have heq : -2 * (n : ℝ) / ((n + 1 : ℕ) : ℝ) = -2 + 2 / ((n + 1 : ℕ) : ℝ) := by
      have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    linarith
  have hlim_hi : Tendsto (fun n : ℕ => (-2 : ℝ) + 2 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (-2)) := by
    have h0 : Tendsto (fun n : ℕ => (2 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using tendsto_const_nhds.add h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_hi hlo hhi

private lemma rayleigh_subset_succ (c : ℝ) (n : ℕ) :
    RayleighValues c n ⊆ RayleighValues c (n + 1) := by
  rintro q ⟨v, hlen, hmv, rfl⟩
  refine ⟨v ++ [0], by simp [hlen], ?_, ?_⟩
  · rw [mass_append]
    have h0 : mass [0] = 0 := by simp [mass]
    linarith
  · have hv_ne : v ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    rw [energy_append c 0 v [0] hv_ne, mass_append]
    have h0 : mass [0] = 0 := by simp [mass]
    rw [h0]
    simp [energy]

private lemma smallest_antitone {c : ℝ} (hc : 0 ≤ c) : Antitone (smallest c) := by
  refine antitone_nat_of_succ_le fun n => ?_
  exact csInf_le_csInf ⟨-2, rayleigh_bddBelow_nonneg hc (n + 1)⟩
    ⟨0, zero_mem_rayleigh c n⟩ (rayleigh_subset_succ c n)

private lemma smallest_nonpos {c : ℝ} (hc : 0 ≤ c) (n : ℕ) : smallest c n ≤ 0 :=
  csInf_le ⟨-2, rayleigh_bddBelow_nonneg hc n⟩ (zero_mem_rayleigh c n)

private lemma mass_eq_zero_imp_all_zero :
    ∀ v : List ℝ, mass v = 0 → ∀ x ∈ v, x = 0
  | [], _, _, hx => nomatch hx
  | a :: xs, hm, x, hx => by
    rw [mass_cons] at hm
    have ha0 : a = 0 := by
      have : a ^ 2 = 0 := by linarith [sq_nonneg a, mass_nonneg xs]
      exact sq_eq_zero_iff.mp this
    have hxs : mass xs = 0 := by
      rw [ha0] at hm
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hm
      exact hm
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha0
    · exact mass_eq_zero_imp_all_zero xs hxs x hx'

private lemma energy_eq_zero_of_all_zero (c : ℝ) :
    ∀ (k : ℕ) (v : List ℝ), (∀ x ∈ v, x = 0) → energy c k v = 0
  | _, [], _ => rfl
  | k, a :: xs, hall => by
    have ha0 : a = 0 := hall a (List.mem_cons_self ..)
    have hxs : ∀ x ∈ xs, x = 0 := fun x hx => hall x (List.mem_cons_of_mem _ hx)
    simp only [energy, ha0, sq, mul_zero, zero_mul, zero_add]
    exact energy_eq_zero_of_all_zero c (k + 1) xs hxs

private lemma getLastD_eq_zero_of_all_zero :
    ∀ (v : List ℝ), (∀ x ∈ v, x = 0) → v.getLastD 0 = 0
  | [], _ => rfl
  | [a], hall => hall a (List.mem_cons_self ..)
  | _ :: b :: xs, hall =>
    getLastD_eq_zero_of_all_zero (b :: xs) (fun x hx => hall x (List.mem_cons_of_mem _ hx))

private lemma smallest_tail_bound {c : ℝ} (hc : 0 < c) {n m : ℕ} (hnm : n ≤ m)
    (hA : 2 < (n + 1 : ℝ) * c) :
    smallest c n - ((n + 1 : ℝ) * c - 2)⁻¹ ≤ smallest c m := by
  set A : ℝ := (n + 1 : ℝ) * c - 2
  have hApos : 0 < A := by linarith
  have hlam_le : smallest c n - A⁻¹ ≤ 0 := by
    have h0 := smallest_nonpos (le_of_lt hc) n
    have hinv : 0 < A⁻¹ := inv_pos.mpr hApos
    linarith
  refine le_csInf ⟨0, zero_mem_rayleigh c m⟩ ?_
  rintro q ⟨w, hlen, hmw, rfl⟩
  rw [le_div_iff₀ hmw]
  let u := w.take (n + 1)
  let tail := w.drop (n + 1)
  have hu_len : u.length = n + 1 := by
    dsimp only [u]
    rw [List.length_take, hlen]
    omega
  have hu_ne : u ≠ [] := by intro h; rw [h] at hu_len; simp at hu_len
  have hw_eq : w = u ++ tail := (List.take_append_drop (n + 1) w).symm
  have hmass_split : mass w = mass u + mass tail := by
    conv_lhs => rw [hw_eq]
    exact mass_append u tail
  have henergy_split : energy c 0 w =
      energy c 0 u + 2 * u.getLastD 0 * tail.headD 0 + energy c (n + 1) tail := by
    conv_lhs => rw [hw_eq]
    rw [energy_append c 0 u tail hu_ne, zero_add, hu_len]
  have htail_en : A * mass tail + (tail.headD 0) ^ 2 ≤ energy c (n + 1) tail := by
    have h := energy_nonneg_c_lower (le_of_lt hc) (n + 1) tail
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have htail_quad : A * (tail.headD 0) ^ 2 ≤ energy c (n + 1) tail := by
    have h1 : A * (tail.headD 0) ^ 2 ≤ A * mass tail :=
      mul_le_mul_of_nonneg_left (headD_sq_le_mass tail) (le_of_lt hApos)
    linarith [sq_nonneg (tail.headD 0)]
  have hcross : -A⁻¹ * (u.getLastD 0) ^ 2 ≤ 2 * u.getLastD 0 * tail.headD 0 + energy c (n + 1) tail := by
    have hsq : 0 ≤ A * (tail.headD 0 + u.getLastD 0 / A) ^ 2 :=
      mul_nonneg (le_of_lt hApos) (sq_nonneg _)
    have hexp : A * (tail.headD 0 + u.getLastD 0 / A) ^ 2 =
        A * (tail.headD 0) ^ 2 + 2 * u.getLastD 0 * tail.headD 0 + A⁻¹ * (u.getLastD 0) ^ 2 := by
      field_simp [ne_of_gt hApos]
      ring
    linarith
  have hcross_mass : -A⁻¹ * mass u ≤ 2 * u.getLastD 0 * tail.headD 0 + energy c (n + 1) tail := by
    have hle : A⁻¹ * (u.getLastD 0) ^ 2 ≤ A⁻¹ * mass u :=
      mul_le_mul_of_nonneg_left (getLastD_sq_le_mass u) (le_of_lt (inv_pos.mpr hApos))
    linarith
  have hu_en : smallest c n * mass u ≤ energy c 0 u := by
    rcases eq_or_lt_of_le (mass_nonneg u) with hu0 | hupos
    · have hall0 := mass_eq_zero_imp_all_zero u hu0.symm
      rw [← hu0, mul_zero, energy_eq_zero_of_all_zero c 0 u hall0]
    · have hmem : energy c 0 u / mass u ∈ RayleighValues c n := ⟨u, hu_len, hupos, rfl⟩
      have hle : smallest c n ≤ energy c 0 u / mass u :=
        csInf_le ⟨-2, rayleigh_bddBelow_nonneg (le_of_lt hc) n⟩ hmem
      exact (le_div_iff₀ hupos).mp hle
  have htail_neg : (smallest c n - A⁻¹) * mass tail ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hlam_le (mass_nonneg tail)
  rw [hmass_split, henergy_split]
  linarith

private lemma part_pos (c : ℝ) (hc : 0 < c) :
    ∃ L : ℝ, Tendsto (smallest c) atTop (𝓝 L) ∧
      ∀ n : ℕ, 2 < (n + 1 : ℝ) * c →
        smallest c n - ((n + 1 : ℝ) * c - 2)⁻¹ ≤ L ∧ L ≤ smallest c n := by
  let L : ℝ := ⨅ n : ℕ, smallest c n
  have hbdd : BddBelow (Set.range (smallest c)) := by
    refine ⟨-2, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact le_csInf ⟨0, zero_mem_rayleigh c n⟩ (rayleigh_bddBelow_nonneg (le_of_lt hc) n)
  have hlim : Tendsto (smallest c) atTop (𝓝 L) :=
    tendsto_atTop_ciInf (smallest_antitone (le_of_lt hc)) hbdd
  refine ⟨L, hlim, fun n hn => ⟨?_, ciInf_le hbdd n⟩⟩
  refine le_ciInf fun m => ?_
  by_cases hnm : n ≤ m
  · exact smallest_tail_bound hc hnm hn
  · push Not at hnm
    have hanti : smallest c n ≤ smallest c m := smallest_antitone (le_of_lt hc) (le_of_lt hnm)
    have hinv : 0 ≤ ((n + 1 : ℝ) * c - 2)⁻¹ := le_of_lt (inv_pos.mpr (by linarith))
    linarith

end OMA.S_mo_495085

theorem OMA.solution : type_of% @OMA.S_mo_495085.main :=
  ⟨OMA.S_mo_495085.part_neg, OMA.S_mo_495085.part_zero, OMA.S_mo_495085.part_pos⟩
