import OMAReductions.R_oeis_a402173_R1
import Mathlib

/-!
# Proof of `OMA.R_oeis_a402173_R1.H1`

We prove that the truncated singular series `partialConstant N` converges to a positive
real limit `C > 0`:
1. For every prime `q ≥ 7`, the four forbidden residues `{0, q - 2, (q - 1)/2, (q - 3)/2}` are
   distinct modulo `q`, so `forbiddenCount q = 4`.
2. For `q ≥ 7`, the local factor `f q = (1 - 4/q) / (1 - 1/q)^4` satisfies `0 < f q ≤ 1` and
   `1 - f q ≤ 8 / ((q - 2) * (q - 1)) = 8 * (1/(q - 2) - 1/(q - 1))`.
3. Hence `partialConstant` is antitone for `N ≥ 5`, and bounded below for `N ≥ 16` by
   `partialConstant 16 * (7 / 15) > 0` via the telescoping bound on `1 - ∏ (1 - a_q)`.
   `tendsto_atTop_ciInf` yields convergence to `C ≥ partialConstant 16 * (7 / 15) > 0`.
-/

namespace OMA.P_oeis_a402173_R1_H1

open OMA.S_oeis_a402173 Filter

private noncomputable def factor (q : ℕ) : ℝ :=
  (1 - (forbiddenCount q : ℝ) / q) / (1 - 1 / (q : ℝ)) ^ 4

private lemma forbiddenCount_two : forbiddenCount 2 = 1 := by decide
private lemma forbiddenCount_three : forbiddenCount 3 = 2 := by decide
private lemma forbiddenCount_five : forbiddenCount 5 = 4 := by decide

private lemma forbiddenCount_ge_seven {q : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q) :
    forbiddenCount q = 4 := by
  have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  let m := q / 2
  have hqm : q = 2 * m + 1 := by omega
  have hm3 : 3 ≤ m := by omega
  let S : Finset ℕ := {0, q - 2, m, m - 1}
  have hEq : (Finset.range q).filter (fun r =>
      r % q = 0 ∨ (r + 2) % q = 0 ∨ (2 * r + 1) % q = 0 ∨ (2 * r + 3) % q = 0) = S := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, S, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hrq, hcond⟩
      rcases hcond with h | h | h | h
      · left; exact Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h) hrq
      · right; left
        have hd : q ∣ r + 2 := Nat.dvd_of_mod_eq_zero h
        rcases hd with ⟨t, ht⟩
        have ht1 : t = 1 := by nlinarith
        rw [ht1, mul_one] at ht
        omega
      · right; right; left
        have hd : q ∣ 2 * r + 1 := Nat.dvd_of_mod_eq_zero h
        rcases hd with ⟨t, ht⟩
        have ht1 : t = 1 := by nlinarith
        rw [ht1, mul_one] at ht
        omega
      · right; right; right
        have hd : q ∣ 2 * r + 3 := Nat.dvd_of_mod_eq_zero h
        rcases hd with ⟨t, ht⟩
        have htpos : 1 ≤ t := by nlinarith
        have htle : t ≤ 2 := by nlinarith
        have ht1 : t = 1 := by
          rcases eq_or_lt_of_le htle with rfl | hlt
          · have h2q : 2 * r + 3 = 2 * q := by linarith
            omega
          · omega
        rw [ht1, mul_one] at ht
        omega
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨by omega, Or.inl (by simp)⟩
      · refine ⟨by omega, Or.inr (Or.inl ?_)⟩
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      · refine ⟨by omega, Or.inr (Or.inr (Or.inl ?_))⟩
        rw [← hqm, Nat.mod_self]
      · refine ⟨by omega, Or.inr (Or.inr (Or.inr ?_))⟩
        rw [show 2 * (m - 1) + 3 = q by omega, Nat.mod_self]
  rw [forbiddenCount, hEq]
  have h1 : (0 : ℕ) ∉ ({q - 2, m, m - 1} : Finset ℕ) := by simp; omega
  have h2 : q - 2 ∉ ({m, m - 1} : Finset ℕ) := by simp; omega
  have h3 : m ∉ ({m - 1} : Finset ℕ) := by simp; omega
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_singleton]

private lemma factor_pos_of_prime {q : ℕ} (hq : q.Prime) : 0 < factor q := by
  by_cases hq7 : 7 ≤ q
  · have hfc := forbiddenCount_ge_seven hq hq7
    have hqR : (7 : ℝ) ≤ q := by exact_mod_cast hq7
    unfold factor
    rw [hfc]
    have hnum : 0 < 1 - (4 : ℝ) / q := by
      rw [sub_pos, div_lt_one (by linarith)]
      linarith
    have hden : 0 < (1 - 1 / (q : ℝ)) ^ 4 := by
      have : 0 < 1 - 1 / (q : ℝ) := by
        rw [sub_pos, div_lt_one (by linarith)]
        linarith
      positivity
    exact div_pos hnum hden
  · have h2le := hq.two_le
    interval_cases q
    · norm_num [factor, forbiddenCount_two]
    · norm_num [factor, forbiddenCount_three]
    · exfalso; exact absurd hq (by decide)
    · norm_num [factor, forbiddenCount_five]
    · exfalso; exact absurd hq (by decide)

private lemma factor_le_one {q : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q) : factor q ≤ 1 := by
  have hfc := forbiddenCount_ge_seven hq hq7
  have hqR : (7 : ℝ) ≤ q := by exact_mod_cast hq7
  unfold factor
  rw [hfc]
  have hden : 0 < (1 - 1 / (q : ℝ)) ^ 4 := by
    have : 0 < 1 - 1 / (q : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    positivity
  rw [div_le_one hden]
  have hdiff : (1 - 1 / (q : ℝ)) ^ 4 - (1 - 4 / (q : ℝ)) =
      (6 * (q : ℝ) ^ 2 - 4 * q + 1) / (q : ℝ) ^ 4 := by
    have hq0 : (q : ℝ) ≠ 0 := by linarith
    field_simp [hq0]
    ring
  have hpos : 0 ≤ (6 * (q : ℝ) ^ 2 - 4 * q + 1) / (q : ℝ) ^ 4 := by
    refine div_nonneg ?_ (by positivity)
    nlinarith
  linarith

private lemma one_sub_factor_le {q : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q) :
    1 - factor q ≤ 8 * (1 / ((q : ℝ) - 2) - 1 / ((q : ℝ) - 1)) := by
  have hfc := forbiddenCount_ge_seven hq hq7
  have hqR : (7 : ℝ) ≤ q := by exact_mod_cast hq7
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  have hqm1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have hqm2 : (q : ℝ) - 2 ≠ 0 := by linarith
  unfold factor
  rw [hfc]
  have h1 : 1 - (1 - (4 : ℝ) / q) / (1 - 1 / (q : ℝ)) ^ 4 =
      (6 * (q : ℝ) ^ 2 - 4 * q + 1) / ((q : ℝ) - 1) ^ 4 := by
    field_simp [hq0, hqm1]
    ring
  have h2 : 8 * (1 / ((q : ℝ) - 2) - 1 / ((q : ℝ) - 1)) =
      8 / (((q : ℝ) - 2) * ((q : ℝ) - 1)) := by
    field_simp [hqm1, hqm2]
    ring
  rw [show ((4 : ℕ) : ℝ) = 4 by norm_num] at *
  rw [h1, h2]
  have h3 : (6 * (q : ℝ) ^ 2 - 4 * q + 1) / ((q : ℝ) - 1) ^ 4 ≤ 8 / ((q : ℝ) - 1) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpoly : 6 * (q : ℝ) ^ 2 - 4 * q + 1 ≤ 8 * ((q : ℝ) - 1) ^ 2 := by
      have : 2 * ((q : ℝ) - 3) ^ 2 - 11 ≥ 0 := by nlinarith
      linarith
    nlinarith [sq_nonneg ((q : ℝ) - 1)]
  have h4 : 8 / ((q : ℝ) - 1) ^ 2 ≤ 8 / (((q : ℝ) - 2) * ((q : ℝ) - 1)) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by nlinarith)
    nlinarith
  exact h3.trans h4

private lemma prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    have ih' := ih (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => ha1 i (Finset.mem_insert_of_mem hi))
    have hsum0 : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg fun i hi => ha0 i (Finset.mem_insert_of_mem hi)
    have hmul : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left ih' (by linarith)
    have hlin : 1 - (a x + ∑ i ∈ s, a i) ≤ (1 - a x) * (1 - ∑ i ∈ s, a i) := by
      nlinarith
    exact hlin.trans hmul

private lemma sum_telescope_eq (M : ℕ) (hM : 17 ≤ M) :
    ∑ k ∈ Finset.Icc 17 M, (8 : ℝ) * (1 / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1)) =
      8 / 15 - 8 / ((M : ℝ) - 1) := by
  induction M, hM using Nat.le_induction with
  | base =>
    have h17eq : Finset.Icc 17 17 = {17} := Finset.Icc_self 17
    norm_num [h17eq]
  | succ m hm ih_m =>
    rw [Finset.sum_Icc_succ_top (by omega), ih_m]
    have hm1 : (m : ℝ) - 1 ≠ 0 := by
      have : (17 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hm0 : (m : ℝ) ≠ 0 := by
      have : (17 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hs1 : (m : ℝ) + 1 - 2 = (m : ℝ) - 1 := by ring
    have hs2 : (m : ℝ) + 1 - 1 = (m : ℝ) := by ring
    rw [hs1, hs2]
    field_simp [hm0, hm1]
    ring

private lemma sum_telescope_bound (N : ℕ) :
    ∑ k ∈ Finset.Icc 17 N, (8 : ℝ) * (1 / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1)) ≤ 8 / 15 := by
  by_cases h17 : 17 ≤ N
  · rw [sum_telescope_eq N h17]
    have hN1 : 0 < (N : ℝ) - 1 := by
      have : (17 : ℝ) ≤ N := by exact_mod_cast h17
      linarith
    have hdiv_nonneg : 0 ≤ (8 : ℝ) / ((N : ℝ) - 1) := div_nonneg (by norm_num) hN1.le
    linarith
  · have hemp : Finset.Icc 17 N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    norm_num

private lemma partialConstant_succ {N : ℕ} (hN : 5 ≤ N) :
    partialConstant (N + 1) ≤ partialConstant N := by
  let S := (Finset.range (N + 1)).filter Nat.Prime
  have hS : (Finset.range (N + 2)).filter Nat.Prime =
      if (N + 1).Prime then insert (N + 1) S else S := by
    rw [Finset.range_add_one, Finset.filter_insert]
  have hpc_nonneg : 0 ≤ partialConstant N := by
    unfold partialConstant
    exact Finset.prod_nonneg fun q hq =>
      (factor_pos_of_prime (Finset.mem_filter.mp hq).2).le
  change partialConstant (N + 1) ≤ partialConstant N
  unfold partialConstant
  rw [hS]
  split_ifs with hp
  · have hnot : N + 1 ∉ S := by
      simp [S]
    rw [Finset.prod_insert hnot]
    have h7 : 7 ≤ N + 1 := by
      by_contra hlt
      have : N + 1 = 6 := by omega
      rw [this] at hp
      exact absurd hp (by decide)
    have hle1 : factor (N + 1) ≤ 1 := factor_le_one hp h7
    have hprod : 0 ≤ ∏ q ∈ S, factor q := hpc_nonneg
    calc factor (N + 1) * ∏ q ∈ S, factor q
        ≤ 1 * ∏ q ∈ S, factor q := mul_le_mul_of_nonneg_right hle1 hprod
      _ = ∏ q ∈ S, factor q := one_mul _
  · exact le_rfl

private lemma partialConstant_pos (N : ℕ) : 0 < partialConstant N := by
  unfold partialConstant
  exact Finset.prod_pos fun q hq => factor_pos_of_prime (Finset.mem_filter.mp hq).2

private lemma partialConstant_lower {N : ℕ} (hN : 16 ≤ N) :
    partialConstant 16 * (7 / 15) ≤ partialConstant N := by
  let S16 := (Finset.range 17).filter Nat.Prime
  let SN := (Finset.range (N + 1)).filter Nat.Prime
  let R := SN \ S16
  have hsub : S16 ⊆ SN := Finset.filter_subset_filter _ (Finset.range_mono (by omega))
  have hprod : partialConstant N = partialConstant 16 * ∏ q ∈ R, factor q := by
    unfold partialConstant
    change ∏ q ∈ SN, factor q = (∏ q ∈ S16, factor q) * ∏ q ∈ R, factor q
    rw [mul_comm]
    exact (Finset.prod_sdiff hsub).symm
  rw [hprod]
  refine mul_le_mul_of_nonneg_left ?_ (partialConstant_pos 16).le
  let a : ℕ → ℝ := fun q => 1 - factor q
  have hR_prop : ∀ q ∈ R, q.Prime ∧ 17 ≤ q ∧ q ≤ N := by
    intro q hq
    simp only [R, Finset.mem_sdiff, SN, S16, Finset.mem_filter, Finset.mem_range] at hq
    have hq_not : ¬ q < 17 := fun h => hq.2 ⟨h, hq.1.2⟩
    exact ⟨hq.1.2, by omega, by omega⟩
  have ha0 : ∀ q ∈ R, 0 ≤ a q := fun q hq => by
    have := factor_le_one (hR_prop q hq).1 (by have := (hR_prop q hq).2.1; omega)
    dsimp [a]; linarith
  have ha1 : ∀ q ∈ R, a q ≤ 1 := fun q hq => by
    have := factor_pos_of_prime (hR_prop q hq).1
    dsimp [a]; linarith
  have hprod_ge := prod_one_sub_ge_one_sub_sum R a ha0 ha1
  have hfeq : (∏ q ∈ R, (1 - a q)) = ∏ q ∈ R, factor q := by
    refine Finset.prod_congr rfl fun q _ => by dsimp [a]; ring
  rw [hfeq] at hprod_ge
  have hsum_le : ∑ q ∈ R, a q ≤ 8 / 15 := by
    have hle1 : ∑ q ∈ R, a q ≤
        ∑ q ∈ R, (8 : ℝ) * (1 / ((q : ℝ) - 2) - 1 / ((q : ℝ) - 1)) := by
      refine Finset.sum_le_sum fun q hq => ?_
      exact one_sub_factor_le (hR_prop q hq).1 (by have := (hR_prop q hq).2.1; omega)
    have hRsub : R ⊆ Finset.Icc 17 N := by
      intro q hq
      have hp := hR_prop q hq
      exact Finset.mem_Icc.mpr hp.2
    have hle2 : ∑ q ∈ R, (8 : ℝ) * (1 / ((q : ℝ) - 2) - 1 / ((q : ℝ) - 1)) ≤
        ∑ q ∈ Finset.Icc 17 N, (8 : ℝ) * (1 / ((q : ℝ) - 2) - 1 / ((q : ℝ) - 1)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hRsub fun q hq _ => ?_
      have hq17 : (17 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
      have h1 : 1 / ((q : ℝ) - 1) ≤ 1 / ((q : ℝ) - 2) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      linarith
    exact hle1.trans (hle2.trans (sum_telescope_bound N))
  linarith

theorem main_proof : OMA.R_oeis_a402173_R1.H1 := by
  let f : ℕ → ℝ := fun m => partialConstant (m + 5)
  have hf_anti : Antitone f := by
    refine antitone_nat_of_succ_le fun m => ?_
    exact partialConstant_succ (by omega)
  let c : ℝ := partialConstant 16 * (7 / 15)
  have hc_pos : 0 < c := mul_pos (partialConstant_pos 16) (by norm_num)
  have hf_bdd : BddBelow (Set.range f) := by
    refine ⟨c, ?_⟩
    rintro _ ⟨m, rfl⟩
    by_cases hm : 16 ≤ m + 5
    · exact partialConstant_lower hm
    · have hmle : m + 5 ≤ 16 := by omega
      have h16 : f 11 ≤ f m := hf_anti (by omega)
      have hf11 : f 11 = partialConstant 16 := rfl
      have h16_ge : c ≤ partialConstant 16 := by
        dsimp [c]
        have hpos := partialConstant_pos 16
        linarith
      linarith
  have htend : Tendsto f atTop (nhds (⨅ m, f m)) := tendsto_atTop_ciInf hf_anti hf_bdd
  have htend' : Tendsto partialConstant atTop (nhds (⨅ m, f m)) :=
    (tendsto_add_atTop_iff_nat 5).mp htend
  have hC_pos : 0 < ⨅ m, f m := by
    have hle : c ≤ ⨅ m, f m := le_ciInf fun m => by
      by_cases hm : 16 ≤ m + 5
      · exact partialConstant_lower hm
      · have h16 : f 11 ≤ f m := hf_anti (by omega)
        have h16_ge : c ≤ partialConstant 16 := by
          dsimp [c]
          have hpos := partialConstant_pos 16
          linarith
        exact h16_ge.trans (by simpa [f] using h16)
    linarith
  exact ⟨⨅ m, f m, hC_pos, htend'⟩

end OMA.P_oeis_a402173_R1_H1

theorem OMA.solution : OMA.R_oeis_a402173_R1.H1 :=
  OMA.P_oeis_a402173_R1_H1.main_proof
