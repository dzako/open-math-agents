import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R2_H2_R2
import Mathlib

/-!
# Proof of `Erdos142.erdos_142.variants.lower.R30.H2.R2.H2.R2.H1`

For every `k ≥ 4` and `N ≥ 3`, we take a `k`-AP-free extremizer `B ⊆ Icc 1 N` of cardinality
`m = Erdos142.r k N ≥ 1`, shift it down by `1` to `B₀ ⊆ Finset.range N`, and greedily cover
`Finset.range N` by integer translates `B₀ + t` (`t ∈ Icc (-N) (N - 1)`). Each greedy translate
covers at least a `m / (2 * N)` fraction of the remaining uncovered points, so after
`q = ⌊2 * N * log N / m⌋ + 1` translates the uncovered remainder has size
`< N * exp(-log N) = 1`, hence is empty. Assigning each `u < N` to a covering translate yields a
`q`-coloring of `[0, N)` with no monochromatic `k`-term progression and
`q * (r k N / N) ≤ 2 * log N + 1 ≤ 8 * log N`.
-/

open Erdos142 Filter Finset Real
open scoped BigOperators Classical

private lemma exists_apFree_extremizer (k N : ℕ) :
    ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 N ∧ (B : Set ℕ).IsAPOfLengthFree k ∧
      B.card = Erdos142.r k N := by
  let S : Set ℕ :=
    {Finset.card B | (B : Finset ℕ) (_ : B ⊆ Finset.Icc 1 N) (_ : (B : Set ℕ).IsAPOfLengthFree k)}
  have hne : S.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, Finset.card_empty⟩
    intro t ht hap
    have hte : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    have hcard : ENat.card t = (k : ℕ∞) := hap.card
    have hzero : ENat.card t = 0 := by
      rw [hte]
      exact (ENat.card_eq_zero_iff_empty _).mpr (Set.isEmpty_coe_sort.mpr rfl)
    rw [hzero] at hcard
    rw [← hcard]
    exact zero_le
  have hbdd : BddAbove S := by
    refine ⟨(Finset.Icc 1 N).card, ?_⟩
    rintro m ⟨B, hB, -, rfl⟩
    exact Finset.card_le_card hB
  obtain ⟨B, hBsub, hBfree, hBcard⟩ := Nat.sSup_mem hne hbdd
  exact ⟨B, hBsub, hBfree, hBcard⟩

private lemma isAPOfLengthFree_iff_no_ap {S : Set ℕ} {k : ℕ} (hk : 2 ≤ k) :
    S.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  constructor
  · rintro hfree ⟨a, d, hd, hmem⟩
    let F : Finset ℕ := (Finset.range k).image (fun i => a + i * d)
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro i₁ i₂ heq
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel heq)
    have hcardF : F.card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hsub : (F : Set ℕ) ⊆ S := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact hmem i (Finset.mem_range.mp hi)
    have hap : (F : Set ℕ).IsAPOfLength (k : ℕ∞) := by
      refine ⟨a, d, ?_, ?_⟩
      · simp only [ENat.card_eq_coe_fintype_card, Finset.coe_sort_coe, Fintype.card_coe, hcardF]
      · ext x
        simp only [F, Finset.mem_coe, Finset.mem_image, Finset.mem_range, Set.mem_ofPred_eq,
          smul_eq_mul, Nat.cast_lt]
        exact ⟨fun ⟨n, hn, h⟩ => ⟨n, hn, h⟩, fun ⟨n, hn, h⟩ => ⟨n, hn, h⟩⟩
    have hle : (k : ℕ∞) ≤ 1 := hfree (F : Set ℕ) hsub hap
    have hle' : k ≤ 1 := by exact_mod_cast hle
    omega
  · intro hno t ht ⟨a, d, hcard, heq⟩
    by_contra hgt
    have hd0 : d ≠ 0 := by
      intro hd
      subst hd
      have hsub1 : t ⊆ {a} := by
        intro x hx
        rw [heq] at hx
        obtain ⟨n, -, rfl⟩ := hx
        simp
      have hle1 : ENat.card t ≤ ENat.card ({a} : Set ℕ) :=
        ENat.card_le_card_of_injective (Set.inclusion_injective hsub1)
      have hone : ENat.card ({a} : Set ℕ) = 1 := by
        rw [ENat.card_eq_coe_fintype_card]
        simp
      rw [hcard, hone] at hle1
      have : k ≤ 1 := by exact_mod_cast hle1
      omega
    apply hno
    refine ⟨a, d, Nat.pos_of_ne_zero hd0, fun i hi => ht ?_⟩
    rw [heq]
    exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩

private lemma greedy_translate_step {N : ℕ} (hN : 0 < N) {B₀ U : Finset ℕ}
    (hB₀ : B₀ ⊆ Finset.range N) (hU : U ⊆ Finset.range N) :
    ∃ t : ℤ,
      ((U.filter (fun (u : ℕ) => ¬ ∃ b ∈ B₀, (u : ℤ) = (b : ℤ) + t)).card : ℝ) ≤
        (U.card : ℝ) * (1 - (B₀.card : ℝ) / (2 * (N : ℝ))) := by
  let T : Finset ℤ := Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)
  have hTne : T.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hTcard : T.card = 2 * N := by
    simp only [T, Int.card_Icc]
    omega
  let cov : ℤ → Finset ℕ := fun t => U.filter (fun (u : ℕ) => ∃ b ∈ B₀, (u : ℤ) = (b : ℤ) + t)
  have hsum : ∑ t ∈ T, (cov t).card = U.card * B₀.card := by
    have h1 : ∑ t ∈ T, (cov t).card =
        ∑ t ∈ T, ∑ u ∈ U, if (∃ b ∈ B₀, (u : ℤ) = (b : ℤ) + t) then 1 else 0 :=
      Finset.sum_congr rfl fun t _ => by
        dsimp [cov]
        rw [Finset.card_filter]
    rw [h1, Finset.sum_comm]
    calc
      ∑ u ∈ U, ∑ t ∈ T, (if (∃ b ∈ B₀, (u : ℤ) = (b : ℤ) + t) then 1 else 0)
          = ∑ u ∈ U, (T.filter (fun t => ∃ b ∈ B₀, (u : ℤ) = (b : ℤ) + t)).card :=
            Finset.sum_congr rfl fun u _ => by rw [Finset.card_filter]
      _ = ∑ _u ∈ U, B₀.card := by
            refine Finset.sum_congr rfl fun u hu => ?_
            have huN : u < N := Finset.mem_range.mp (hU hu)
            have hfilt : T.filter (fun t => ∃ b ∈ B₀, (u : ℤ) = (b : ℤ) + t) =
                B₀.image (fun (b : ℕ) => (u : ℤ) - (b : ℤ)) := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_image, T, Finset.mem_Icc]
              constructor
              · rintro ⟨-, b, hb, heq⟩
                exact ⟨b, hb, by omega⟩
              · rintro ⟨b, hb, rfl⟩
                have hbN : b < N := Finset.mem_range.mp (hB₀ hb)
                exact ⟨⟨by omega, by omega⟩, b, hb, by omega⟩
            rw [hfilt, Finset.card_image_of_injective B₀ (fun (b₁ b₂ : ℕ) heq => by omega)]
      _ = U.card * B₀.card := by rw [Finset.sum_const, smul_eq_mul]
  obtain ⟨t, htT, hmax⟩ := Finset.exists_max_image T (fun t => (cov t).card) hTne
  refine ⟨t, ?_⟩
  have havg : U.card * B₀.card ≤ 2 * N * (cov t).card := by
    calc
      U.card * B₀.card = ∑ s ∈ T, (cov s).card := hsum.symm
      _ ≤ ∑ _s ∈ T, (cov t).card := Finset.sum_le_sum fun s hs => hmax s hs
      _ = T.card * (cov t).card := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * N * (cov t).card := by rw [hTcard]
  have hcompl : (U.filter (fun (u : ℕ) => ¬ ∃ b ∈ B₀, (u : ℤ) = (b : ℤ) + t)).card + (cov t).card =
      U.card := by
    dsimp [cov]
    rw [add_comm]
    exact U.card_filter_add_card_filter_not (fun (u : ℕ) => ∃ b ∈ B₀, (u : ℤ) = (b : ℤ) + t)
  have hNreal : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have havgR : (U.card : ℝ) * (B₀.card : ℝ) ≤ (2 * (N : ℝ)) * ((cov t).card : ℝ) := by
    exact_mod_cast havg
  have hcovR : (U.card : ℝ) * ((B₀.card : ℝ) / (2 * (N : ℝ))) ≤ ((cov t).card : ℝ) := by
    rw [show (U.card : ℝ) * ((B₀.card : ℝ) / (2 * (N : ℝ))) =
      ((U.card : ℝ) * (B₀.card : ℝ)) / (2 * (N : ℝ)) by ring, div_le_iff₀ hNreal]
    linarith
  have hcomplR : ((U.filter (fun (u : ℕ) => ¬ ∃ b ∈ B₀, (u : ℤ) = (b : ℤ) + t)).card : ℝ) +
      ((cov t).card : ℝ) = (U.card : ℝ) := by
    exact_mod_cast hcompl
  linarith

private lemma greedy_translate_iter {N : ℕ} (hN : 0 < N) {B₀ : Finset ℕ}
    (hB₀ : B₀ ⊆ Finset.range N) (hBcard : B₀.card ≤ N) (s : ℕ) :
    ∃ ts : Fin s → ℤ,
      (((Finset.range N).filter (fun (u : ℕ) => ∀ i : Fin s, ¬ ∃ b ∈ B₀, (u : ℤ) = (b : ℤ) + ts i)).card : ℝ) ≤
        (N : ℝ) * (1 - (B₀.card : ℝ) / (2 * (N : ℝ))) ^ s := by
  induction s with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp
  | succ s ih =>
    obtain ⟨ts, hts⟩ := ih
    set U : Finset ℕ :=
      (Finset.range N).filter (fun (u : ℕ) => ∀ i : Fin s, ¬ ∃ b ∈ B₀, (u : ℤ) = (b : ℤ) + ts i)
    obtain ⟨tnew, htnew⟩ := greedy_translate_step hN hB₀
      (Finset.filter_subset
        (fun (u : ℕ) => ∀ i : Fin s, ¬ ∃ b ∈ B₀, (u : ℤ) = (b : ℤ) + ts i)
        (Finset.range N))
    let ts' : Fin (s + 1) → ℤ := Fin.snoc ts tnew
    refine ⟨ts', ?_⟩
    have hfilt_eq :
        (Finset.range N).filter (fun (u : ℕ) => ∀ i : Fin (s + 1), ¬ ∃ b ∈ B₀, (u : ℤ) = (b : ℤ) + ts' i) =
          U.filter (fun (u : ℕ) => ¬ ∃ b ∈ B₀, (u : ℤ) = (b : ℤ) + tnew) := by
      ext u
      simp only [U, Finset.mem_filter, and_assoc]
      constructor
      · rintro ⟨hu, hall⟩
        refine ⟨hu, fun i => ?_, ?_⟩
        · simpa [ts', Fin.snoc_castSucc] using hall i.castSucc
        · simpa [ts', Fin.snoc_last] using hall (Fin.last s)
      · rintro ⟨hu, hprev, hlast⟩
        refine ⟨hu, fun i => ?_⟩
        refine Fin.lastCases ?_ ?_ i
        · simpa [ts', Fin.snoc_last] using hlast
        · intro j
          simpa [ts', Fin.snoc_castSucc] using hprev j
    have hfac_nonneg : 0 ≤ 1 - (B₀.card : ℝ) / (2 * (N : ℝ)) := by
      have hNpos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
      have hle : (B₀.card : ℝ) ≤ 2 * (N : ℝ) := by
        have : (B₀.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hBcard
        linarith
      rw [sub_nonneg, div_le_one hNpos]
      exact hle
    rw [hfilt_eq, pow_succ]
    calc
      ((U.filter (fun (u : ℕ) => ¬ ∃ b ∈ B₀, (u : ℤ) = (b : ℤ) + tnew)).card : ℝ)
          ≤ (U.card : ℝ) * (1 - (B₀.card : ℝ) / (2 * (N : ℝ))) := htnew
      _ ≤ ((N : ℝ) * (1 - (B₀.card : ℝ) / (2 * (N : ℝ))) ^ s) *
            (1 - (B₀.card : ℝ) / (2 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_right hts hfac_nonneg
      _ = (N : ℝ) * ((1 - (B₀.card : ℝ) / (2 * (N : ℝ))) ^ s *
            (1 - (B₀.card : ℝ) / (2 * (N : ℝ)))) := by ring

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R2_H2_R2.H1 := by
  intro k hk
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with N hN3
  have hN_pos : 0 < N := by omega
  have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hlog_gt_one : (1 : ℝ) < Real.log (N : ℝ) := by
    have he : Real.exp 1 < (N : ℝ) := by
      have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      linarith [Real.exp_one_lt_d9]
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (N : ℝ) := Real.log_lt_log (Real.exp_pos 1) he
  obtain ⟨B, hBsub, hBfree, hBcard⟩ := exists_apFree_extremizer k N
  have hB_pos : 1 ≤ B.card := by
    rw [hBcard]
    have hmem : 1 ∈ {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N)
        (_ : (S : Set ℕ).IsAPOfLengthFree k)} := by
      refine ⟨{1}, ?_, ?_, Finset.card_singleton 1⟩
      · intro x hx
        rw [Finset.mem_singleton.mp hx]
        exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      · rw [isAPOfLengthFree_iff_no_ap (by omega)]
        rintro ⟨a, d, hd, hmem⟩
        have h0 : a ∈ ({1} : Finset ℕ) := by simpa using hmem 0 (by omega)
        have h1 : a + d ∈ ({1} : Finset ℕ) := by simpa using hmem 1 (by omega)
        rw [Finset.mem_singleton] at h0 h1
        omega
    have hbdd : BddAbove {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N)
        (_ : (S : Set ℕ).IsAPOfLengthFree k)} := by
      refine ⟨(Finset.Icc 1 N).card, ?_⟩
      rintro m ⟨S, hS, -, rfl⟩
      exact Finset.card_le_card hS
    exact le_csSup hbdd hmem
  have hB_le_N : B.card ≤ N := by
    have hle := Finset.card_le_card hBsub
    rw [Nat.card_Icc] at hle
    omega
  let B₀ : Finset ℕ := B.image (· - 1)
  have hB₀_sub : B₀ ⊆ Finset.range N := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    have hbI := Finset.mem_Icc.mp (hBsub hb)
    exact Finset.mem_range.mpr (by omega)
  have hB₀_card : B₀.card = B.card := by
    apply Finset.card_image_of_injOn
    intro b₁ hb₁ b₂ hb₂ heq
    have h1 := (Finset.mem_Icc.mp (hBsub hb₁)).1
    have h2 := (Finset.mem_Icc.mp (hBsub hb₂)).1
    dsimp only at heq
    omega
  have hB₀_free : (B₀ : Set ℕ).IsAPOfLengthFree k := by
    rw [isAPOfLengthFree_iff_no_ap (by omega)] at hBfree ⊢
    rintro ⟨a, d, hd, hmem⟩
    apply hBfree
    refine ⟨a + 1, d, hd, fun i hi => ?_⟩
    obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hmem i hi))
    have hb1 := (Finset.mem_Icc.mp (hBsub hb)).1
    have : b = (a + 1) + i * d := by omega
    exact Finset.mem_coe.mpr (this ▸ hb)
  set m : ℕ := B₀.card
  have hm_pos : 0 < m := by omega
  have hm_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hm_le_N : m ≤ N := by omega
  let q : ℕ := Nat.floor (2 * (N : ℝ) * Real.log (N : ℝ) / (m : ℝ)) + 1
  have hq_pos : 0 < q := Nat.succ_pos _
  obtain ⟨ts, hts⟩ := greedy_translate_iter hN_pos hB₀_sub hm_le_N q
  let rem : Finset ℕ :=
    (Finset.range N).filter (fun (u : ℕ) => ∀ i : Fin q, ¬ ∃ b ∈ B₀, (u : ℤ) = (b : ℤ) + ts i)
  have huncov_zero : rem.card = 0 := by
    set p : ℝ := (m : ℝ) / (2 * (N : ℝ))
    have hp_pos : 0 < p := by positivity
    have h1mp_nonneg : 0 ≤ 1 - p := by
      have : (m : ℝ) ≤ 2 * (N : ℝ) := by
        have : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm_le_N
        linarith
      dsimp [p]
      rw [sub_nonneg, div_le_one (by positivity)]
      exact this
    have h1mp_exp : 1 - p ≤ Real.exp (-p) := by
      linarith [Real.add_one_le_exp (-p)]
    have hq_gt : 2 * (N : ℝ) * Real.log (N : ℝ) / (m : ℝ) < (q : ℝ) := by
      dsimp [q]
      push_cast
      exact Nat.lt_floor_add_one _
    have hqp_gt : Real.log (N : ℝ) < (q : ℝ) * p := by
      have h1 := (div_lt_iff₀ hm_real).mp hq_gt
      have h2 : (q : ℝ) * p = ((q : ℝ) * (m : ℝ)) / (2 * (N : ℝ)) := by dsimp [p]; ring
      rw [h2, lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ))]
      linarith
    have hlt1 : (rem.card : ℝ) < 1 := by
      calc
        (rem.card : ℝ) ≤ (N : ℝ) * (1 - p) ^ q := hts
        _ ≤ (N : ℝ) * (Real.exp (-p)) ^ q :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1mp_nonneg h1mp_exp q) hN_real.le
        _ = (N : ℝ) * Real.exp (-((q : ℝ) * p)) := by
            rw [← Real.exp_nat_mul]
            congr 2
            ring
        _ < (N : ℝ) * Real.exp (-Real.log (N : ℝ)) :=
            mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hN_real
        _ = (N : ℝ) * (N : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hN_real]
        _ = 1 := mul_inv_cancel₀ hN_real.ne'
    have hlt1_nat : rem.card < 1 := by
      exact_mod_cast hlt1
    omega
  have hcover : ∀ u < N, ∃ i : Fin q, ∃ b ∈ B₀, (u : ℤ) = (b : ℤ) + ts i := by
    intro u hu
    by_contra hnone
    have hnone' : ∀ i : Fin q, ¬ ∃ b ∈ B₀, (u : ℤ) = (b : ℤ) + ts i := fun i hi => hnone ⟨i, hi⟩
    have hmem : u ∈ rem := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, hnone'⟩
    have hpos : 0 < rem.card := Finset.card_pos.mpr ⟨u, hmem⟩
    omega
  refine ⟨q, ?_, ?_⟩
  · have hq_le : (q : ℝ) ≤ 2 * (N : ℝ) * Real.log (N : ℝ) / (m : ℝ) + 1 := by
      dsimp [q]
      push_cast
      have hnn : 0 ≤ 2 * (N : ℝ) * Real.log (N : ℝ) / (m : ℝ) := by positivity
      linarith [Nat.floor_le hnn]
    have hratio : (r k N : ℝ) / (N : ℝ) = (m : ℝ) / (N : ℝ) := by
      congr 1
      exact_mod_cast (hB₀_card.trans hBcard).symm
    rw [hratio]
    have hm_div_le : (m : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hN_real]
      exact_mod_cast hm_le_N
    calc
      (q : ℝ) * ((m : ℝ) / (N : ℝ))
          ≤ (2 * (N : ℝ) * Real.log (N : ℝ) / (m : ℝ) + 1) * ((m : ℝ) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hq_le (by positivity)
      _ = 2 * Real.log (N : ℝ) + (m : ℝ) / (N : ℝ) := by
            rw [add_mul, one_mul, div_mul_div_comm,
              show 2 * (N : ℝ) * Real.log (N : ℝ) * (m : ℝ) =
                (2 * Real.log (N : ℝ)) * ((m : ℝ) * (N : ℝ)) by ring,
              mul_div_cancel_right₀ _ (mul_ne_zero hm_real.ne' hN_real.ne')]
      _ ≤ 2 * Real.log (N : ℝ) + 1 := by linarith
      _ ≤ 8 * Real.log (N : ℝ) := by linarith
  · let f : ℕ → Fin q := fun u =>
      if h : ∃ i : Fin q, ∃ b ∈ B₀, (u : ℤ) = (b : ℤ) + ts i then Classical.choose h else ⟨0, hq_pos⟩
    refine ⟨f, ?_⟩
    rintro ⟨a, d, hd, hbound, hmono⟩
    have hcov_u : ∀ i < k, ∃ b ∈ B₀, ((a + i * d : ℕ) : ℤ) = (b : ℤ) + ts (f a) := by
      intro i hi
      have hltN : a + i * d < N := by
        have : i * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
        omega
      have hex := hcover (a + i * d) hltN
      have hspec : ∃ b ∈ B₀, ((a + i * d : ℕ) : ℤ) = (b : ℤ) + ts (f (a + i * d)) := by
        dsimp only [f]
        rw [dif_pos hex]
        exact Classical.choose_spec hex
      rwa [hmono i hi] at hspec
    obtain ⟨b₀, hb₀, heq₀⟩ := hcov_u 0 (by omega)
    rw [isAPOfLengthFree_iff_no_ap (by omega)] at hB₀_free
    apply hB₀_free
    refine ⟨b₀, d, hd, fun i hi => ?_⟩
    obtain ⟨bi, hbi, heqi⟩ := hcov_u i hi
    have hcast : (bi : ℤ) = (b₀ + i * d : ℕ) := by
      simp only [zero_mul, add_zero] at heq₀
      push_cast at heqi ⊢
      linarith
    have hbeq : bi = b₀ + i * d := by exact_mod_cast hcast
    exact Finset.mem_coe.mpr (hbeq ▸ hbi)
