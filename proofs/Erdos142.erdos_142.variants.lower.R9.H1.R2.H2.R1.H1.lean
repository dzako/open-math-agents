import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9_H1_R2_H2_R1
import Mathlib

/-!
# Proof of `Erdos142.erdos_142.variants.lower.R9.H1.R2.H2.R1.H1`

For every `k ≥ 3` and `j ≥ 2`, let `N = 2 ^ j` and `M = 2 ^ (j / 2)`. Choosing a maximum
`k`-AP-free subset `B ⊆ Icc 1 N` of cardinality `Erdos142.r k N`, we average the harmonic weight
`∑ n ∈ A t, (n : ℝ)⁻¹` over all `2 * N` integer translates `A t = {n ∈ Icc M N | ∃ b ∈ B, n = b + t}`
for `t ∈ Icc (-N) (N - 1)`. Every `n ∈ Icc M N` is hit exactly `B.card` times across these
translates, while grouping `Icc M N` into `j - j / 2` disjoint dyadic shells gives
`∑ n ∈ Icc M N, (n : ℝ)⁻¹ ≥ j / 4`. Picking a maximizing translate `A t` yields a `k`-AP-free
subset `A ⊆ Icc M N` with `(j : ℝ) * (r k (2 ^ j) / 2 ^ j) ≤ 8 * ∑ n ∈ A, (n : ℝ)⁻¹ ≤ 10 * ∑ n ∈ A, (n : ℝ)⁻¹`.
-/

open Erdos142 Filter Finset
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
      have hmul : i₁ * d = i₂ * d := Nat.add_left_cancel heq
      exact Nat.eq_of_mul_eq_mul_right hd hmul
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

private lemma isAPOfLengthFree_of_translate {k : ℕ} (hk : 2 ≤ k) {B A : Finset ℕ} {t : ℤ}
    (hB : (B : Set ℕ).IsAPOfLengthFree k)
    (hA : ∀ n ∈ A, ∃ b ∈ B, (n : ℤ) = (b : ℤ) + t) :
    (A : Set ℕ).IsAPOfLengthFree k := by
  rw [isAPOfLengthFree_iff_no_ap hk] at hB ⊢
  rintro ⟨a, d, hd, hmem⟩
  obtain ⟨b₀, hb₀, heq₀⟩ := hA a (by simpa using hmem 0 (by omega))
  apply hB
  refine ⟨b₀, d, hd, fun i hi => ?_⟩
  obtain ⟨bi, hbi, heqi⟩ := hA (a + i * d) (hmem i hi)
  have hcast : (bi : ℤ) = (b₀ + i * d : ℕ) := by
    push_cast at heqi ⊢
    omega
  have hbeq : bi = b₀ + i * d := by exact_mod_cast hcast
  exact hbeq ▸ hbi

private lemma harmonic_sum_Icc_ge (j : ℕ) :
    (j : ℝ) / 4 ≤ ∑ n ∈ (Finset.Icc (2 ^ (j / 2)) (2 ^ j) : Finset ℕ), (n : ℝ)⁻¹ := by
  let block : ℕ → Finset ℕ := fun m => Finset.Icc (2 ^ m + 1) (2 ^ (m + 1))
  let shells : Finset ℕ := Finset.Ico (j / 2) j
  have hdisj : (shells : Set ℕ).PairwiseDisjoint block := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨ha₁, hb₁⟩ := Finset.mem_Icc.mp hx₁
    obtain ⟨ha₂, hb₂⟩ := Finset.mem_Icc.mp hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ (m₁ + 1) ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by decide) hlt
      omega
    · have hpow : 2 ^ (m₂ + 1) ≤ 2 ^ m₁ := Nat.pow_le_pow_right (by decide) hgt
      omega
  have hsub : shells.biUnion block ⊆ Finset.Icc (2 ^ (j / 2)) (2 ^ j) := by
    intro x hx
    obtain ⟨m, hm, hxm⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hxm
    have hlow : 2 ^ (j / 2) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm1
    have hhigh : 2 ^ (m + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hm2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hstep : ∀ m ∈ shells, (1 / 2 : ℝ) ≤ ∑ n ∈ block m, (n : ℝ)⁻¹ := by
    intro m _
    have hcard : (block m).card = 2 ^ m := by
      dsimp [block]
      rw [Nat.card_Icc]
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
      omega
    have hterm : ∀ n ∈ block m, ((2 ^ (m + 1) : ℕ) : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ := by
      intro n hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      exact inv_anti₀ hn_pos (by exact_mod_cast hn2)
    have hle := Finset.sum_le_sum hterm
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at hle
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hval : ((2 ^ m : ℕ) : ℝ) * ((2 ^ (m + 1) : ℕ) : ℝ)⁻¹ = 1 / 2 := by
      push_cast
      rw [pow_succ]
      field_simp [hpow_pos.ne']
    linarith
  calc
    (j : ℝ) / 4 ≤ ((j - j / 2 : ℕ) : ℝ) * (1 / 2) := by
      have hnat : j ≤ 2 * (j - j / 2) := by omega
      have hreal : (j : ℝ) ≤ 2 * ((j - j / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    _ = ∑ _m ∈ shells, (1 / 2 : ℝ) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ ∑ m ∈ shells, ∑ n ∈ block m, (n : ℝ)⁻¹ := Finset.sum_le_sum hstep
    _ = ∑ n ∈ shells.biUnion block, (n : ℝ)⁻¹ := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ n ∈ (Finset.Icc (2 ^ (j / 2)) (2 ^ j) : Finset ℕ), (n : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R2_H2_R1.H1 := by
  intro k hk
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with j hj
  set N : ℕ := 2 ^ j
  set M : ℕ := 2 ^ (j / 2)
  set W : Finset ℕ := Finset.Icc M N
  have hN_pos : 0 < N := pow_pos (by decide) j
  have hM_pos : 0 < M := pow_pos (by decide) (j / 2)
  have hMN : M ≤ N := Nat.pow_le_pow_right (by decide) (Nat.div_le_self j 2)
  obtain ⟨B, hBsub, hBfree, hBcard⟩ := exists_apFree_extremizer k N
  set T : Finset ℤ := Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)
  have hTne : T.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hTcard : T.card = 2 * N := by
    simp only [T, Int.card_Icc]
    omega
  let A : ℤ → Finset ℕ := fun t => W.filter (fun (n : ℕ) => ∃ b ∈ B, (n : ℤ) = (b : ℤ) + t)
  let weight : ℤ → ℝ := fun t => ∑ n ∈ A t, (n : ℝ)⁻¹
  have hsum : ∑ t ∈ T, weight t = (B.card : ℝ) * ∑ n ∈ W, (n : ℝ)⁻¹ := by
    have h1 : ∑ t ∈ T, weight t =
        ∑ t ∈ T, ∑ n ∈ W, if (∃ b ∈ B, (n : ℤ) = (b : ℤ) + t) then (n : ℝ)⁻¹ else 0 :=
      Finset.sum_congr rfl fun t _ => by simp [weight, A, Finset.sum_filter]
    rw [h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hn_lo : 1 ≤ n := le_trans hM_pos (Finset.mem_Icc.mp hn).1
    have hn_hi : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hfilt : T.filter (fun (t : ℤ) => ∃ b ∈ B, (n : ℤ) = (b : ℤ) + t) =
        B.image (fun (b : ℕ) => (n : ℤ) - (b : ℤ)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_image, T, Finset.mem_Icc]
      constructor
      · rintro ⟨-, b, hb, heq⟩
        exact ⟨b, hb, by omega⟩
      · rintro ⟨b, hb, rfl⟩
        have hbIcc := Finset.mem_Icc.mp (hBsub hb)
        exact ⟨⟨by omega, by omega⟩, b, hb, by omega⟩
    rw [hfilt, Finset.card_image_of_injective B (fun (b₁ b₂ : ℕ) heq => by omega)]
  obtain ⟨t₀, ht₀T, hmax⟩ := Finset.exists_max_image T weight hTne
  refine ⟨A t₀, Finset.filter_subset _ _, ?_, ?_⟩
  · exact isAPOfLengthFree_of_translate (by omega) hBfree fun n hn => (Finset.mem_filter.mp hn).2
  · have havg : ∑ t ∈ T, weight t ≤ (T.card : ℝ) * weight t₀ := by
      calc
        ∑ t ∈ T, weight t ≤ ∑ _t ∈ T, weight t₀ := Finset.sum_le_sum fun t ht => hmax t ht
        _ = (T.card : ℝ) * weight t₀ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hharm : (j : ℝ) / 4 ≤ ∑ n ∈ W, (n : ℝ)⁻¹ := harmonic_sum_Icc_ge j
    have hprod : (B.card : ℝ) * ((j : ℝ) / 4) ≤ (2 * (N : ℝ)) * weight t₀ := by
      have hBnonneg : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
      have hTcast : (T.card : ℝ) = 2 * (N : ℝ) := by exact_mod_cast hTcard
      calc
        (B.card : ℝ) * ((j : ℝ) / 4) ≤ (B.card : ℝ) * ∑ n ∈ W, (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hharm hBnonneg
        _ = ∑ t ∈ T, weight t := hsum.symm
        _ ≤ (T.card : ℝ) * weight t₀ := havg
        _ = (2 * (N : ℝ)) * weight t₀ := by rw [hTcast]
    have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have hw_nonneg : 0 ≤ weight t₀ := Finset.sum_nonneg fun _ _ => by positivity
    rw [hBcard] at hprod
    have h8 : (j : ℝ) * ((r k N : ℝ) / (N : ℝ)) ≤ 8 * weight t₀ := by
      have hdiv : (r k N : ℝ) * ((j : ℝ) / 4) / (N : ℝ) ≤ 2 * weight t₀ := by
        rw [div_le_iff₀ hN_real]
        linarith
      linarith [show (j : ℝ) * ((r k N : ℝ) / (N : ℝ)) =
        4 * ((r k N : ℝ) * ((j : ℝ) / 4) / (N : ℝ)) by ring]
    have hNcast : (N : ℝ) = (2 : ℝ) ^ j := by dsimp [N]; push_cast; rfl
    rw [hNcast] at h8
    change (j : ℝ) * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j) ≤ 10 * weight t₀
    linarith
