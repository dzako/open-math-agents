import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R1_H2_R2
import Mathlib

namespace OMAScaleGain

open Erdos142 Filter Real

/-- The supremum defining `r k N` bounds every progression-free subset of `[1,N]`. -/
lemma card_le_maxCard (k N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro n ⟨T, hT, _, rfl⟩
    have h1 := Finset.card_le_card hT
    rw [Nat.card_Icc] at h1
    omega
  · exact ⟨S, hS, hf, rfl⟩

/-- Split `[1,N]` into blocks of length `L`. Each shifted block intersection is a
progression-free subset of `[1,L]`, so it has at most `r k L` elements. -/
lemma block_bound (k L N : ℕ) (hL : 0 < L) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hf : (A : Set ℕ).IsAPOfLengthFree k) :
    A.card ≤ (N / L + 1) * r k L := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => (x - 1) / L)
    (t := Finset.range (N / L + 1)) fun x hx => ?_]
  · refine (Finset.sum_le_card_nsmul _ _ (r k L) fun i _ => ?_).trans (by simp)
    have hF : ∀ x ∈ A, (x - 1) / L = i → L * i < x ∧ x ≤ L * i + L := fun x hx e => by
      have h2 := Finset.mem_Icc.1 (hA hx)
      have h3 := Nat.div_add_mod (x - 1) L
      have h4 := Nat.mod_lt (x - 1) hL
      rw [e] at h3
      omega
    refine (Finset.card_image_of_injOn (f := (· - L * i)) fun x hx y hy h => ?_).symm.trans_le
      (card_le_maxCard k L _ (fun y hy => ?_) ?_)
    · have hx' := hF x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2
      have hy' := hF y (Finset.mem_filter.1 hy).1 (Finset.mem_filter.1 hy).2
      simp only at h
      omega
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      have hx' := hF x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2
      simp only [Finset.mem_Icc]
      omega
    · rintro t ht ⟨a, d, hc, he⟩
      refine hf ((· + L * i) '' t) ?_ ⟨a + L * i, d,
        (add_left_injective _).injOn.encard_image.trans hc, by rw [he]; ext; simp [add_right_comm]⟩
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, e⟩ := Finset.mem_image.1 (ht hy)
      have hx' := hF x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2
      simp only at e ⊢
      rw [show y + L * i = x by omega]
      exact (Finset.mem_filter.1 hx).1
  · have hxI := Finset.mem_Icc.1 (hA hx)
    have hdiv := Nat.div_add_mod N L
    have hmod := Nat.mod_lt N hL
    have hNlt : N < (N / L + 1) * L := by
      rw [add_mul, one_mul]
      exact Nat.lt_div_mul_add hL
    exact Finset.mem_range.2 ((Nat.div_lt_iff_lt_mul hL).2 (by omega))

/-- The real form of the block bound at scales no larger than `N / 2`. -/
lemma scale_bound (k L N : ℕ) (hL : 0 < L) (hLN : 2 * L ≤ N) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hf : (A : Set ℕ).IsAPOfLengthFree k) :
    (A.card : ℝ) / (L : ℝ) ≤
      (3 / 2 : ℝ) * (N : ℝ) * (r k L : ℝ) / (L : ℝ) ^ 2 := by
  have hb := block_bound k L N hL A hA hf
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hbR : (A.card : ℝ) ≤ ((N / L + 1 : ℕ) : ℝ) * (r k L : ℝ) := by exact_mod_cast hb
  have hfloor : ((N / L : ℕ) : ℝ) ≤ (N : ℝ) / (L : ℝ) := Nat.cast_div_le
  have hx2 : (2 : ℝ) ≤ (N : ℝ) / (L : ℝ) := by
    rw [le_div_iff₀ hLpos]
    exact_mod_cast hLN
  have hq : ((N / L + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ) / (L : ℝ) := by
    calc ((N / L + 1 : ℕ) : ℝ) = ((N / L : ℕ) : ℝ) + 1 := by push_cast; ring
      _ ≤ (3 / 2 : ℝ) * ((N : ℝ) / (L : ℝ)) := by nlinarith
      _ = (3 / 2 : ℝ) * (N : ℝ) / (L : ℝ) := by ring
  have hrnn : 0 ≤ (r k L : ℝ) := by positivity
  have hmain : (A.card : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ) / (L : ℝ) * (r k L : ℝ) :=
    hbR.trans (mul_le_mul_of_nonneg_right hq hrnn)
  have hdiv := mul_le_mul_of_nonneg_right hmain (inv_nonneg.mpr hLpos.le)
  rw [div_eq_mul_inv]
  exact hdiv.trans_eq (by ring_nf)

/-- `Σ_{M < x ≤ Q} 1/x ≥ log (Q + 1) - log (M + 1)`. -/
theorem harm_lb (M : ℕ) : ∀ Q : ℕ, M ≤ Q →
    Real.log ((Q : ℝ) + 1) - Real.log ((M : ℝ) + 1)
      ≤ ∑ x ∈ Finset.Ioc M Q, ((x : ℝ))⁻¹ := by
  intro Q hQ
  induction Q, hQ using Nat.le_induction with
  | base => simp
  | succ Q hQ ih =>
    rw [Finset.sum_Ioc_succ_top hQ]
    have hq : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
    have h1 : Real.log (((Q : ℝ) + 1 + 1) / ((Q : ℝ) + 1))
        ≤ ((Q : ℝ) + 1 + 1) / ((Q : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h1
    have h2 : ((Q : ℝ) + 1 + 1) / ((Q : ℝ) + 1) - 1 = ((Q : ℝ) + 1)⁻¹ := by
      field_simp
      ring
    push_cast
    linarith

/-- The harmonic sum over the multiplicative interval from about `sqrt N` to `N/2`
is eventually more than two fifths of `log N`. -/
lemma harmonic_lower (N : ℕ) (hN16 : 16 ≤ N)
    (hNl : 20 * Real.log 2 ≤ Real.log (N : ℝ)) :
    (2 / 5 : ℝ) * Real.log (N : ℝ) ≤
      ∑ L ∈ Finset.Icc (Nat.sqrt N + 1) (N / 2), ((L : ℝ))⁻¹ := by
  obtain ⟨M, hM⟩ : ∃ M, M = Nat.sqrt N := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = N / 2 := ⟨_, rfl⟩
  have hMQ1 : Nat.sqrt N + 1 ≤ N / 2 := by
    have hhalf : 8 ≤ N / 2 := by omega
    have hprod : 8 * (N / 2) ≤ (N / 2) * (N / 2) := Nat.mul_le_mul hhalf le_rfl
    have hltprod : N < (N / 2) * (N / 2) := by omega
    have hs : Nat.sqrt N < N / 2 := (Nat.sqrt_lt).mpr hltprod
    omega
  have hMQ : M ≤ Q := by omega
  have hbase := harm_lb M Q hMQ
  have hIoc : Finset.Ioc M Q = Finset.Icc (Nat.sqrt N + 1) (N / 2) := by
    ext x
    simp [hM, hQ]
  rw [← hIoc]
  refine le_trans ?_ hbase
  have hM1 : M * M ≤ N := by rw [hM]; exact Nat.sqrt_le N
  have hMpos : 1 ≤ M := by
    have hs : 0 < Nat.sqrt N := Nat.sqrt_pos.mpr (by omega)
    omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hupp : Real.log ((M : ℝ) + 1) ≤ Real.log 2 + Real.log (N : ℝ) / 2 := by
    have h : ((M : ℝ) + 1) ^ 2 ≤ 4 * N := by
      have a : (M : ℝ) * M ≤ N := by exact_mod_cast hM1
      have b : (1 : ℝ) ≤ M := by exact_mod_cast hMpos
      nlinarith
    have h3 := Real.log_le_log (by positivity) h
    rw [Real.log_pow, Real.log_mul (by norm_num) hNR.ne'] at h3
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    push_cast at h3
    linarith
  have hlow : Real.log (N : ℝ) - Real.log 2 ≤ Real.log ((Q : ℝ) + 1) := by
    have hNQ : N ≤ 2 * (Q + 1) := by omega
    have hNQr : (N : ℝ) ≤ 2 * ((Q : ℝ) + 1) := by exact_mod_cast hNQ
    have hhalf : (N : ℝ) / 2 ≤ (Q : ℝ) + 1 := by linarith
    have hpos : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
    have hle := Real.log_le_log (by positivity : (0 : ℝ) < (N : ℝ) / 2) hhalf
    rwa [Real.log_div hNR.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hle
  have hlogN : 0 ≤ Real.log (N : ℝ) := by
    have h2l : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  linarith

end OMAScaleGain

open Erdos142 Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R1_H2_R2.H2 := by
  intro k hk
  have hlogT : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop (16 : ℕ),
    hlogT.eventually_ge_atTop (20 * Real.log 2)] with N hN16 hNl
  intro A hA hf
  let part := Finset.Icc (Nat.sqrt N + 1) (N / 2)
  let full := Finset.Icc (Nat.sqrt N + 1) N
  let H : ℝ := ∑ L ∈ part, ((L : ℝ))⁻¹
  let SPart : ℝ := ∑ L ∈ part, (r k L : ℝ) / (L : ℝ) ^ 2
  let SFull : ℝ := ∑ L ∈ full, (r k L : ℝ) / (L : ℝ) ^ 2
  have hH : (2 / 5 : ℝ) * Real.log (N : ℝ) ≤ H := OMAScaleGain.harmonic_lower N hN16 hNl
  have hterm : ∀ L ∈ part,
      (A.card : ℝ) / (L : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ) * (r k L : ℝ) / (L : ℝ) ^ 2 := by
    intro L hLmem
    have hbounds : Nat.sqrt N + 1 ≤ L ∧ L ≤ N / 2 := Finset.mem_Icc.1 hLmem
    have hLpos : 0 < L := by omega
    have hLN : 2 * L ≤ N := by omega
    exact OMAScaleGain.scale_bound k L N hLpos hLN A hA hf
  have hsum := Finset.sum_le_sum hterm
  have hleft : (∑ L ∈ part, (A.card : ℝ) / (L : ℝ)) = (A.card : ℝ) * H := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    ring
  have hright : (∑ L ∈ part, (3 / 2 : ℝ) * (N : ℝ) * (r k L : ℝ) / (L : ℝ) ^ 2) =
      (3 / 2 : ℝ) * (N : ℝ) * SPart := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    ring
  rw [hleft, hright] at hsum
  have hsub : part ⊆ full := by
    intro x hx
    have hxb := Finset.mem_Icc.1 hx
    exact Finset.mem_Icc.2 ⟨hxb.1, by omega⟩
  have htermnn : ∀ x ∈ full, x ∉ part → 0 ≤ (r k x : ℝ) / (x : ℝ) ^ 2 := by
    intro x hx _
    positivity
  have hSF : SPart ≤ SFull := Finset.sum_le_sum_of_subset_of_nonneg hsub htermnn
  have hAcnn : 0 ≤ (A.card : ℝ) := by positivity
  have hchain1 : (A.card : ℝ) * ((2 / 5 : ℝ) * Real.log (N : ℝ)) ≤
      (A.card : ℝ) * H := mul_le_mul_of_nonneg_left hH hAcnn
  have hchain2 : (A.card : ℝ) * ((2 / 5 : ℝ) * Real.log (N : ℝ)) ≤
      (3 / 2 : ℝ) * (N : ℝ) * SFull :=
    hchain1.trans (hsum.trans (mul_le_mul_of_nonneg_left hSF (by positivity)))
  have hmul := mul_le_mul_of_nonneg_right hchain2 (show (0 : ℝ) ≤ 5 / 2 by norm_num)
  have hSFnn : 0 ≤ SFull := by
    dsimp [SFull]
    exact Finset.sum_nonneg fun x _ => by positivity
  have hNnn : 0 ≤ (N : ℝ) := by positivity
  have h34 : (15 / 4 : ℝ) * (N : ℝ) * SFull ≤ 4 * (N : ℝ) * SFull := by
    nlinarith [mul_nonneg hNnn hSFnn]
  have hfinal : (A.card : ℝ) * Real.log (N : ℝ) ≤ (15 / 4 : ℝ) * (N : ℝ) * SFull := by
    have e1 : (A.card : ℝ) * Real.log (N : ℝ) =
        (A.card : ℝ) * ((2 / 5 : ℝ) * Real.log (N : ℝ)) * (5 / 2 : ℝ) := by ring
    have e2 : ((3 / 2 : ℝ) * (N : ℝ) * SFull) * (5 / 2 : ℝ) =
        (15 / 4 : ℝ) * (N : ℝ) * SFull := by ring
    rw [e1, ← e2]
    exact hmul
  change (A.card : ℝ) * Real.log (N : ℝ) ≤ 4 * (N : ℝ) * SFull
  exact hfinal.trans h34
