import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R2
import Mathlib

/-!
# Step: at most `(log L)^4` shifts cover a window of length `L` by a subset of density above `(log L)^(-2)`

For large `L`, if `T ⊆ (t, t + L]` and `L < (log L)^2 |T|` there are `r ≤ (log L)^4` shifts `s j` such that every
`x ∈ {1, …, L}` has `y + L = t + x + s j` for some `j` and `y ∈ T` (`cov_viii`, from `cov_ii` with `q = ⌊(log L)^4⌋`
and `log L ≥ 3`).

Proof. Work in `ZMod N`. Some translate of `A` covers the share `|A| / N` of any set (`pigeon`), so `q₀` greedy
translates leave at most `N (1 - |A| / N)^q₀` residues uncovered (`greedy`), which is less than one when
`N log N < q₀ |A|` (`decay_lt`). Every `x ∈ {1, …, N}` is then `y + τ` or `y + τ - N` with `y ∈ A` and `τ < N` one
of the `q₀` cyclic shifts (`nf1`), which gives two integer shifts for each cyclic one; `q₀` is
`⌊N log N / |A|⌋ + 1` (`q0_spec`) unless the statement fixes the number of shifts.

The lemmas up to `decay_lt` are this lane's own, as in its pull requests for the steps
`Erdos142.erdos_142.variants.lower.R13.H3.R1.H1` and `Erdos142.erdos_142.variants.lower.R50.H2.R1.H2`.
-/

namespace E142Cov

open Finset

section Cyclic

variable {N : ℕ} [NeZero N]

/-- The points of `ZMod N` not covered by the translates `A + t i`. -/
def unc (A : Finset (ZMod N)) {q : ℕ} (t : Fin q → ZMod N) : Finset (ZMod N) :=
  univ.filter (fun x => ∀ i, x - t i ∉ A)

/-- Some translate `A + s` covers at least the share `|A| / N` of a set `U`. -/
lemma pigeon (A U : Finset (ZMod N)) :
    ∃ s : ZMod N, A.card * U.card ≤ N * (U.filter (fun x => x - s ∈ A)).card := by
  have hsum : ∑ s : ZMod N, (U.filter (fun x => x - s ∈ A)).card = A.card * U.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have h : ∀ x ∈ U, (∑ s : ZMod N, if x - s ∈ A then 1 else 0) = A.card := by
      intro x _
      rw [← Finset.card_filter]
      have e : (univ.filter (fun s : ZMod N => x - s ∈ A)) = A.image (fun a => x - a) := by
        ext s
        simp only [mem_filter, mem_univ, true_and, mem_image]
        constructor
        · intro h
          exact ⟨x - s, h, by ring⟩
        · rintro ⟨a, ha, rfl⟩
          simpa using ha
      rw [e, Finset.card_image_of_injective _ sub_right_injective]
    rw [Finset.sum_congr rfl h]
    simp [mul_comm]
  by_contra! h
  have h2 : ∑ s : ZMod N, N * (U.filter (fun x => x - s ∈ A)).card <
      ∑ _s : ZMod N, A.card * U.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun s _ => h s)
  rw [← Finset.mul_sum, hsum] at h2
  simp [ZMod.card] at h2

/-- Greedy covering: `q` translates of `A` leave at most `N (1 - |A|/N)^q` points uncovered. -/
lemma greedy (A : Finset (ZMod N)) : ∀ q : ℕ, ∃ t : Fin q → ZMod N,
    ((unc A t).card : ℝ) ≤ N * (1 - (A.card : ℝ) / N) ^ q := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hm : (A.card : ℝ) ≤ N := by
    have h := Finset.card_le_univ A
    rw [ZMod.card] at h
    exact_mod_cast h
  have h0 : 0 ≤ 1 - (A.card : ℝ) / N := by
    rw [sub_nonneg, div_le_one hN]
    exact hm
  intro q
  induction q with
  | zero =>
    refine ⟨fun i => i.elim0, ?_⟩
    rw [pow_zero, mul_one]
    have h := Finset.card_le_univ (unc A (fun i : Fin 0 => i.elim0))
    rw [ZMod.card] at h
    exact_mod_cast h
  | succ q ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨s, hs⟩ := pigeon A (unc A t)
    refine ⟨Fin.cons s t, ?_⟩
    have hU : unc A (Fin.cons s t : Fin (q + 1) → ZMod N) =
        (unc A t).filter (fun x => ¬ x - s ∈ A) := by
      ext x
      simp only [unc, mem_filter, mem_univ, true_and, Fin.forall_fin_succ, Fin.cons_zero,
        Fin.cons_succ]
      tauto
    have hsplit := Finset.card_filter_add_card_filter_not (s := unc A t) (fun x => x - s ∈ A)
    rw [hU]
    have hs' : (A.card : ℝ) * (unc A t).card ≤
        N * ((unc A t).filter (fun x => x - s ∈ A)).card := by exact_mod_cast hs
    have hsp : (((unc A t).filter (fun x => x - s ∈ A)).card : ℝ) +
        ((unc A t).filter (fun x => ¬ x - s ∈ A)).card = (unc A t).card := by
      exact_mod_cast hsplit
    have h1 : (N : ℝ) * ((unc A t).filter (fun x => ¬ x - s ∈ A)).card ≤
        (N - A.card) * (unc A t).card := by
      have e : (N : ℝ) * ((unc A t).filter (fun x => ¬ x - s ∈ A)).card =
          N * (unc A t).card - N * ((unc A t).filter (fun x => x - s ∈ A)).card := by
        rw [← hsp]
        ring
      rw [e]
      linarith
    have h2 : (((unc A t).filter (fun x => ¬ x - s ∈ A)).card : ℝ) ≤
        (1 - (A.card : ℝ) / N) * (unc A t).card := by
      rw [← sub_nonneg]
      have e : (1 - (A.card : ℝ) / N) * (unc A t).card -
          ((unc A t).filter (fun x => ¬ x - s ∈ A)).card =
          ((N - A.card) * (unc A t).card -
            N * ((unc A t).filter (fun x => ¬ x - s ∈ A)).card) / N := by
        field_simp
      rw [e]
      exact div_nonneg (by linarith) hN.le
    calc (((unc A t).filter (fun x => ¬ x - s ∈ A)).card : ℝ)
        ≤ (1 - (A.card : ℝ) / N) * (unc A t).card := h2
      _ ≤ (1 - (A.card : ℝ) / N) * (N * (1 - (A.card : ℝ) / N) ^ q) :=
          mul_le_mul_of_nonneg_left ht h0
      _ = N * (1 - (A.card : ℝ) / N) ^ (q + 1) := by ring

end Cyclic

/-- Residues: the cast `ℕ → ZMod N` is injective on `{1, …, N}`. -/
lemma cast_injOn (N : ℕ) : Set.InjOn (fun a : ℕ => (a : ZMod N)) (Finset.Icc 1 N : Set ℕ) := by
  intro a ha b hb hab
  have ha' := Finset.mem_Icc.1 (Finset.mem_coe.1 ha)
  have hb' := Finset.mem_Icc.1 (Finset.mem_coe.1 hb)
  have hmod : a ≡ b [MOD N] := (ZMod.natCast_eq_natCast_iff a b N).1 hab
  rcases le_total a b with hle | hle
  · have hd := (Nat.modEq_iff_dvd' hle).1 hmod
    by_contra hne
    have := Nat.le_of_dvd (by omega) hd
    omega
  · have hd := (Nat.modEq_iff_dvd' hle).1 hmod.symm
    by_contra hne
    have := Nat.le_of_dvd (by omega) hd
    omega

/-- `(1 - m/N)^q ≤ 1/2` when `N ≤ q m` and `m ≤ N`. -/
lemma decay {N m : ℝ} (q : ℕ) (hN : 0 < N) (hm : m ≤ N) (hq : N ≤ q * m) :
    (1 - m / N) ^ q ≤ 1 / 2 := by
  have h0 : 0 ≤ 1 - m / N := by
    rw [sub_nonneg, div_le_one hN]
    exact hm
  have h1 : (1 - m / N) ^ q ≤ Real.exp (-(m / N)) ^ q :=
    pow_le_pow_left₀ h0 (Real.one_sub_le_exp_neg _) q
  have h2 : Real.exp (-(m / N)) ^ q = Real.exp (q * (-(m / N))) := (Real.exp_nat_mul _ q).symm
  have h3 : (q : ℝ) * (-(m / N)) ≤ -1 := by
    have h : 1 ≤ q * m / N := by
      rw [le_div_iff₀ hN]
      linarith
    have e : (q : ℝ) * (-(m / N)) = -(q * m / N) := by ring
    rw [e]
    linarith
  have h4 : Real.exp (q * (-(m / N))) ≤ Real.exp (-1) := Real.exp_le_exp.2 h3
  have h5 : Real.exp (-1) ≤ 1 / 2 := by
    have hp := Real.exp_pos (-1)
    have he : Real.exp (-1) * Real.exp 1 = 1 := by
      rw [← Real.exp_add]
      simp
    have h2' : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  linarith
lemma decay_lt {N m : ℝ} (q : ℕ) (hN : 0 < N) (hm : m ≤ N) (hq : N * Real.log N < q * m) :
    N * (1 - m / N) ^ q < 1 := by
  have h0 : 0 ≤ 1 - m / N := by
    rw [sub_nonneg, div_le_one hN]
    exact hm
  have h1 : (1 - m / N) ^ q ≤ Real.exp (-(m / N)) ^ q :=
    pow_le_pow_left₀ h0 (Real.one_sub_le_exp_neg _) q
  have h2 : Real.exp (-(m / N)) ^ q = Real.exp (q * (-(m / N))) := (Real.exp_nat_mul _ q).symm
  have h3 : (q : ℝ) * (-(m / N)) < -Real.log N := by
    have h : Real.log N < q * m / N := by
      rw [lt_div_iff₀ hN]
      linarith
    have e : (q : ℝ) * (-(m / N)) = -(q * m / N) := by ring
    rw [e]
    linarith
  have h4 : Real.exp (q * (-(m / N))) < Real.exp (-Real.log N) := Real.exp_lt_exp.2 h3
  have h5 : Real.exp (-Real.log N) = N⁻¹ := by rw [Real.exp_neg, Real.exp_log hN]
  have h6 : (1 - m / N) ^ q < N⁻¹ := by
    rw [← h5]
    exact lt_of_le_of_lt (h1.trans_eq h2) h4
  calc N * (1 - m / N) ^ q < N * N⁻¹ := mul_lt_mul_of_pos_left h6 hN
    _ = 1 := mul_inv_cancel₀ hN.ne'

/-- A number `q₀` of cyclic translates that suffices: `N log N < q₀ |A| ≤ N log N + |A|`. -/
lemma q0_spec (N : ℕ) (A : Finset ℕ) (hN : 0 < N) (hne : A.Nonempty) :
    ∃ q₀ : ℕ, 0 < q₀ ∧ (N : ℝ) * Real.log N < q₀ * A.card ∧
      (q₀ : ℝ) * A.card ≤ N * Real.log N + A.card := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNr
  have hm1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hne.card_pos
  have hx0 : 0 ≤ (N : ℝ) * Real.log N / A.card :=
    div_nonneg (mul_nonneg (by linarith) hL) (by linarith)
  have e : ((N : ℝ) * Real.log N / A.card) * A.card = N * Real.log N := by
    field_simp
  refine ⟨⌊(N : ℝ) * Real.log N / A.card⌋₊ + 1, by omega, ?_, ?_⟩
  · have h := Nat.lt_floor_add_one ((N : ℝ) * Real.log N / A.card)
    have h' := (div_lt_iff₀ (by linarith : (0 : ℝ) < A.card)).1 h
    push_cast
    exact h'
  · have h := mul_le_mul_of_nonneg_right (Nat.floor_le hx0) (by linarith : (0 : ℝ) ≤ A.card)
    push_cast
    linarith

/-- Normal form of a full cover: if `N log N < q₀ |A|` there are shifts `τ c < N` such that every
`x ∈ [1, N]` is `y + τ (j / 2)` (`j` even) or `y + τ (j / 2) - N` (`j` odd) for some `j < 2 q₀`, `y ∈ A`. -/
theorem nf1 (N : ℕ) (A : Finset ℕ) (q₀ : ℕ) (hN : 0 < N) (hA : A ⊆ Finset.Icc 1 N)
    (hq : (N : ℝ) * Real.log N < q₀ * A.card) :
    ∃ τ : ℕ → ℕ, (∀ c, τ c < N) ∧ ∀ x ∈ Finset.Icc 1 N, ∃ j, j < 2 * q₀ ∧ ∃ y ∈ A,
      (j % 2 = 0 ∧ x = y + τ (j / 2)) ∨ (j % 2 = 1 ∧ x + N = y + τ (j / 2)) := by
  have : NeZero N := ⟨by omega⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨A', hA'⟩ : ∃ A' : Finset (ZMod N), A' = A.image (fun a : ℕ => (a : ZMod N)) := ⟨_, rfl⟩
  have hcardA : A'.card = A.card := by
    rw [hA']
    exact Finset.card_image_of_injOn ((cast_injOn N).mono (by exact_mod_cast hA))
  have hmN : (A.card : ℝ) ≤ N := by
    have h := Finset.card_le_card hA
    rw [Nat.card_Icc] at h
    exact_mod_cast (by omega : A.card ≤ N)
  obtain ⟨t', ht'⟩ := greedy A' q₀
  have hempty : unc A' t' = ∅ := by
    have hd := decay_lt (N := (N : ℝ)) (m := (A'.card : ℝ)) q₀ hNr
      (by rw [hcardA]; exact hmN) (by rw [hcardA]; exact hq)
    have hlt : ((unc A' t').card : ℝ) < 1 := lt_of_le_of_lt ht' hd
    have h0 : (unc A' t').card = 0 := by
      have h : (unc A' t').card < 1 := by exact_mod_cast hlt
      omega
    exact Finset.card_eq_zero.1 h0
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℕ → ℕ, ∀ c, τ c = if h : c < q₀ then (t' ⟨c, h⟩).val else 0 :=
    ⟨_, fun _ => rfl⟩
  refine ⟨τ, fun c => ?_, ?_⟩
  · rw [hτdef]
    by_cases h : c < q₀
    · rw [dif_pos h]
      exact ZMod.val_lt _
    · rw [dif_neg h]
      exact hN
  · intro x hx
    have hxu : (x : ZMod N) ∉ unc A' t' := by simp [hempty]
    simp only [unc, mem_filter, mem_univ, true_and, not_forall, not_not] at hxu
    obtain ⟨i, hi⟩ := hxu
    rw [hA'] at hi
    obtain ⟨a, ha, hax⟩ := Finset.mem_image.1 hi
    have hx' := Finset.mem_Icc.1 hx
    have ha' := Finset.mem_Icc.1 (hA ha)
    have hτ := ZMod.val_lt (t' i)
    have hcast : ((a + (t' i).val : ℕ) : ZMod N) = (x : ZMod N) := by
      push_cast
      rw [ZMod.natCast_zmod_val, hax]
      ring
    have hmod : a + (t' i).val ≡ x [MOD N] := (ZMod.natCast_eq_natCast_iff _ _ N).1 hcast
    have hi2 := i.isLt
    have hval : τ i.val = (t' i).val := by
      rw [hτdef, dif_pos i.isLt]
    have e0 : 2 * i.val / 2 = i.val := by omega
    have e1 : (2 * i.val + 1) / 2 = i.val := by omega
    rcases Nat.lt_or_ge (a + (t' i).val) x with hlt | hge
    · exfalso
      have hd := (Nat.modEq_iff_dvd' hlt.le).1 hmod
      have := Nat.le_of_dvd (by omega) hd
      omega
    · have hd := (Nat.modEq_iff_dvd' hge).1 hmod.symm
      obtain ⟨k, hk⟩ := hd
      have hk2 : k < 2 := by
        by_contra hk2
        have h2 : 2 ≤ k := by omega
        have h3 : N * 2 ≤ N * k := Nat.mul_le_mul_left N h2
        omega
      interval_cases k
      · refine ⟨2 * i.val, by omega, a, ha, Or.inl ⟨by omega, ?_⟩⟩
        rw [e0, hval]
        omega
      · refine ⟨2 * i.val + 1, by omega, a, ha, Or.inr ⟨by omega, ?_⟩⟩
        rw [e1, hval]
        omega

lemma card_le_N {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) : (A.card : ℝ) ≤ N := by
  have h := Finset.card_le_card hA
  rw [Nat.card_Icc] at h
  exact_mod_cast (by omega : A.card ≤ N)

lemma one_le_log {N : ℕ} (hN : 3 ≤ N) : (1 : ℝ) ≤ Real.log (N : ℝ) := by
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith
theorem cov_ii : ∀ N q : ℕ, 0 < N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    2 * (N : ℝ) * (1 + Real.log (N : ℝ)) ≤ (q : ℝ) * A.card →
    ∃ (c : ℕ → Fin q) (s : Fin q → ℕ), ∀ x ∈ Finset.Icc 1 N,
      ∃ y ∈ A, y + N = x + s (c x) := by
  intro N q hN A hA hq
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNr
  have hmN := card_le_N hA
  have hm0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hNL : 0 ≤ (N : ℝ) * Real.log N := mul_nonneg (by linarith) hL
  have h2 : (q : ℝ) ≤ 2 * ((q / 2 : ℕ) : ℝ) + 1 := by
    have : q ≤ 2 * (q / 2) + 1 := by omega
    exact_mod_cast this
  have h2' := mul_le_mul_of_nonneg_right h2 hm0
  have hq1 : (N : ℝ) * Real.log N < ((q / 2 : ℕ) : ℝ) * A.card := by
    nlinarith
  have hqpos : 0 < q := by
    by_contra h
    have h0 : q = 0 := by omega
    rw [h0] at hq1
    norm_num at hq1
    linarith
  obtain ⟨τ, hτ, hcov⟩ := nf1 N A (q / 2) hN hA hq1
  choose! jf hjf using hcov
  refine ⟨fun x => ⟨jf x % q, Nat.mod_lt _ hqpos⟩,
    fun j => if j.val % 2 = 0 then N - τ (j.val / 2) else 2 * N - τ (j.val / 2), ?_⟩
  intro x hx
  obtain ⟨hj, y, hy, h⟩ := hjf x hx
  have hjq : jf x % q = jf x := Nat.mod_eq_of_lt (by omega)
  have hτj := hτ (jf x / 2)
  refine ⟨y, hy, ?_⟩
  show y + N = x + (if (jf x % q) % 2 = 0 then N - τ ((jf x % q) / 2)
    else 2 * N - τ ((jf x % q) / 2))
  rw [hjq]
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [if_pos h0]
    omega
  · rw [if_neg (by omega)]
    omega
theorem cov_viii : ∀ᶠ L : ℕ in Filter.atTop, ∀ (t : ℕ) (T : Finset ℕ), T ⊆ Finset.Ioc t (t + L) →
    (L : ℝ) < Real.log (L : ℝ) ^ (2 : ℕ) * T.card →
    ∃ (r : ℕ) (s : Fin r → ℕ), (r : ℝ) ≤ Real.log (L : ℝ) ^ (4 : ℕ) ∧
      ∀ x ∈ Finset.Icc 1 L, ∃ j : Fin r, ∃ y ∈ T, y + L = t + x + s j := by
  have hlog : ∀ᶠ L : ℕ in Filter.atTop, (3 : ℝ) ≤ Real.log (L : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 3
  filter_upwards [hlog, Filter.eventually_ge_atTop 1] with L hl hL1 t T hT hTL
  obtain ⟨A, hAdef⟩ : ∃ A : Finset ℕ, A = T.image (fun y => y - t) := ⟨_, rfl⟩
  have hA : A ⊆ Finset.Icc 1 L := by
    intro a ha
    rw [hAdef] at ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha
    have := Finset.mem_Ioc.1 (hT hy)
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hcard : A.card = T.card := by
    rw [hAdef]
    apply Finset.card_image_of_injOn
    intro y hy z hz hyz
    have h1 := Finset.mem_Ioc.1 (hT hy)
    have h2 := Finset.mem_Ioc.1 (hT hz)
    simp only at hyz
    omega
  have hmL : (T.card : ℝ) ≤ L := by
    rw [← hcard]
    exact card_le_N hA
  have hm0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  have hLr : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ Real.log (L : ℝ) ^ (4 : ℕ) := by positivity
  have hq1 : Real.log (L : ℝ) ^ (4 : ℕ) - 1 < (⌊Real.log (L : ℝ) ^ (4 : ℕ)⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (Real.log (L : ℝ) ^ (4 : ℕ))
    linarith
  have hq2 : (⌊Real.log (L : ℝ) ^ (4 : ℕ)⌋₊ : ℝ) ≤ Real.log (L : ℝ) ^ (4 : ℕ) := Nat.floor_le hq0
  have hkey : 2 * (L : ℝ) * (1 + Real.log (L : ℝ)) ≤
      (⌊Real.log (L : ℝ) ^ (4 : ℕ)⌋₊ : ℝ) * A.card := by
    rw [hcard]
    have h1 : (Real.log (L : ℝ) ^ (4 : ℕ) - 1) * (T.card : ℝ) ≤
        (⌊Real.log (L : ℝ) ^ (4 : ℕ)⌋₊ : ℝ) * T.card := mul_le_mul_of_nonneg_right hq1.le hm0
    have h2 : (L : ℝ) * (Real.log (L : ℝ) ^ (2 : ℕ) - 1) ≤
        (Real.log (L : ℝ) ^ (4 : ℕ) - 1) * (T.card : ℝ) := by
      nlinarith [mul_nonneg (sq_nonneg (Real.log (L : ℝ))) (sub_nonneg.2 hTL.le)]
    have h3 : 2 * (L : ℝ) * (1 + Real.log (L : ℝ)) ≤ L * (Real.log (L : ℝ) ^ (2 : ℕ) - 1) := by
      nlinarith [mul_nonneg hLr (mul_nonneg (sub_nonneg.2 hl)
        (by linarith : (0 : ℝ) ≤ Real.log (L : ℝ) + 1))]
    linarith
  obtain ⟨c, s, hcs⟩ := cov_ii L _ (by omega) A hA hkey
  refine ⟨_, s, hq2, fun x hx => ?_⟩
  obtain ⟨a, ha, hax⟩ := hcs x hx
  rw [hAdef] at ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha
  have h1 := Finset.mem_Ioc.1 (hT hy)
  exact ⟨c x, y, hy, by omega⟩
end E142Cov

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R2.H1 :=
  E142Cov.cov_viii
