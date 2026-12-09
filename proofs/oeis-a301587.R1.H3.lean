-- Credit: @longvvy

import OMAReductions.R_oeis_a301587_R1

open Finset

namespace OMA_A301587_R1_H3

/-! ### Part 1: Counting multiples in an interval -/

private lemma card_dvd_sub_one_Ioc {X d : ℕ} (hX : 1 ≤ X) (hd : 0 < d) :
    ((Finset.Ioc X (2 * X)).filter (fun p => d ∣ p - 1)).card ≤ X / d + 1 := by
  let k₀ := (X + d - 1) / d
  let S := (Finset.Ioc X (2 * X)).filter (fun p => d ∣ p - 1)
  have hcard : S.card ≤ (Finset.Ico k₀ (k₀ + X / d + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun p => (p - 1) / d)
    · intro p hp
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hp
      rcases hp with ⟨⟨hXp, hp2X⟩, hdvd⟩
      have hmul : d * ((p - 1) / d) = p - 1 := Nat.mul_div_cancel' hdvd
      have hdk0_ge : X ≤ d * k₀ := by
        have hdiv := Nat.div_add_mod (X + d - 1) d
        have hmod := Nat.mod_lt (X + d - 1) hd
        dsimp only [k₀]
        omega
      have hdk0_le : d * k₀ ≤ X + d - 1 := by
        dsimp only [k₀]
        exact Nat.mul_div_le (X + d - 1) d
      have hk0_le : k₀ ≤ (p - 1) / d := by
        by_contra hlt
        have hle : (p - 1) / d + 1 ≤ k₀ := by omega
        have h1 : d * ((p - 1) / d + 1) ≤ d * k₀ := Nat.mul_le_mul_left d hle
        rw [Nat.mul_add, mul_one, hmul] at h1
        omega
      have hdiff : d * ((p - 1) / d - k₀) < X := by
        rw [Nat.mul_sub, hmul]
        omega
      have hdiff_le : (p - 1) / d - k₀ < X / d + 1 := by
        have hlt : (p - 1) / d - k₀ ≤ X / d := by
          by_contra hgt
          have h1 : X / d + 1 ≤ (p - 1) / d - k₀ := by omega
          have h2 : d * (X / d + 1) ≤ d * ((p - 1) / d - k₀) := Nat.mul_le_mul_left d h1
          have hdiv := Nat.div_add_mod X d
          have hmod := Nat.mod_lt X hd
          rw [Nat.mul_add, mul_one] at h2
          omega
        omega
      rw [Finset.mem_coe, Finset.mem_Ico]
      dsimp only
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hp₁ hp₂
      dsimp only at heq
      have h1 : d * ((p₁ - 1) / d) = p₁ - 1 := Nat.mul_div_cancel' hp₁.2
      have h2 : d * ((p₂ - 1) / d) = p₂ - 1 := Nat.mul_div_cancel' hp₂.2
      have hsub : p₁ - 1 = p₂ - 1 := by rw [← h1, ← h2, heq]
      omega
  have hico : (Finset.Ico k₀ (k₀ + X / d + 1)).card = X / d + 1 := by
    rw [Nat.card_Ico, add_assoc, Nat.add_sub_cancel_left]
  rw [hico] at hcard
  exact hcard

private lemma card_dvd_mul_Ioc_real {X m d : ℕ} (hX : 1 ≤ X) (hm : 0 < m) (hd : 0 < d) :
    (((Finset.Ioc X (2 * X)).filter (fun p => d ∣ m * (p - 1))).card : ℝ) ≤
      (m : ℝ) * (X : ℝ) / (d : ℝ) + 1 := by
  let g := Nat.gcd d m
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m hd
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d m
  have hg_dvd_m : g ∣ m := Nat.gcd_dvd_right d m
  let d' := d / g
  let m' := m / g
  have hd_eq : g * d' = d := Nat.mul_div_cancel' hg_dvd_d
  have hm_eq : g * m' = m := Nat.mul_div_cancel' hg_dvd_m
  have hd'_pos : 0 < d' := Nat.div_pos (Nat.le_of_dvd hd hg_dvd_d) hg_pos
  have hcop : Nat.Coprime d' m' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hfilt :
      (Finset.Ioc X (2 * X)).filter (fun p => d ∣ m * (p - 1)) =
        (Finset.Ioc X (2 * X)).filter (fun p => d' ∣ p - 1) := by
    ext p
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    constructor
    · intro h
      rw [← hd_eq, ← hm_eq, mul_assoc] at h
      have h1 : d' ∣ m' * (p - 1) := Nat.dvd_of_mul_dvd_mul_left hg_pos h
      exact hcop.dvd_of_dvd_mul_left h1
    · intro h
      rw [← hd_eq, ← hm_eq, mul_assoc]
      exact Nat.mul_dvd_mul_left g (dvd_mul_of_dvd_right h m')
  rw [hfilt]
  have hnat : ((Finset.Ioc X (2 * X)).filter (fun p => d' ∣ p - 1)).card ≤ X / d' + 1 :=
    card_dvd_sub_one_Ioc hX hd'_pos
  have hcast :
      (((Finset.Ioc X (2 * X)).filter (fun p => d' ∣ p - 1)).card : ℝ) ≤ ((X / d' : ℕ) : ℝ) + 1 := by
    exact_mod_cast hnat
  have hdiv_le : ((X / d' : ℕ) : ℝ) ≤ (X : ℝ) / (d' : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < d')]
    exact_mod_cast Nat.div_mul_le_self X d'
  have hg_le_m : (g : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_dvd hm hg_dvd_m
  have hfrac : (X : ℝ) / (d' : ℝ) ≤ (m : ℝ) * (X : ℝ) / (d : ℝ) := by
    have hd_cast : (d : ℝ) = (g : ℝ) * (d' : ℝ) := by exact_mod_cast hd_eq.symm
    rw [hd_cast, le_div_iff₀ (by positivity : (0 : ℝ) < (g : ℝ) * (d' : ℝ))]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (d' : ℝ))]
    have hmul : (X : ℝ) * (g : ℝ) ≤ (m : ℝ) * (X : ℝ) := by nlinarith
    nlinarith
  linarith

/-! ### Part 2: Finite telescoping bounds for geometric and inverse-square sums -/

private lemma sum_inv_pow_Ico_le {q : ℕ} (hq : 2 ≤ q) (E : ℕ) :
    ∑ e ∈ Finset.Ico 1 E, (1 : ℝ) / ((q : ℝ) ^ e) ≤ 1 / ((q : ℝ) - 1) := by
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  rw [le_div_iff₀ hq1]
  rw [Finset.sum_mul]
  have htele :
      ∀ n : ℕ, ∑ e ∈ Finset.Ico 1 (n + 1), (1 : ℝ) / ((q : ℝ) ^ e) * ((q : ℝ) - 1) =
        1 - 1 / ((q : ℝ) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show Finset.Ico 1 (n + 1 + 1) = insert (n + 1) (Finset.Ico 1 (n + 1)) by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp), ih]
      have hterm :
          (1 : ℝ) / ((q : ℝ) ^ (n + 1)) * ((q : ℝ) - 1) =
            1 / ((q : ℝ) ^ n) - 1 / ((q : ℝ) ^ (n + 1)) := by
        rw [pow_succ]
        field_simp
      linarith
  cases E with
  | zero => simp
  | succ n =>
    rw [htele n]
    have : (0 : ℝ) ≤ 1 / ((q : ℝ) ^ n) := by positivity
    linarith

private lemma sum_inv_two_pow_range_le (k : ℕ) :
    ∑ j ∈ Finset.range k, (1 : ℝ) / ((2 : ℝ) ^ j) ≤ 2 := by
  have htele :
      ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 : ℝ) / ((2 : ℝ) ^ j) = 2 - 2 / ((2 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      field_simp
      ring
  rw [htele k]
  have : (0 : ℝ) ≤ 2 / ((2 : ℝ) ^ k) := by positivity
  linarith

private lemma sum_inv_sq_pred_Ico_le {B Q : ℕ} (hB : 3 ≤ B) :
    ∑ q ∈ Finset.Ico (B + 1) Q, (1 : ℝ) / (((q : ℝ) - 1) ^ 2) ≤ 1 / ((B : ℝ) - 1) := by
  have hstep :
      ∀ q ∈ Finset.Ico (B + 1) Q,
        (1 : ℝ) / (((q : ℝ) - 1) ^ 2) ≤ 1 / ((q : ℝ) - 2) - 1 / ((q : ℝ) - 1) := by
    intro q hq
    rw [Finset.mem_Ico] at hq
    have hq2 : (0 : ℝ) < (q : ℝ) - 2 := by
      have : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 4 ≤ q by omega)
      linarith
    have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have heq :
        (1 : ℝ) / ((q : ℝ) - 2) - 1 / ((q : ℝ) - 1) =
          1 / (((q : ℝ) - 2) * ((q : ℝ) - 1)) := by
      field_simp
      ring
    rw [heq]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have htele :
      ∀ n : ℕ,
        ∑ q ∈ Finset.Ico (B + 1) (B + 1 + n), (1 / ((q : ℝ) - 2) - 1 / ((q : ℝ) - 1)) =
          1 / ((B : ℝ) - 1) - 1 / ((B : ℝ) + (n : ℝ) - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show Finset.Ico (B + 1) (B + 1 + (n + 1)) =
        insert (B + 1 + n) (Finset.Ico (B + 1) (B + 1 + n)) by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp), ih]
      push_cast
      ring
  calc
    ∑ q ∈ Finset.Ico (B + 1) Q, (1 : ℝ) / (((q : ℝ) - 1) ^ 2)
      ≤ ∑ q ∈ Finset.Ico (B + 1) Q, (1 / ((q : ℝ) - 2) - 1 / ((q : ℝ) - 1)) :=
        Finset.sum_le_sum hstep
    _ ≤ 1 / ((B : ℝ) - 1) := by
        by_cases hBQ : B + 1 ≤ Q
        · have hQ : Q = B + 1 + (Q - (B + 1)) := by omega
          rw [hQ, htele]
          have hpos : (0 : ℝ) ≤ 1 / ((B : ℝ) + ((Q - (B + 1) : ℕ) : ℝ) - 1) := by
            have hB3 : (3 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
            have hQ0 : (0 : ℝ) ≤ ((Q - (B + 1) : ℕ) : ℝ) := by positivity
            exact div_nonneg zero_le_one (by linarith)
          linarith
        · have hempty : Finset.Ico (B + 1) Q = ∅ := Finset.Ico_eq_empty (by omega)
          rw [hempty, Finset.sum_empty]
          have hB3 : (3 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
          exact div_nonneg zero_le_one (by linarith)

/-! ### Part 3: Main reciprocal-sum and growth bounds -/

private lemma cube_le_two_pow {k : ℕ} (hk : 10 ≤ k) : k ^ 3 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ' 2 k]
    have hstep : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
      have h1 : 3 * k ^ 2 + 3 * k + 1 ≤ k ^ 3 := by
        have hk2 : 4 * k ≤ k ^ 2 := by nlinarith
        nlinarith
      nlinarith
    exact le_trans hstep (Nat.mul_le_mul_left 2 ih)

private lemma sum_recip_Pset_le {Y Qmax Emax : ℕ} (hY : 16 ≤ Y) :
    let B := Y.sqrt
    let Pset := ((Finset.Ico 2 Qmax) ×ˢ (Finset.Ico 1 Emax)).filter
      (fun pe => Y < pe.1 ^ pe.2 * (pe.1 - 1))
    ∑ pe ∈ Pset, (1 : ℝ) / ((pe.1 ^ pe.2 * (pe.1 - 1) : ℕ) : ℝ) ≤ 3 / ((B : ℝ) - 1) := by
  intro B Pset
  have hB4 : 4 ≤ B := Nat.le_sqrt.mpr (by omega)
  have hBsq : B * B ≤ Y := Nat.sqrt_le Y
  have hB1_pos : (0 : ℝ) < (B : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB4
    linarith
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by positivity
  let f : ℕ × ℕ → ℝ := fun pe => 1 / ((pe.1 ^ pe.2 * (pe.1 - 1) : ℕ) : ℝ)
  have hf_nn : ∀ pe, 0 ≤ f pe := fun pe => by dsimp only [f]; positivity
  let P_hi := Pset.filter (fun pe => B < pe.1)
  let P_lo := Pset.filter (fun pe => ¬ B < pe.1)
  have hsplit : ∑ pe ∈ Pset, f pe = (∑ pe ∈ P_hi, f pe) + (∑ pe ∈ P_lo, f pe) := by
    exact (Finset.sum_filter_add_sum_filter_not Pset (fun pe => B < pe.1) f).symm
  have hhi : ∑ pe ∈ P_hi, f pe ≤ 1 / ((B : ℝ) - 1) := by
    have hsub : P_hi ⊆ Finset.Ico (B + 1) Qmax ×ˢ Finset.Ico 1 Emax := by
      intro pe hpe
      simp only [P_hi, Pset, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hpe ⊢
      omega
    calc
      ∑ pe ∈ P_hi, f pe
        ≤ ∑ pe ∈ Finset.Ico (B + 1) Qmax ×ˢ Finset.Ico 1 Emax, f pe :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun pe _ _ => hf_nn pe)
      _ = ∑ q ∈ Finset.Ico (B + 1) Qmax, ∑ e ∈ Finset.Ico 1 Emax, f (q, e) :=
          Finset.sum_product _ _ _
      _ ≤ ∑ q ∈ Finset.Ico (B + 1) Qmax, (1 : ℝ) / (((q : ℝ) - 1) ^ 2) := by
          apply Finset.sum_le_sum
          intro q hq
          rw [Finset.mem_Ico] at hq
          have hq2 : 2 ≤ q := by omega
          have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
            linarith
          have hrew :
              ∑ e ∈ Finset.Ico 1 Emax, f (q, e) =
                (1 / ((q : ℝ) - 1)) * ∑ e ∈ Finset.Ico 1 Emax, (1 : ℝ) / ((q : ℝ) ^ e) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro e _
            dsimp only [f]
            have hcast : (((q ^ e * (q - 1) : ℕ) : ℝ)) = (q : ℝ) ^ e * ((q : ℝ) - 1) := by
              rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
            rw [hcast, one_div_mul_one_div, mul_comm]
          rw [hrew]
          have hgeo := sum_inv_pow_Ico_le hq2 Emax
          calc
            (1 / ((q : ℝ) - 1)) * ∑ e ∈ Finset.Ico 1 Emax, (1 : ℝ) / ((q : ℝ) ^ e)
              ≤ (1 / ((q : ℝ) - 1)) * (1 / ((q : ℝ) - 1)) :=
                mul_le_mul_of_nonneg_left hgeo (by positivity)
            _ = 1 / (((q : ℝ) - 1) ^ 2) := by rw [one_div_mul_one_div, sq]
      _ ≤ 1 / ((B : ℝ) - 1) := sum_inv_sq_pred_Ico_le (by omega)
  have hlo : ∑ pe ∈ P_lo, f pe ≤ 2 / ((B : ℝ) - 1) := by
    let g : ℕ → Finset ℕ := fun q => (Finset.Ico 1 Emax).filter (fun e => Y < q ^ e * (q - 1))
    have hsub : P_lo ⊆ ((Finset.Icc 2 B).sigma g).image (fun p => (p.1, p.2)) := by
      intro pe hpe
      simp only [P_lo, Pset, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hpe
      rw [Finset.mem_image]
      refine ⟨⟨pe.1, pe.2⟩, ?_, rfl⟩
      rw [Finset.mem_sigma, Finset.mem_Icc]
      dsimp only
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      simp only [g, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨hpe.1.1.2.1, hpe.1.1.2.2⟩, hpe.1.2⟩
    have hinj : ∀ a ∈ (Finset.Icc 2 B).sigma g, ∀ b ∈ (Finset.Icc 2 B).sigma g,
        (a.1, a.2) = (b.1, b.2) → a = b := by
      rintro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
    have heach_q : ∀ q ∈ Finset.Icc 2 B, ∑ e ∈ g q, f (q, e) ≤ 2 / (Y : ℝ) := by
      intro q hq
      rw [Finset.mem_Icc] at hq
      by_cases hne : (g q).Nonempty
      · let e0 := (g q).min' hne
        have he0_mem : e0 ∈ g q := Finset.min'_mem (g q) hne
        have he0_gt : Y < q ^ e0 * (q - 1) := (Finset.mem_filter.mp he0_mem).2
        have hterm_le : ∀ e ∈ g q, f (q, e) ≤ (1 / (Y : ℝ)) * (1 / ((2 : ℝ) ^ (e - e0))) := by
          intro e he
          have he0_le : e0 ≤ e := Finset.min'_le (g q) e he
          dsimp only [f]
          have hpow : q ^ e = q ^ (e - e0) * q ^ e0 := by
            rw [← pow_add, Nat.sub_add_cancel he0_le]
          have h2pow : 2 ^ (e - e0) ≤ q ^ (e - e0) := Nat.pow_le_pow_left hq.1 _
          have hnat : 2 ^ (e - e0) * Y ≤ q ^ e * (q - 1) := by
            calc
              2 ^ (e - e0) * Y ≤ q ^ (e - e0) * Y := Nat.mul_le_mul_right Y h2pow
              _ ≤ q ^ (e - e0) * (q ^ e0 * (q - 1)) := Nat.mul_le_mul_left _ he0_gt.le
              _ = q ^ e * (q - 1) := by rw [hpow, mul_assoc]
          have hcast : ((2 : ℝ) ^ (e - e0)) * (Y : ℝ) ≤ ((q ^ e * (q - 1) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          calc
            1 / ((q ^ e * (q - 1) : ℕ) : ℝ)
              ≤ 1 / (((2 : ℝ) ^ (e - e0)) * (Y : ℝ)) :=
                one_div_le_one_div_of_le (by positivity) hcast
            _ = (1 / (Y : ℝ)) * (1 / ((2 : ℝ) ^ (e - e0))) := by ring
        have hsum_img :
            ∑ e ∈ g q, (1 : ℝ) / ((2 : ℝ) ^ (e - e0)) ≤
              ∑ j ∈ Finset.range Emax, (1 : ℝ) / ((2 : ℝ) ^ j) := by
          have himg :
              ∑ e ∈ g q, (1 : ℝ) / ((2 : ℝ) ^ (e - e0)) =
                ∑ j ∈ (g q).image (fun e => e - e0), (1 : ℝ) / ((2 : ℝ) ^ j) := by
            symm
            apply Finset.sum_image
            intro a ha b hb hab
            dsimp only at hab
            have ha0 : e0 ≤ a := Finset.min'_le (g q) a ha
            have hb0 : e0 ≤ b := Finset.min'_le (g q) b hb
            omega
          rw [himg]
          apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨e, he, rfl⟩
          have he_lt : e < Emax := (Finset.mem_Ico.mp (Finset.mem_filter.mp he).1).2
          rw [Finset.mem_range]
          omega
        calc
          ∑ e ∈ g q, f (q, e)
            ≤ ∑ e ∈ g q, (1 / (Y : ℝ)) * (1 / ((2 : ℝ) ^ (e - e0))) :=
              Finset.sum_le_sum hterm_le
          _ = (1 / (Y : ℝ)) * ∑ e ∈ g q, (1 : ℝ) / ((2 : ℝ) ^ (e - e0)) := by
              rw [Finset.mul_sum]
          _ ≤ (1 / (Y : ℝ)) * ∑ j ∈ Finset.range Emax, (1 : ℝ) / ((2 : ℝ) ^ j) :=
              mul_le_mul_of_nonneg_left hsum_img (by positivity)
          _ ≤ (1 / (Y : ℝ)) * 2 :=
              mul_le_mul_of_nonneg_left (sum_inv_two_pow_range_le Emax) (by positivity)
          _ = 2 / (Y : ℝ) := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        positivity
    have hcard_Icc : ((Finset.Icc 2 B).card : ℝ) ≤ (B : ℝ) := by
      rw [Nat.card_Icc]
      exact_mod_cast (show B + 1 - 2 ≤ B by omega)
    have hBY : (B : ℝ) * (2 / (Y : ℝ)) ≤ 2 / ((B : ℝ) - 1) := by
      have hBsq_r : (B : ℝ) * (B : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hBsq
      have h1 : (B : ℝ) * (2 / (Y : ℝ)) ≤ 2 / (B : ℝ) := by
        rw [mul_div_assoc', div_le_div_iff₀ hY_pos hB_pos]
        nlinarith
      have h2 : (2 : ℝ) / (B : ℝ) ≤ 2 / ((B : ℝ) - 1) := by
        rw [div_le_div_iff₀ hB_pos hB1_pos]
        linarith
      linarith
    calc
      ∑ pe ∈ P_lo, f pe
        ≤ ∑ pe ∈ ((Finset.Icc 2 B).sigma g).image (fun p => (p.1, p.2)), f pe :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun pe _ _ => hf_nn pe)
      _ = ∑ p ∈ (Finset.Icc 2 B).sigma g, f (p.1, p.2) :=
          Finset.sum_image (fun a ha b hb h => hinj a ha b hb h)
      _ = ∑ q ∈ Finset.Icc 2 B, ∑ e ∈ g q, f (q, e) := Finset.sum_sigma _ _ _
      _ ≤ ∑ _q ∈ Finset.Icc 2 B, (2 / (Y : ℝ)) := Finset.sum_le_sum heach_q
      _ = ((Finset.Icc 2 B).card : ℝ) * (2 / (Y : ℝ)) := by simp
      _ ≤ (B : ℝ) * (2 / (Y : ℝ)) := mul_le_mul_of_nonneg_right hcard_Icc (by positivity)
      _ ≤ 2 / ((B : ℝ) - 1) := hBY
  rw [hsplit]
  have h3 : (1 : ℝ) / ((B : ℝ) - 1) + 2 / ((B : ℝ) - 1) = 3 / ((B : ℝ) - 1) := by ring
  linarith

end OMA_A301587_R1_H3

theorem OMA.solution : OMA.R_oeis_a301587_R1.H3 := by
  classical
  intro m hm ε hε
  let C : ℕ := Nat.ceil (((3 * m + 1) * (m + 3) : ℝ) / ε) + 1
  let K₀ : ℕ := max 10 ((C + 2) ^ 2)
  let Y₀ : ℕ := max (8 * m * (3 * m + 3) ^ 2 + 16) (2 ^ K₀)
  refine ⟨Y₀, fun Y hY => ?_⟩
  dsimp only
  let X : ℕ := Y ^ (m + 3)
  let S := (Finset.Ioc X (2 * X)).filter (fun p => p.Prime ∧ p % 4 = 3)
  let R := S.filter (fun p => ∃ q e : ℕ, q.Prime ∧ 0 < e ∧
    Y < q ^ e * (q - 1) ∧ q ^ e * (q - 1) ∣ m * (p - 1))
  have hY_big1 : 8 * m * (3 * m + 3) ^ 2 + 16 ≤ Y := le_trans (le_max_left _ _) hY
  have hY_pow : 2 ^ K₀ ≤ Y := le_trans (le_max_right _ _) hY
  have hY16 : 16 ≤ Y := by omega
  have hX_ge_Y4 : Y ^ 4 ≤ X := Nat.pow_le_pow_right (by omega) (by omega)
  have hX_pos : 1 ≤ X := by
    have : 1 ≤ Y ^ 4 := Nat.one_le_pow 4 Y (by omega)
    omega
  let B : ℕ := Y.sqrt
  have hB4 : 4 ≤ B := Nat.le_sqrt.mpr (by omega)
  have hBsq : B * B ≤ Y := Nat.sqrt_le Y
  have hB1_pos : (0 : ℝ) < (B : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB4
    linarith
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  let k : ℕ := Nat.log 2 Y
  have hk_ge : K₀ ≤ k := Nat.le_log_of_pow_le (by decide) hY_pow
  have hk10 : 10 ≤ k := le_trans (le_max_left _ _) hk_ge
  have hkC : (C + 2) ^ 2 ≤ k := le_trans (le_max_right _ _) hk_ge
  have h2k_le : 2 ^ k ≤ Y := Nat.pow_log_le_self 2 (by omega)
  have hY_lt_2k : Y < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) Y
  have hlogY_le : Real.log (Y : ℝ) ≤ (k + 1 : ℝ) := by
    have h1 : (Y : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hY_lt_2k.le
    have h2 : Real.log (Y : ℝ) ≤ Real.log ((2 : ℝ) ^ (k + 1)) := by
      have := Real.log_le_log (by positivity) h1
      simpa using this
    rw [Real.log_pow] at h2
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    push_cast at h2 ⊢
    nlinarith
  have hlogX_pos : 0 < Real.log (X : ℝ) := by
    apply Real.log_pos
    have : 2 ≤ Y ^ 4 := by
      calc 2 ≤ 16 ^ 4 := by decide
        _ ≤ Y ^ 4 := Nat.pow_le_pow_left hY16 4
    exact_mod_cast (show 1 < X by omega)
  have hlogX_le : Real.log (X : ℝ) ≤ ((m + 3 : ℕ) : ℝ) * (k + 1 : ℝ) := by
    have hcast : (X : ℝ) = (Y : ℝ) ^ (m + 3) := by exact_mod_cast rfl
    rw [hcast, Real.log_pow]
    exact mul_le_mul_of_nonneg_left hlogY_le (by positivity)
  let Qmax : ℕ := (4 * m * X).sqrt + 1
  let Emax : ℕ := Nat.log 2 (2 * m * X) + 1
  let Pset := ((Finset.Ico 2 Qmax) ×ˢ (Finset.Ico 1 Emax)).filter
    (fun pe => Y < pe.1 ^ pe.2 * (pe.1 - 1))
  have hR_sub :
      R ⊆ Pset.biUnion (fun pe =>
        (Finset.Ioc X (2 * X)).filter (fun p => pe.1 ^ pe.2 * (pe.1 - 1) ∣ m * (p - 1))) := by
    intro p hp
    simp only [R, S, Finset.mem_filter, Finset.mem_Ioc] at hp
    rcases hp with ⟨⟨⟨hXp, hp2X⟩, _, _⟩, q, e, hq, he, hgt, hdvd⟩
    have hq2 : 2 ≤ q := hq.two_le
    have hmp_pos : 0 < m * (p - 1) := Nat.mul_pos hm (by omega)
    have hmp_le : m * (p - 1) ≤ 2 * m * X := by
      calc
        m * (p - 1) ≤ m * (2 * X) := Nat.mul_le_mul_left m (by omega)
        _ = 2 * m * X := by ring
    have hd_le : q ^ e * (q - 1) ≤ 2 * m * X := le_trans (Nat.le_of_dvd hmp_pos hdvd) hmp_le
    have hq_sq : q * q ≤ 4 * m * X := by
      have h1 : q * q ≤ 2 * (q * (q - 1)) := by
        zify [show 1 ≤ q by omega]
        nlinarith only [show (2 : ℤ) ≤ (q : ℤ) by omega]
      have h2 : q * (q - 1) ≤ q ^ e * (q - 1) :=
        Nat.mul_le_mul_right (q - 1) (le_trans (by simp) (Nat.pow_le_pow_right (by omega) he))
      nlinarith only [h1, h2, hd_le]
    have hq_lt : q < Qmax := by
      have : q ≤ (4 * m * X).sqrt := Nat.le_sqrt.mpr hq_sq
      dsimp only [Qmax]; omega
    have he_lt : e < Emax := by
      have h2e : 2 ^ e ≤ 2 * m * X := by
        calc
          2 ^ e ≤ q ^ e := Nat.pow_le_pow_left hq2 e
          _ = q ^ e * 1 := (mul_one _).symm
          _ ≤ q ^ e * (q - 1) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ 2 * m * X := hd_le
      have : e ≤ Nat.log 2 (2 * m * X) := Nat.le_log_of_pow_le (by decide) h2e
      dsimp only [Emax]; omega
    rw [Finset.mem_biUnion]
    refine ⟨(q, e), ?_, ?_⟩
    · simp only [Pset, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
      exact ⟨⟨⟨hq2, hq_lt⟩, ⟨he, he_lt⟩⟩, hgt⟩
    · simp only [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hXp, hp2X⟩, hdvd⟩
  have hR_card :
      (R.card : ℝ) ≤
        (m : ℝ) * (X : ℝ) * (∑ pe ∈ Pset, (1 : ℝ) / ((pe.1 ^ pe.2 * (pe.1 - 1) : ℕ) : ℝ)) +
          (Pset.card : ℝ) := by
    have h1 :
        R.card ≤ ∑ pe ∈ Pset,
          ((Finset.Ioc X (2 * X)).filter (fun p => pe.1 ^ pe.2 * (pe.1 - 1) ∣ m * (p - 1))).card :=
      le_trans (Finset.card_le_card hR_sub) Finset.card_biUnion_le
    have h2 :
        (R.card : ℝ) ≤ ∑ pe ∈ Pset,
          (((Finset.Ioc X (2 * X)).filter (fun p => pe.1 ^ pe.2 * (pe.1 - 1) ∣ m * (p - 1))).card : ℝ) := by
      exact_mod_cast h1
    have h3 :
        ∑ pe ∈ Pset,
            (((Finset.Ioc X (2 * X)).filter (fun p => pe.1 ^ pe.2 * (pe.1 - 1) ∣ m * (p - 1))).card : ℝ) ≤
          ∑ pe ∈ Pset, ((m : ℝ) * (X : ℝ) / ((pe.1 ^ pe.2 * (pe.1 - 1) : ℕ) : ℝ) + 1) := by
      apply Finset.sum_le_sum
      intro pe hpe
      have hgt : Y < pe.1 ^ pe.2 * (pe.1 - 1) := (Finset.mem_filter.mp hpe).2
      exact OMA_A301587_R1_H3.card_dvd_mul_Ioc_real hX_pos hm (by omega)
    have h4 :
        ∑ pe ∈ Pset, ((m : ℝ) * (X : ℝ) / ((pe.1 ^ pe.2 * (pe.1 - 1) : ℕ) : ℝ) + 1) =
          (m : ℝ) * (X : ℝ) * (∑ pe ∈ Pset, (1 : ℝ) / ((pe.1 ^ pe.2 * (pe.1 - 1) : ℕ) : ℝ)) +
            (Pset.card : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro pe _; ring
    linarith
  have hrecip := OMA_A301587_R1_H3.sum_recip_Pset_le (Qmax := Qmax) (Emax := Emax) hY16
  -- Bound Pset.card ≤ X / (B - 1)
  have hPset_card : (Pset.card : ℝ) ≤ (X : ℝ) / ((B : ℝ) - 1) := by
    have hcard_le : Pset.card ≤ Qmax * Emax := by
      have hsub : Pset ⊆ Finset.Ico 2 Qmax ×ˢ Finset.Ico 1 Emax := Finset.filter_subset _ _
      calc
        Pset.card ≤ (Finset.Ico 2 Qmax ×ˢ Finset.Ico 1 Emax).card := Finset.card_le_card hsub
        _ = (Qmax - 2) * (Emax - 1) := by simp [Nat.card_Ico]
        _ ≤ Qmax * Emax := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    have hQsq : Qmax * Qmax ≤ 8 * m * X := by
      let s := (4 * m * X).sqrt
      have hs3 : 3 ≤ s := by
        apply Nat.le_sqrt.mpr
        have hY4 : 16 ^ 4 ≤ X := le_trans (Nat.pow_le_pow_left hY16 4) hX_ge_Y4
        have : 1 ≤ m := hm
        nlinarith only [hY4, this]
      have hssq : s * s ≤ 4 * m * X := Nat.sqrt_le _
      have h2s : (s + 1) * (s + 1) ≤ 2 * (s * s) := by nlinarith only [hs3]
      dsimp only [Qmax]
      nlinarith only [h2s, hssq]
    have hk1_le_B : k + 1 ≤ B := by
      apply Nat.le_sqrt.mpr
      have hsq : (k + 1) * (k + 1) ≤ k ^ 3 := by nlinarith only [hk10]
      exact le_trans hsq (le_trans (OMA_A301587_R1_H3.cube_le_two_pow hk10) h2k_le)
    have hEmax_le : Emax ≤ (3 * m + 3) * B := by
      have hlt : 2 * m * X < 2 ^ (2 * m + (m + 3) * (k + 1)) := by
        have h1 : 2 * m < 2 ^ (2 * m) := Nat.lt_two_pow_self
        have h2 : X < 2 ^ ((m + 3) * (k + 1)) := by
          calc
            X = Y ^ (m + 3) := rfl
            _ < (2 ^ (k + 1)) ^ (m + 3) := Nat.pow_lt_pow_left hY_lt_2k (by omega)
            _ = 2 ^ ((m + 3) * (k + 1)) := by rw [← pow_mul, Nat.mul_comm]
        rw [pow_add]
        exact Nat.mul_lt_mul'' h1 h2
      have hlog : Nat.log 2 (2 * m * X) < 2 * m + (m + 3) * (k + 1) :=
        Nat.log_lt_of_lt_pow (by positivity) hlt
      have hE0 : Emax ≤ 2 * m + (m + 3) * (k + 1) := by dsimp only [Emax]; omega
      have hmul1 : (m + 3) * (k + 1) ≤ (m + 3) * B := Nat.mul_le_mul_left _ hk1_le_B
      have hmul2 : 2 * m ≤ 2 * m * B := Nat.le_mul_of_pos_right _ (by omega)
      nlinarith only [hE0, hmul1, hmul2]
    have hEB : Emax * B ≤ (3 * m + 3) * Y := by
      calc
        Emax * B ≤ (3 * m + 3) * B * B := Nat.mul_le_mul_right B hEmax_le
        _ = (3 * m + 3) * (B * B) := by ring
        _ ≤ (3 * m + 3) * Y := Nat.mul_le_mul_left _ hBsq
    have hprod_sq : (Qmax * Emax * B) ^ 2 ≤ X ^ 2 := by
      have hcoef : 8 * m * (3 * m + 3) ^ 2 ≤ Y ^ 2 := by
        have hYsq : Y ≤ Y ^ 2 := by nlinarith only [hY16]
        omega
      calc
        (Qmax * Emax * B) ^ 2 = (Qmax * Qmax) * (Emax * B) ^ 2 := by ring
        _ ≤ (8 * m * X) * ((3 * m + 3) * Y) ^ 2 :=
            Nat.mul_le_mul hQsq (Nat.pow_le_pow_left hEB 2)
        _ = (8 * m * (3 * m + 3) ^ 2) * Y ^ 2 * X := by ring
        _ ≤ Y ^ 2 * Y ^ 2 * X := Nat.mul_le_mul_right X (Nat.mul_le_mul_right (Y ^ 2) hcoef)
        _ = Y ^ 4 * X := by ring
        _ ≤ X * X := Nat.mul_le_mul_right X hX_ge_Y4
        _ = X ^ 2 := by ring
    have hprod_le : Qmax * Emax * B ≤ X := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hprod_sq
    have hnat_B : Pset.card * B ≤ X := le_trans (Nat.mul_le_mul_right B hcard_le) hprod_le
    have hreal_B : (Pset.card : ℝ) * (B : ℝ) ≤ (X : ℝ) := by exact_mod_cast hnat_B
    have h1 : (Pset.card : ℝ) ≤ (X : ℝ) / (B : ℝ) := (le_div_iff₀ hB_pos).mpr hreal_B
    have h2 : (X : ℝ) / (B : ℝ) ≤ (X : ℝ) / ((B : ℝ) - 1) :=
      div_le_div_of_nonneg_left (by positivity) hB1_pos (by linarith)
    linarith
  have hR_le : (R.card : ℝ) ≤ ((3 * m + 1 : ℕ) : ℝ) * (X : ℝ) / ((B : ℝ) - 1) := by
    have h1 :
        (m : ℝ) * (X : ℝ) * (∑ pe ∈ Pset, (1 : ℝ) / ((pe.1 ^ pe.2 * (pe.1 - 1) : ℕ) : ℝ)) ≤
          (m : ℝ) * (X : ℝ) * (3 / ((B : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hrecip (by positivity)
    have hsum_eq :
        (m : ℝ) * (X : ℝ) * (3 / ((B : ℝ) - 1)) + (X : ℝ) / ((B : ℝ) - 1) =
          ((3 * m + 1 : ℕ) : ℝ) * (X : ℝ) / ((B : ℝ) - 1) := by
      push_cast; ring
    linarith
  -- Finally show (3 * m + 1) * X / (B - 1) ≤ ε * X / Real.log X
  have hCk_le_B : C * (k + 1) + 1 ≤ B := by
    apply Nat.le_sqrt.mpr
    have hC_pos : 1 ≤ C := by dsimp only [C]; omega
    have hC1_le_k : C + 1 ≤ k := by
      have : C + 1 ≤ (C + 2) ^ 2 := by nlinarith only [hC_pos]
      omega
    have hlin : C * (k + 1) + 1 ≤ (C + 2) * k := by nlinarith only [hC1_le_k, hC_pos, hk10]
    calc
      (C * (k + 1) + 1) * (C * (k + 1) + 1)
        ≤ ((C + 2) * k) * ((C + 2) * k) := Nat.mul_le_mul hlin hlin
      _ = (C + 2) ^ 2 * k ^ 2 := by ring
      _ ≤ k * k ^ 2 := Nat.mul_le_mul_right (k ^ 2) hkC
      _ = k ^ 3 := by ring
      _ ≤ 2 ^ k := OMA_A301587_R1_H3.cube_le_two_pow hk10
      _ ≤ Y := h2k_le
  have hC_ge : (((3 * m + 1) * (m + 3) : ℕ) : ℝ) / ε ≤ (C : ℝ) := by
    have h1 := Nat.le_ceil (((3 * m + 1) * (m + 3) : ℝ) / ε)
    have h2 : ((Nat.ceil (((3 * m + 1) * (m + 3) : ℝ) / ε) : ℕ) : ℝ) ≤ (C : ℝ) := by
      dsimp only [C]; push_cast; linarith
    push_cast at h1 ⊢
    linarith
  have hmul_C : (((3 * m + 1) * (m + 3) : ℕ) : ℝ) ≤ ε * (C : ℝ) := by
    have := (div_le_iff₀ hε).mp hC_ge
    linarith
  have hlog_final : ((3 * m + 1 : ℕ) : ℝ) * Real.log (X : ℝ) ≤ ε * ((B : ℝ) - 1) := by
    have hB_cast : (C : ℝ) * ((k : ℝ) + 1) ≤ (B : ℝ) - 1 := by
      have : ((C * (k + 1) + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hCk_le_B
      push_cast at this
      linarith
    calc
      ((3 * m + 1 : ℕ) : ℝ) * Real.log (X : ℝ)
        ≤ ((3 * m + 1 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) * ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hlogX_le (by positivity)
      _ = (((3 * m + 1) * (m + 3) : ℕ) : ℝ) * ((k : ℝ) + 1) := by push_cast; ring
      _ ≤ (ε * (C : ℝ)) * ((k : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hmul_C (by positivity)
      _ = ε * ((C : ℝ) * ((k : ℝ) + 1)) := by ring
      _ ≤ ε * ((B : ℝ) - 1) := mul_le_mul_of_nonneg_left hB_cast hε.le
  have hfinal : ((3 * m + 1 : ℕ) : ℝ) * (X : ℝ) / ((B : ℝ) - 1) ≤ ε * (X : ℝ) / Real.log (X : ℝ) := by
    rw [div_le_div_iff₀ hB1_pos hlogX_pos]
    have hX_r : (0 : ℝ) ≤ (X : ℝ) := by positivity
    nlinarith only [hlog_final, hX_r]
  exact le_trans hR_le hfinal
