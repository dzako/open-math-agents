import OMAStatements.S_mo_138495

-- Credit: @kent234535

/-!
# Refutation of Monsky's question on trace-zero mod-two power series (`OMA.S_mo_138495`)

We refute the statement in `OMA.S_mo_138495` at the odd prime `N = 3` using the witness
`g = G 3 * F ^ 2 ∈ PowerSeries (ZMod 2)`.

Architecture (100% elementary, self-contained):
1. Power-series substitution homomorphism `substPow m : Series →+* Series` (`x ↦ x^m`) and
   Frobenius identity `f ^ 2 = substPow 2 f` in `PowerSeries (ZMod 2)`.
2. Purely combinatorial Eisenstein involution `τ` proving `F ^ 4 + F * G 3 + (G 3) ^ 4 = 0`
   in `PowerSeries (ZMod 2)` (coefficientwise parity of `{(a, b) odd : a^2 + 3 b^2 = n}`).
3. Transcendence of `G 3` over `ZMod 2`, field isomorphism `FractionRing (Polynomial (ZMod 2)) ≃+* baseField 3`,
   irreducibility of `Y^4 + G 3 * Y + (G 3)^4` over `baseField 3` (via specializing `T ↦ 1` to
   `Y^4 + Y + 1 ∈ (ZMod 2)[Y]`), and irreducibility of `Y^3 - G 3` over `baseField 3` (via `natDegree` mod 3).
4. `traceZero 3 (G 3 * F ^ 2)` via direct diagonal trace computation in the power basis `1, F, F^2, F^3`.
5. Non-membership of `G 3 * F ^ 2` in the square/nonsquare sum: the unique nonsquare-mod-3 part is
   `b₀ = G 3 * (F ^ 2 + F(x^9) ^ 2)`, satisfying `b₀ ^ 3 = (G 3) ^ 5`; membership in `extensionField 3`
   would produce a cube root of `G 3` in a degree-4 extension of `baseField 3`, contradicting `¬ (3 ∣ 4)`.
-/

namespace OMA.P_mo_138495

open OMA.S_mo_138495
open scoped BigOperators

/-- Match the exact `Algebra (ZMod 2) SeriesField` instance used in `OMA.S_mo_138495`. -/
noncomputable local instance (priority := high) : Algebra (ZMod 2) SeriesField :=
  ((algebraMap Series SeriesField).comp PowerSeries.C).toAlgebra

@[simp] lemma inFractionField_zero : inFractionField 0 = 0 := map_zero _
@[simp] lemma inFractionField_one : inFractionField 1 = 1 := map_one _
@[simp] lemma inFractionField_add (a b : Series) :
    inFractionField (a + b) = inFractionField a + inFractionField b := map_add _ a b
@[simp] lemma inFractionField_mul (a b : Series) :
    inFractionField (a * b) = inFractionField a * inFractionField b := map_mul _ a b
@[simp] lemma inFractionField_pow (a : Series) (n : ℕ) :
    inFractionField (a ^ n) = inFractionField a ^ n := map_pow _ a n

/-! ## Section 1: Substitution Homomorphism & Characteristic-2 Frobenius on `Series` -/

lemma charTwo_series : CharP Series 2 := by
  refine charP_of_injective_ringHom (PowerSeries.C (R := ZMod 2)).injective 2

lemma two_eq_zero_series : (2 : Series) = 0 := by
  have : CharP Series 2 := charTwo_series
  exact CharP.cast_eq_zero Series 2

lemma add_self_series (f : Series) : f + f = 0 := by
  rw [← two_mul, two_eq_zero_series, zero_mul]

lemma neg_eq_self_series (f : Series) : -f = f := by
  have h := add_self_series f
  exact neg_eq_iff_add_eq_zero.mpr h

lemma sub_eq_add_series (f g : Series) : f - g = f + g := by
  rw [sub_eq_add_neg, neg_eq_self_series]

lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  rcases c with ⟨c, hc⟩
  interval_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zmod2_sq (c : ZMod 2) : c ^ 2 = c := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp

lemma zmod2_add_self (c : ZMod 2) : c + c = 0 := by
  fin_cases c <;> decide

lemma zmod2_eq_one_of_ne_zero {c : ZMod 2} (h : c ≠ 0) : c = 1 := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · exact (h rfl).elim
  · rfl

/-- Ring endomorphism `x ↦ x ^ m` on `Series = PowerSeries (ZMod 2)` for `0 < m`. -/
noncomputable def substPow (m : ℕ) (hm : 0 < m) : Series →+* Series where
  toFun f := PowerSeries.mk fun n => if m ∣ n then PowerSeries.coeff (n / m) f else 0
  map_one' := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hn : n = 0
    · subst hn; simp
    · by_cases hd : m ∣ n
      · rw [if_pos hd, if_neg hn]
        have hq : n / m ≠ 0 := by
          intro h0
          rcases hd with ⟨q, rfl⟩
          rw [Nat.mul_div_cancel_left q hm] at h0
          exact hn (by simp [h0])
        rw [if_neg hq]
      · rw [if_neg hd, if_neg hn]
  map_mul' f g := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    by_cases hd : m ∣ n
    · rcases hd with ⟨q, rfl⟩
      rw [if_pos ⟨q, rfl⟩, Nat.mul_div_cancel_left q hm]
      let emb : ℕ × ℕ ↪ ℕ × ℕ :=
        ⟨fun p => (m * p.1, m * p.2), by
          intro p₁ p₂ h
          have h1 : m * p₁.1 = m * p₂.1 := congrArg Prod.fst h
          have h2 : m * p₁.2 = m * p₂.2 := congrArg Prod.snd h
          exact Prod.ext (Nat.eq_of_mul_eq_mul_left hm h1) (Nat.eq_of_mul_eq_mul_left hm h2)⟩
      have hemb : ∀ p : ℕ × ℕ, emb p = (m * p.1, m * p.2) := fun _ => rfl
      have hsub : (Finset.HasAntidiagonal.antidiagonal q).map emb ⊆
          Finset.HasAntidiagonal.antidiagonal (m * q) := by
        intro p hp
        rcases Finset.mem_map.mp hp with ⟨⟨a, b⟩, hab, rfl⟩
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab ⊢
        rw [hemb]
        dsimp only at hab ⊢
        rw [← mul_add, hab]
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hemb]
        dsimp only
        rw [if_pos ⟨p.1, rfl⟩, if_pos ⟨p.2, rfl⟩,
          Nat.mul_div_cancel_left p.1 hm, Nat.mul_div_cancel_left p.2 hm]
      · intro p hp hnot
        by_cases h1 : m ∣ p.1
        · by_cases h2 : m ∣ p.2
          · exfalso
            apply hnot
            rcases h1 with ⟨a, ha⟩
            rcases h2 with ⟨b, hb⟩
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
            have hab : a + b = q := Nat.eq_of_mul_eq_mul_left hm (by rw [mul_add, ← ha, ← hb, hp])
            exact Finset.mem_map.mpr ⟨(a, b), Finset.HasAntidiagonal.mem_antidiagonal.mpr hab,
              Prod.ext ha.symm hb.symm⟩
          · simp [if_neg h2]
        · simp [if_neg h1]
    · rw [if_neg hd]
      symm
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases h1 : m ∣ p.1
      · by_cases h2 : m ∣ p.2
        · exact (hd (hp ▸ dvd_add h1 h2)).elim
        · simp [if_neg h2]
      · simp [if_neg h1]
  map_zero' := by
    ext n; simp
  map_add' f g := by
    ext n
    simp only [PowerSeries.coeff_mk, map_add]
    split_ifs <;> simp

lemma coeff_substPow {m : ℕ} (hm : 0 < m) (f : Series) (n : ℕ) :
    PowerSeries.coeff n (substPow m hm f) =
      if m ∣ n then PowerSeries.coeff (n / m) f else 0 := by
  simp [substPow]

lemma G_eq_substPow (N : ℕ) (hN : 0 < N) : G N = substPow N hN F := by
  ext n; simp [G, substPow]

/-- In `PowerSeries (ZMod 2)`, squaring is substitution `x ↦ x ^ 2`. -/
lemma sq_eq_substPow_two (f : Series) : f ^ 2 = substPow 2 (by omega) f := by
  ext n
  rw [sq, PowerSeries.coeff_mul, coeff_substPow]
  let S := Finset.HasAntidiagonal.antidiagonal n
  let S_lt := S.filter (fun p => p.1 < p.2)
  let S_gt := S.filter (fun p => p.2 < p.1)
  let S_eq := S.filter (fun p => p.1 = p.2)
  have hpart : S = S_eq ∪ (S_lt ∪ S_gt) := by
    ext p
    simp only [S_eq, S_lt, S_gt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inr (Or.inl ⟨hp, h⟩)
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr (Or.inr ⟨hp, h⟩)
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hd1 : Disjoint S_eq (S_lt ∪ S_gt) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have heq := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with h | h
    · exact absurd heq (ne_of_lt (Finset.mem_filter.mp h).2)
    · exact absurd heq (ne_of_gt (Finset.mem_filter.mp h).2)
  have hd2 : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hswap : ∑ p ∈ S_gt, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f =
      ∑ p ∈ S_lt, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f := by
    refine Finset.sum_bij (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      have hlt := (Finset.mem_filter.mp hp).2
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpS
      exact Finset.mem_filter.mpr
        ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp; omega), hlt⟩
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      have hlt := (Finset.mem_filter.mp hp).2
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpS
      exact ⟨p.swap,
        Finset.mem_filter.mpr
          ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp; omega), hlt⟩,
        Prod.swap_swap p⟩
    · intro p _; simp [mul_comm]
  change ∑ p ∈ S, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f = _
  rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, hswap, zmod2_add_self, add_zero]
  by_cases hd : 2 ∣ n
  · rcases hd with ⟨k, rfl⟩
    have hSeq : S_eq = {(k, k)} := by
      ext p
      simp only [S_eq, S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hsum, heq⟩; exact Prod.ext (by omega) (by omega)
      · rintro rfl; exact ⟨by omega, rfl⟩
    rw [hSeq, Finset.sum_singleton, ← sq, zmod2_sq, if_pos ⟨k, rfl⟩,
      Nat.mul_div_cancel_left k (by omega)]
  · have hSeq : S_eq = ∅ := by
      ext p
      simp only [S_eq, S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.notMem_empty, iff_false]
      rintro ⟨hsum, heq⟩
      exact hd ⟨p.1, by omega⟩
    rw [hSeq, Finset.sum_empty, if_neg hd]

lemma pow_four_eq_substPow_four (f : Series) : f ^ 4 = substPow 4 (by omega) f := by
  have h4 : f ^ 4 = (f ^ 2) ^ 2 := by ring
  rw [h4, sq_eq_substPow_two, sq_eq_substPow_two]
  ext n
  simp only [coeff_substPow]
  by_cases h4d : 4 ∣ n
  · rcases h4d with ⟨q, rfl⟩
    have h2 : 2 ∣ 4 * q := ⟨2 * q, by ring⟩
    have h2' : 2 ∣ (4 * q) / 2 := ⟨q, by omega⟩
    rw [if_pos h2, if_pos h2', if_pos ⟨q, rfl⟩]
    exact congrArg (fun k => PowerSeries.coeff k f) (Nat.div_div_eq_div_mul (4 * q) 2 2)
  · rw [if_neg h4d]
    by_cases h2 : 2 ∣ n
    · rw [if_pos h2]
      have h2' : ¬(2 ∣ n / 2) := by
        intro ⟨q, hq⟩
        exact h4d ⟨q, by omega⟩
      rw [if_neg h2']
    · rw [if_neg h2]

lemma add_pow_two_series (f g : Series) : (f + g) ^ 2 = f ^ 2 + g ^ 2 := by
  rw [sq_eq_substPow_two, sq_eq_substPow_two, sq_eq_substPow_two, map_add]

lemma add_pow_four_series (f g : Series) : (f + g) ^ 4 = f ^ 4 + g ^ 4 := by
  rw [pow_four_eq_substPow_four, pow_four_eq_substPow_four, pow_four_eq_substPow_four, map_add]

open Classical in
lemma coeff_F (n : ℕ) :
    PowerSeries.coeff n F = if ∃ k : ℕ, Odd k ∧ n = k ^ 2 then 1 else 0 := by
  simp [F]

open Classical in
lemma coeff_G3 (n : ℕ) :
    PowerSeries.coeff n (G 3) = if ∃ k : ℕ, Odd k ∧ n = 3 * k ^ 2 then 1 else 0 := by
  rw [G_eq_substPow 3 (by omega), coeff_substPow, coeff_F]
  by_cases h3 : 3 ∣ n
  · rw [if_pos h3]
    by_cases h : ∃ k : ℕ, Odd k ∧ n / 3 = k ^ 2
    · rw [if_pos h, if_pos]
      rcases h with ⟨k, hk, hq⟩
      exact ⟨k, hk, by omega⟩
    · rw [if_neg h, if_neg]
      rintro ⟨k, hk, rfl⟩
      exact h ⟨k, hk, by omega⟩
  · rw [if_neg h3, if_neg]
    rintro ⟨k, _, rfl⟩
    exact h3 ⟨k ^ 2, rfl⟩

/-! ## Section 2: Combinatorial Proof of `F ^ 4 + F * G 3 + (G 3) ^ 4 = 0` -/

/-- Eisenstein involution on odd positive pairs `(a, b)` with `a^2 + 3 b^2 = n`, `a ≠ b`, `a ≠ 3b`. -/
def tau (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 % 4 = p.2 % 4 then
    ((Int.natAbs ((p.1 : ℤ) - 3 * (p.2 : ℤ))) / 2, (p.1 + p.2) / 2)
  else
    ((p.1 + 3 * p.2) / 2, (Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ))) / 2)

lemma tau_props {a b : ℕ} (ha : Odd a) (hb : Odd b) (h1 : a ≠ b) (h3 : a ≠ 3 * b) :
    let q := tau (a, b)
    Odd q.1 ∧ Odd q.2 ∧ q.1 ^ 2 + 3 * q.2 ^ 2 = a ^ 2 + 3 * b ^ 2 ∧
      q.1 ≠ q.2 ∧ q.1 ≠ 3 * q.2 ∧ q ≠ (a, b) ∧ tau q = (a, b) := by
  rcases ha with ⟨ka, rfl⟩
  rcases hb with ⟨kb, rfl⟩
  have hmod : (2 * ka + 1) % 4 = 1 ∨ (2 * ka + 1) % 4 = 3 := by omega
  have hmodb : (2 * kb + 1) % 4 = 1 ∨ (2 * kb + 1) % 4 = 3 := by omega
  by_cases hsame : (2 * ka + 1) % 4 = (2 * kb + 1) % 4
  · by_cases hgt : 2 * ka + 1 > 3 * (2 * kb + 1)
    · have hq1 : (tau (2 * ka + 1, 2 * kb + 1)).1 = (2 * ka + 1 - 3 * (2 * kb + 1)) / 2 := by
        simp only [tau, if_pos hsame]
        have : Int.natAbs (((2 * ka + 1 : ℕ) : ℤ) - 3 * ((2 * kb + 1 : ℕ) : ℤ)) =
            2 * ka + 1 - 3 * (2 * kb + 1) := by omega
        rw [this]
      have hq2 : (tau (2 * ka + 1, 2 * kb + 1)).2 = (2 * ka + 1 + (2 * kb + 1)) / 2 := by
        simp only [tau, if_pos hsame]
      set a' := (tau (2 * ka + 1, 2 * kb + 1)).1
      set b' := (tau (2 * ka + 1, 2 * kb + 1)).2
      have ha'_eq : 2 * a' = 2 * ka + 1 - 3 * (2 * kb + 1) := by omega
      have hb'_eq : 2 * b' = 2 * ka + 1 + (2 * kb + 1) := by omega
      have ha'_odd : Odd a' := ⟨(a' - 1) / 2, by omega⟩
      have hb'_odd : Odd b' := ⟨(b' - 1) / 2, by omega⟩
      have hnorm : a' ^ 2 + 3 * b' ^ 2 = (2 * ka + 1) ^ 2 + 3 * (2 * kb + 1) ^ 2 := by
        have h4 : 4 * (a' ^ 2 + 3 * b' ^ 2) = 4 * ((2 * ka + 1) ^ 2 + 3 * (2 * kb + 1) ^ 2) := by
          have hz1 : (2 * (a' : ℤ)) = (2 * ka + 1 : ℤ) - 3 * (2 * kb + 1 : ℤ) := by omega
          have hz2 : (2 * (b' : ℤ)) = (2 * ka + 1 : ℤ) + (2 * kb + 1 : ℤ) := by omega
          have hz : 4 * ((a' : ℤ) ^ 2 + 3 * (b' : ℤ) ^ 2) =
              4 * ((2 * ka + 1 : ℤ) ^ 2 + 3 * (2 * kb + 1 : ℤ) ^ 2) := by
            calc 4 * ((a' : ℤ) ^ 2 + 3 * (b' : ℤ) ^ 2)
                = (2 * (a' : ℤ)) ^ 2 + 3 * (2 * (b' : ℤ)) ^ 2 := by ring
              _ = ((2 * ka + 1 : ℤ) - 3 * (2 * kb + 1 : ℤ)) ^ 2 +
                  3 * ((2 * ka + 1 : ℤ) + (2 * kb + 1 : ℤ)) ^ 2 := by rw [hz1, hz2]
              _ = 4 * ((2 * ka + 1 : ℤ) ^ 2 + 3 * (2 * kb + 1 : ℤ) ^ 2) := by ring
          exact_mod_cast hz
        omega
      have hdiff_mod : a' % 4 ≠ b' % 4 := by omega
      have hinv : tau (a', b') = (2 * ka + 1, 2 * kb + 1) := by
        simp only [tau, if_neg hdiff_mod]
        have habs : Int.natAbs ((a' : ℤ) - (b' : ℤ)) = b' - a' := by omega
        rw [habs]
        exact Prod.ext (by omega) (by omega)
      exact ⟨ha'_odd, hb'_odd, hnorm, by omega, by omega,
        fun h => by have := congrArg Prod.snd h; dsimp at this; omega, hinv⟩
    · have hq1 : (tau (2 * ka + 1, 2 * kb + 1)).1 = (3 * (2 * kb + 1) - (2 * ka + 1)) / 2 := by
        simp only [tau, if_pos hsame]
        have : Int.natAbs (((2 * ka + 1 : ℕ) : ℤ) - 3 * ((2 * kb + 1 : ℕ) : ℤ)) =
            3 * (2 * kb + 1) - (2 * ka + 1) := by omega
        rw [this]
      have hq2 : (tau (2 * ka + 1, 2 * kb + 1)).2 = (2 * ka + 1 + (2 * kb + 1)) / 2 := by
        simp only [tau, if_pos hsame]
      set a' := (tau (2 * ka + 1, 2 * kb + 1)).1
      set b' := (tau (2 * ka + 1, 2 * kb + 1)).2
      have ha'_eq : 2 * a' = 3 * (2 * kb + 1) - (2 * ka + 1) := by omega
      have hb'_eq : 2 * b' = 2 * ka + 1 + (2 * kb + 1) := by omega
      have ha'_odd : Odd a' := ⟨(a' - 1) / 2, by omega⟩
      have hb'_odd : Odd b' := ⟨(b' - 1) / 2, by omega⟩
      have hnorm : a' ^ 2 + 3 * b' ^ 2 = (2 * ka + 1) ^ 2 + 3 * (2 * kb + 1) ^ 2 := by
        have h4 : 4 * (a' ^ 2 + 3 * b' ^ 2) = 4 * ((2 * ka + 1) ^ 2 + 3 * (2 * kb + 1) ^ 2) := by
          have hz1 : (2 * (a' : ℤ)) = 3 * (2 * kb + 1 : ℤ) - (2 * ka + 1 : ℤ) := by omega
          have hz2 : (2 * (b' : ℤ)) = (2 * ka + 1 : ℤ) + (2 * kb + 1 : ℤ) := by omega
          have hz : 4 * ((a' : ℤ) ^ 2 + 3 * (b' : ℤ) ^ 2) =
              4 * ((2 * ka + 1 : ℤ) ^ 2 + 3 * (2 * kb + 1 : ℤ) ^ 2) := by
            calc 4 * ((a' : ℤ) ^ 2 + 3 * (b' : ℤ) ^ 2)
                = (2 * (a' : ℤ)) ^ 2 + 3 * (2 * (b' : ℤ)) ^ 2 := by ring
              _ = (3 * (2 * kb + 1 : ℤ) - (2 * ka + 1 : ℤ)) ^ 2 +
                  3 * ((2 * ka + 1 : ℤ) + (2 * kb + 1 : ℤ)) ^ 2 := by rw [hz1, hz2]
              _ = 4 * ((2 * ka + 1 : ℤ) ^ 2 + 3 * (2 * kb + 1 : ℤ) ^ 2) := by ring
          exact_mod_cast hz
        omega
      have hsame' : a' % 4 = b' % 4 := by omega
      have hinv : tau (a', b') = (2 * ka + 1, 2 * kb + 1) := by
        simp only [tau, if_pos hsame']
        have habs : Int.natAbs ((a' : ℤ) - 3 * (b' : ℤ)) = 3 * b' - a' := by omega
        rw [habs]
        exact Prod.ext (by omega) (by omega)
      exact ⟨ha'_odd, hb'_odd, hnorm, by omega, by omega,
        fun h => by have := congrArg Prod.snd h; dsimp at this; omega, hinv⟩
  · by_cases hgt : 2 * ka + 1 > 2 * kb + 1
    · have hq1 : (tau (2 * ka + 1, 2 * kb + 1)).1 = (2 * ka + 1 + 3 * (2 * kb + 1)) / 2 := by
        simp only [tau, if_neg hsame]
      have hq2 : (tau (2 * ka + 1, 2 * kb + 1)).2 = (2 * ka + 1 - (2 * kb + 1)) / 2 := by
        simp only [tau, if_neg hsame]
        have : Int.natAbs (((2 * ka + 1 : ℕ) : ℤ) - ((2 * kb + 1 : ℕ) : ℤ)) =
            2 * ka + 1 - (2 * kb + 1) := by omega
        rw [this]
      set a' := (tau (2 * ka + 1, 2 * kb + 1)).1
      set b' := (tau (2 * ka + 1, 2 * kb + 1)).2
      have ha'_eq : 2 * a' = 2 * ka + 1 + 3 * (2 * kb + 1) := by omega
      have hb'_eq : 2 * b' = 2 * ka + 1 - (2 * kb + 1) := by omega
      have ha'_odd : Odd a' := ⟨(a' - 1) / 2, by omega⟩
      have hb'_odd : Odd b' := ⟨(b' - 1) / 2, by omega⟩
      have hnorm : a' ^ 2 + 3 * b' ^ 2 = (2 * ka + 1) ^ 2 + 3 * (2 * kb + 1) ^ 2 := by
        have h4 : 4 * (a' ^ 2 + 3 * b' ^ 2) = 4 * ((2 * ka + 1) ^ 2 + 3 * (2 * kb + 1) ^ 2) := by
          have hz1 : (2 * (a' : ℤ)) = (2 * ka + 1 : ℤ) + 3 * (2 * kb + 1 : ℤ) := by omega
          have hz2 : (2 * (b' : ℤ)) = (2 * ka + 1 : ℤ) - (2 * kb + 1 : ℤ) := by omega
          have hz : 4 * ((a' : ℤ) ^ 2 + 3 * (b' : ℤ) ^ 2) =
              4 * ((2 * ka + 1 : ℤ) ^ 2 + 3 * (2 * kb + 1 : ℤ) ^ 2) := by
            calc 4 * ((a' : ℤ) ^ 2 + 3 * (b' : ℤ) ^ 2)
                = (2 * (a' : ℤ)) ^ 2 + 3 * (2 * (b' : ℤ)) ^ 2 := by ring
              _ = ((2 * ka + 1 : ℤ) + 3 * (2 * kb + 1 : ℤ)) ^ 2 +
                  3 * ((2 * ka + 1 : ℤ) - (2 * kb + 1 : ℤ)) ^ 2 := by rw [hz1, hz2]
              _ = 4 * ((2 * ka + 1 : ℤ) ^ 2 + 3 * (2 * kb + 1 : ℤ) ^ 2) := by ring
          exact_mod_cast hz
        omega
      have hdiff' : a' % 4 ≠ b' % 4 := by omega
      have hinv : tau (a', b') = (2 * ka + 1, 2 * kb + 1) := by
        simp only [tau, if_neg hdiff']
        have habs : Int.natAbs ((a' : ℤ) - (b' : ℤ)) = a' - b' := by omega
        rw [habs]
        exact Prod.ext (by omega) (by omega)
      exact ⟨ha'_odd, hb'_odd, hnorm, by omega, by omega,
        fun h => by have := congrArg Prod.snd h; dsimp at this; omega, hinv⟩
    · have hq1 : (tau (2 * ka + 1, 2 * kb + 1)).1 = (2 * ka + 1 + 3 * (2 * kb + 1)) / 2 := by
        simp only [tau, if_neg hsame]
      have hq2 : (tau (2 * ka + 1, 2 * kb + 1)).2 = (2 * kb + 1 - (2 * ka + 1)) / 2 := by
        simp only [tau, if_neg hsame]
        have : Int.natAbs (((2 * ka + 1 : ℕ) : ℤ) - ((2 * kb + 1 : ℕ) : ℤ)) =
            2 * kb + 1 - (2 * ka + 1) := by omega
        rw [this]
      set a' := (tau (2 * ka + 1, 2 * kb + 1)).1
      set b' := (tau (2 * ka + 1, 2 * kb + 1)).2
      have ha'_eq : 2 * a' = 2 * ka + 1 + 3 * (2 * kb + 1) := by omega
      have hb'_eq : 2 * b' = 2 * kb + 1 - (2 * ka + 1) := by omega
      have ha'_odd : Odd a' := ⟨(a' - 1) / 2, by omega⟩
      have hb'_odd : Odd b' := ⟨(b' - 1) / 2, by omega⟩
      have hnorm : a' ^ 2 + 3 * b' ^ 2 = (2 * ka + 1) ^ 2 + 3 * (2 * kb + 1) ^ 2 := by
        have h4 : 4 * (a' ^ 2 + 3 * b' ^ 2) = 4 * ((2 * ka + 1) ^ 2 + 3 * (2 * kb + 1) ^ 2) := by
          have hz1 : (2 * (a' : ℤ)) = (2 * ka + 1 : ℤ) + 3 * (2 * kb + 1 : ℤ) := by omega
          have hz2 : (2 * (b' : ℤ)) = (2 * kb + 1 : ℤ) - (2 * ka + 1 : ℤ) := by omega
          have hz : 4 * ((a' : ℤ) ^ 2 + 3 * (b' : ℤ) ^ 2) =
              4 * ((2 * ka + 1 : ℤ) ^ 2 + 3 * (2 * kb + 1 : ℤ) ^ 2) := by
            calc 4 * ((a' : ℤ) ^ 2 + 3 * (b' : ℤ) ^ 2)
                = (2 * (a' : ℤ)) ^ 2 + 3 * (2 * (b' : ℤ)) ^ 2 := by ring
              _ = ((2 * ka + 1 : ℤ) + 3 * (2 * kb + 1 : ℤ)) ^ 2 +
                  3 * ((2 * kb + 1 : ℤ) - (2 * ka + 1 : ℤ)) ^ 2 := by rw [hz1, hz2]
              _ = 4 * ((2 * ka + 1 : ℤ) ^ 2 + 3 * (2 * kb + 1 : ℤ) ^ 2) := by ring
          exact_mod_cast hz
        omega
      have hsame' : a' % 4 = b' % 4 := by omega
      have hinv : tau (a', b') = (2 * ka + 1, 2 * kb + 1) := by
        simp only [tau, if_pos hsame']
        have habs : Int.natAbs ((a' : ℤ) - 3 * (b' : ℤ)) = a' - 3 * b' := by omega
        rw [habs]
        exact Prod.ext (by omega) (by omega)
      exact ⟨ha'_odd, hb'_odd, hnorm, by omega, by omega,
        fun h => by have := congrArg Prod.snd h; dsimp at this; omega, hinv⟩

lemma even_card_of_fpf_involution {α : Type*} [DecidableEq α] (s : Finset α) (f : α → α)
    (hmem : ∀ x ∈ s, f x ∈ s) (hinv : ∀ x ∈ s, f (f x) = x) (hfpf : ∀ x ∈ s, f x ≠ x) :
    Even s.card := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h m ih =>
    by_cases he : s = ∅
    · subst he; rw [← hn]; simp
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have hfx : f x ∈ s := hmem x hx
      have hne : f x ≠ x := hfpf x hx
      let s' := (s.erase x).erase (f x)
      have hs'_card : s'.card + 2 = m := by
        have h1 : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne, hfx⟩
        have h2 : (s.erase x).card + 1 = m := by rw [Finset.card_erase_add_one hx, hn]
        have h3 : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one h1
        omega
      have hs'_mem : ∀ y ∈ s', f y ∈ s' := by
        intro y hy
        have hy1 := Finset.mem_erase.mp hy
        have hy2 := Finset.mem_erase.mp hy1.2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hy2.2⟩⟩
        · intro h
          have : y = x := by rw [← hinv y hy2.2, h, hinv x hx]
          exact hy2.1 this
        · intro h
          have : y = f x := by rw [← hinv y hy2.2, h]
          exact hy1.1 this
      have hs'_inv : ∀ y ∈ s', f (f y) = y := fun y hy =>
        hinv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      have hs'_fpf : ∀ y ∈ s', f y ≠ y := fun y hy =>
        hfpf y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      have hev := ih s'.card (by omega) s' hs'_mem hs'_inv hs'_fpf rfl
      rcases hev with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩

/-- The fundamental mod-2 level-3 relation `F ^ 4 + F * G 3 + (G 3) ^ 4 = 0`. -/
lemma F_rel_G3 : F ^ 4 + F * G 3 + (G 3) ^ 4 = 0 := by
  classical
  ext n
  rw [map_add, map_add, map_zero, pow_four_eq_substPow_four, pow_four_eq_substPow_four,
    coeff_substPow, coeff_substPow, coeff_F, coeff_G3, PowerSeries.coeff_mul]
  let S_all : Finset (ℕ × ℕ) :=
    ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
      (fun p => Odd p.1 ∧ Odd p.2 ∧ p.1 ^ 2 + 3 * p.2 ^ 2 = n)
  have hmul_eq : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 (G 3)) = (S_all.card : ZMod 2) := by
    have hsum : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 (G 3)) =
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).filter
          (fun p => (∃ a, Odd a ∧ p.1 = a ^ 2) ∧ (∃ b, Odd b ∧ p.2 = 3 * b ^ 2)), (1 : ZMod 2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [coeff_F, coeff_G3]
      split_ifs <;> simp_all
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    refine Finset.card_bij (fun p _ => (Nat.sqrt p.1, Nat.sqrt (p.2 / 3))) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpA, ⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpA
      have hs1 : Nat.sqrt p.1 = a := by rw [hae, sq, Nat.sqrt_eq]
      have hs2 : Nat.sqrt (p.2 / 3) = b := by
        rw [hbe, Nat.mul_div_cancel_left _ (by omega), sq, Nat.sqrt_eq]
      rw [hs1, hs2]
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
        Finset.mem_range.mpr ?_⟩, ha, hb, by linarith⟩
      · nlinarith
      · nlinarith
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_filter.mp hp₁ with ⟨_, ⟨a₁, _, ha1⟩, ⟨b₁, _, hb1⟩⟩
      rcases Finset.mem_filter.mp hp₂ with ⟨_, ⟨a₂, _, ha2⟩, ⟨b₂, _, hb2⟩⟩
      have h1 : a₁ = a₂ := by
        have := congrArg Prod.fst heq
        simpa [ha1, ha2, sq, Nat.sqrt_eq] using this
      have h2 : b₁ = b₂ := by
        have := congrArg Prod.snd heq
        simpa [hb1, hb2, Nat.mul_div_cancel_left _ (by omega : 0 < 3), sq, Nat.sqrt_eq] using this
      exact Prod.ext (by rw [ha1, ha2, h1]) (by rw [hb1, hb2, h2])
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨_, ha, hb, hsum_q⟩
      refine ⟨(q.1 ^ 2, 3 * q.2 ^ 2),
        Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr hsum_q,
          ⟨q.1, ha, rfl⟩, ⟨q.2, hb, rfl⟩⟩, ?_⟩
      simp [Nat.mul_div_cancel_left _ (by omega : 0 < 3)]
  -- Partition `S_all` into `a = b`, `a = 3 * b`, and the rest `S_rest`.
  let S_eq1 := S_all.filter (fun p => p.1 = p.2)
  let S_eq3 := S_all.filter (fun p => p.1 = 3 * p.2)
  let S_rest := S_all.filter (fun p => p.1 ≠ p.2 ∧ p.1 ≠ 3 * p.2)
  have hpart : S_all = S_eq1 ∪ (S_eq3 ∪ S_rest) := by
    ext p
    simp only [S_eq1, S_eq3, S_rest, Finset.mem_union, Finset.mem_filter]
    tauto
  have hd1 : Disjoint S_eq1 (S_eq3 ∪ S_rest) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have hpS := (Finset.mem_filter.mp h1).1
    have heq1 := (Finset.mem_filter.mp h1).2
    have hb_odd : Odd p.2 := (Finset.mem_filter.mp hpS).2.2.1
    rcases hb_odd with ⟨kb, hkb⟩
    rcases Finset.mem_union.mp h2 with h | h
    · have heq3 := (Finset.mem_filter.mp h).2; omega
    · exact (Finset.mem_filter.mp h).2.1 heq1
  have hd2 : Disjoint S_eq3 S_rest := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
  have hcard_rest_even : Even S_rest.card := by
    refine even_card_of_fpf_involution S_rest tau ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hne1, hne3⟩
      rcases Finset.mem_filter.mp hpS with ⟨_, ha, hb, hsum_p⟩
      have htp := tau_props ha hb hne1 hne3
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩, htp.1, htp.2.1, htp.2.2.1.trans hsum_p⟩,
        htp.2.2.2.1, htp.2.2.2.2.1⟩
      · nlinarith [htp.2.2.1]
      · nlinarith [htp.2.2.1]
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hne1, hne3⟩
      rcases Finset.mem_filter.mp hpS with ⟨_, ha, hb, _⟩
      exact (tau_props ha hb hne1 hne3).2.2.2.2.2.2
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hne1, hne3⟩
      rcases Finset.mem_filter.mp hpS with ⟨_, ha, hb, _⟩
      exact (tau_props ha hb hne1 hne3).2.2.2.2.2.1
  have hrest_zero : (S_rest.card : ZMod 2) = 0 := by
    rcases hcard_rest_even with ⟨k, hk⟩
    rw [hk, Nat.cast_add, zmod2_add_self]
  have hcard1 : (S_eq1.card : ZMod 2) =
      if 4 ∣ n then if ∃ k, Odd k ∧ n / 4 = k ^ 2 then 1 else 0 else 0 := by
    by_cases h4 : 4 ∣ n ∧ ∃ k, Odd k ∧ n / 4 = k ^ 2
    · rcases h4 with ⟨h4d, k, hk, hq⟩
      have hn_eq : n = 4 * k ^ 2 := by omega
      have hS1 : S_eq1 = {(k, k)} := by
        ext p
        simp only [S_eq1, S_all, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, _, _, hsum_p⟩, heq⟩
          have hsq : p.1 ^ 2 = k ^ 2 := by nlinarith
          have hp1 : p.1 = k := by nlinarith
          exact Prod.ext hp1 (heq.symm.trans hp1)
        · rintro rfl
          exact ⟨⟨⟨by nlinarith, by nlinarith⟩, hk, hk, by linarith⟩, rfl⟩
      rw [hS1, Finset.card_singleton, Nat.cast_one, if_pos h4d, if_pos ⟨k, hk, hq⟩]
    · have hS1 : S_eq1 = ∅ := by
        ext p
        simp only [S_eq1, S_all, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, ha, _, hsum_p⟩, heq⟩
        apply h4
        have hn_eq : n = 4 * p.1 ^ 2 := by rw [← hsum_p, heq]; ring
        exact ⟨⟨p.1 ^ 2, hn_eq⟩, p.1, ha, by omega⟩
      rw [hS1, Finset.card_empty, Nat.cast_zero]
      split_ifs with h4d hex
      · exact (h4 ⟨h4d, hex⟩).elim
      · rfl
      · rfl
  have hcard3 : (S_eq3.card : ZMod 2) =
      if 4 ∣ n then if ∃ k, Odd k ∧ n / 4 = 3 * k ^ 2 then 1 else 0 else 0 := by
    by_cases h4 : 4 ∣ n ∧ ∃ k, Odd k ∧ n / 4 = 3 * k ^ 2
    · rcases h4 with ⟨h4d, k, hk, hq⟩
      have hn_eq : n = 12 * k ^ 2 := by omega
      have hS3 : S_eq3 = {(3 * k, k)} := by
        ext p
        simp only [S_eq3, S_all, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, _, _, hsum_p⟩, heq⟩
          have hsq : p.2 ^ 2 = k ^ 2 := by nlinarith
          have hp2 : p.2 = k := by nlinarith
          exact Prod.ext (by omega) hp2
        · rintro rfl
          have h3k : Odd (3 * k) := Odd.mul (by decide) hk
          exact ⟨⟨⟨by nlinarith, by nlinarith⟩, h3k, hk, by linarith⟩, rfl⟩
      rw [hS3, Finset.card_singleton, Nat.cast_one, if_pos h4d, if_pos ⟨k, hk, hq⟩]
    · have hS3 : S_eq3 = ∅ := by
        ext p
        simp only [S_eq3, S_all, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, _, hb, hsum_p⟩, heq⟩
        apply h4
        have hn_eq : n = 12 * p.2 ^ 2 := by rw [← hsum_p, heq]; ring
        exact ⟨⟨3 * p.2 ^ 2, by omega⟩, p.2, hb, by omega⟩
      rw [hS3, Finset.card_empty, Nat.cast_zero]
      split_ifs with h4d hex
      · exact (h4 ⟨h4d, hex⟩).elim
      · rfl
      · rfl
  rw [hmul_eq, hpart, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
    Nat.cast_add, Nat.cast_add, hrest_zero, add_zero, hcard1, hcard3]
  set c1 : ZMod 2 := if 4 ∣ n then if ∃ k, Odd k ∧ n / 4 = k ^ 2 then 1 else 0 else 0
  set c3 : ZMod 2 := if 4 ∣ n then if ∃ k, Odd k ∧ n / 4 = 3 * k ^ 2 then 1 else 0 else 0
  have : c1 + (c1 + c3) + c3 = (c1 + c1) + (c3 + c3) := by ring
  rw [this, zmod2_add_self, zmod2_add_self, add_zero]

/-! ## Section 3: Transcendence of `G 3`, Irreducibility, and Degree of `extensionField 3` -/

lemma coeff_G3_pow_lt (m r : ℕ) (hr : r < 3 * m) : PowerSeries.coeff r ((G 3) ^ m) = 0 := by
  induction m generalizing r with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h1 : p.1 < 3 * k
    · rw [ih p.1 h1, zero_mul]
    · have h2 : p.2 < 3 := by omega
      have h0 : PowerSeries.coeff p.2 (G 3) = 0 := by
        rw [coeff_G3, if_neg]
        rintro ⟨t, ⟨u, rfl⟩, ht⟩
        have : 1 ≤ (2 * u + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
        omega
      rw [h0, mul_zero]

lemma coeff_G3_pow_self (m : ℕ) : PowerSeries.coeff (3 * m) ((G 3) ^ m) = 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    have hmem : (3 * k, 3) ∈ Finset.HasAntidiagonal.antidiagonal (3 * (k + 1)) :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
    rw [Finset.sum_eq_single (3 * k, 3)]
    · have h3 : ∃ t : ℕ, Odd t ∧ (3 : ℕ) = 3 * t ^ 2 := ⟨1, by decide, by norm_num⟩
      rw [ih, coeff_G3, if_pos h3, mul_one]
    · intro p hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases h1 : p.1 < 3 * k
      · rw [coeff_G3_pow_lt k p.1 h1, zero_mul]
      · have h2 : p.2 < 3 := by
          have : p.1 ≠ 3 * k := fun h => hne (Prod.ext h (by omega))
          omega
        have h0 : PowerSeries.coeff p.2 (G 3) = 0 := by
          rw [coeff_G3, if_neg]
          rintro ⟨t, ⟨u, rfl⟩, ht⟩
          have : 1 ≤ (2 * u + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
          omega
        rw [h0, mul_zero]
    · intro hnot; exact (hnot hmem).elim

lemma aeval_G3_injective :
    Function.Injective (Polynomial.aeval (G 3) : Polynomial (ZMod 2) →ₐ[ZMod 2] Series) := by
  intro p₁ p₂ hp_eq
  have hsub : Polynomial.aeval (G 3) (p₁ - p₂) = 0 := by rw [map_sub, hp_eq, sub_self]
  suffices h0 : ∀ p : Polynomial (ZMod 2), Polynomial.aeval (G 3) p = 0 → p = 0 from
    sub_eq_zero.mp (h0 (p₁ - p₂) hsub)
  intro p hp
  by_contra hp0
  have hex : ∃ k : ℕ, p.coeff k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hp0 (Polynomial.ext fun k => by simpa using hall k)
  classical
  let k := Nat.find hex
  have hk_ne : p.coeff k ≠ 0 := Nat.find_spec hex
  have hk_min : ∀ j < k, p.coeff j = 0 := fun j hj => not_not.mp (Nat.find_min hex hj)
  have hcoeff := congrArg (PowerSeries.coeff (3 * k)) hp
  rw [map_zero, Polynomial.aeval_eq_sum_range, map_sum] at hcoeff
  have hk_le : k ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero hk_ne
  rw [Finset.sum_eq_single k] at hcoeff
  · simp only [Algebra.smul_def] at hcoeff
    have hC : PowerSeries.coeff (3 * k) (PowerSeries.C (p.coeff k) * (G 3) ^ k) =
        p.coeff k * PowerSeries.coeff (3 * k) ((G 3) ^ k) := by
      rw [PowerSeries.coeff_C_mul]
    change PowerSeries.coeff (3 * k) (PowerSeries.C (p.coeff k) * (G 3) ^ k) = 0 at hcoeff
    rw [hC, coeff_G3_pow_self k, mul_one] at hcoeff
    exact hk_ne hcoeff
  · intro j _ hjk
    rw [Algebra.smul_def]
    change PowerSeries.coeff (3 * k) (PowerSeries.C (p.coeff j) * (G 3) ^ j) = 0
    rw [PowerSeries.coeff_C_mul]
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · rw [hk_min j hlt, zero_mul]
    · rw [coeff_G3_pow_lt j (3 * k) (by omega), mul_zero]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (by omega))).elim

noncomputable def g3K : baseField 3 :=
  ⟨inFractionField (G 3), IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩

noncomputable def fE : extensionField 3 :=
  ⟨inFractionField F, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩

lemma aeval_g3K_injective :
    Function.Injective (Polynomial.aeval g3K : Polynomial (ZMod 2) →ₐ[ZMod 2] baseField 3) := by
  intro p₁ p₂ heq
  have h1 : Polynomial.aeval (inFractionField (G 3)) p₁ =
      Polynomial.aeval (inFractionField (G 3)) p₂ := by
    have h := congrArg (baseField 3).val heq
    rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply] at h
    exact h
  have hcomp : (algebraMap Series SeriesField).comp (algebraMap (ZMod 2) Series) =
      algebraMap (ZMod 2) SeriesField := by
    ext c; rfl
  have h2 : inFractionField (Polynomial.aeval (G 3) p₁) =
      inFractionField (Polynomial.aeval (G 3) p₂) := by
    change algebraMap Series SeriesField (Polynomial.aeval (G 3) p₁) =
        algebraMap Series SeriesField (Polynomial.aeval (G 3) p₂)
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.hom_eval₂, hcomp]
    exact h1
  exact aeval_G3_injective (IsFractionRing.injective Series SeriesField h2)

lemma mem_baseField_exists_frac (x : baseField 3) :
    ∃ p q : Polynomial (ZMod 2), q ≠ 0 ∧
      x = Polynomial.aeval g3K p / Polynomial.aeval g3K q := by
  let S : IntermediateField (ZMod 2) SeriesField :=
    { carrier := {y : SeriesField | ∃ p q : Polynomial (ZMod 2), q ≠ 0 ∧
        y = ((Polynomial.aeval g3K p / Polynomial.aeval g3K q : baseField 3) : SeriesField)}
      mul_mem' := by
        rintro _ _ ⟨p₁, q₁, hq1, rfl⟩ ⟨p₂, q₂, hq2, rfl⟩
        refine ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq1 hq2, ?_⟩
        push_cast; simp [div_mul_div_comm]
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p₁, q₁, hq1, rfl⟩ ⟨p₂, q₂, hq2, rfl⟩
        refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq1 hq2, ?_⟩
        have h1 : Polynomial.aeval g3K q₁ ≠ 0 := fun h => hq1 (aeval_g3K_injective (by simpa using h))
        have h2 : Polynomial.aeval g3K q₂ ≠ 0 := fun h => hq2 (aeval_g3K_injective (by simpa using h))
        have heq : Polynomial.aeval g3K p₁ / Polynomial.aeval g3K q₁ +
            Polynomial.aeval g3K p₂ / Polynomial.aeval g3K q₂ =
            Polynomial.aeval g3K (p₁ * q₂ + p₂ * q₁) / Polynomial.aeval g3K (q₁ * q₂) := by
          simp only [map_add, map_mul]
          field_simp [h1, h2]
        exact_mod_cast heq
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : p = 0
        · subst hp; exact ⟨0, 1, one_ne_zero, by simp⟩
        · refine ⟨q, p, hp, ?_⟩
          push_cast; simp
      algebraMap_mem' := fun c => ⟨Polynomial.C c, 1, one_ne_zero, by simp⟩ }
  have hle : baseField 3 ≤ S := by
    rw [baseField, IntermediateField.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨Polynomial.X, 1, one_ne_zero, by simp [g3K]⟩
  obtain ⟨p, q, hq, hval⟩ := hle x.2
  exact ⟨p, q, hq, Subtype.ext hval⟩

/-- Ring isomorphism `FractionRing (Polynomial (ZMod 2)) ≃+* baseField 3` sending `X ↦ g3K`. -/
noncomputable def fracEquivBase : FractionRing (Polynomial (ZMod 2)) ≃+* baseField 3 := by
  let φ : Polynomial (ZMod 2) →+* baseField 3 :=
    (Polynomial.aeval g3K : Polynomial (ZMod 2) →ₐ[ZMod 2] baseField 3).toRingHom
  have hφ_inj : Function.Injective φ := aeval_g3K_injective
  have hunit : ∀ y : nonZeroDivisors (Polynomial (ZMod 2)), IsUnit (φ y) := fun y =>
    isUnit_iff_ne_zero.mpr (fun h => (nonZeroDivisors.ne_zero y.2) (hφ_inj (by simpa using h)))
  let ψ : FractionRing (Polynomial (ZMod 2)) →+* baseField 3 :=
    IsLocalization.lift hunit
  have hsurj : Function.Surjective ψ := by
    intro x
    obtain ⟨p, q, hq, rfl⟩ := mem_baseField_exists_frac x
    refine ⟨IsLocalization.mk' (FractionRing (Polynomial (ZMod 2))) p ⟨q, mem_nonZeroDivisors_of_ne_zero hq⟩, ?_⟩
    rw [IsLocalization.lift_mk'_spec, div_eq_mul_inv]
    have hq_ne : φ q ≠ 0 := fun h => hq (hφ_inj (by simpa using h))
    have : φ q * (φ p * (φ q)⁻¹) = φ p := by
      rw [mul_comm (φ p), ← mul_assoc, mul_inv_cancel₀ hq_ne, one_mul]
    exact this.symm
  exact RingEquiv.ofBijective ψ ⟨ψ.injective, hsurj⟩

lemma fracEquivBase_algebraMap (p : Polynomial (ZMod 2)) :
    fracEquivBase (algebraMap (Polynomial (ZMod 2)) (FractionRing (Polynomial (ZMod 2))) p) =
      Polynomial.aeval g3K p := by
  simp [fracEquivBase, IsLocalization.lift_eq]

lemma irreducible_poly_zmod2 : Irreducible (Polynomial.X ^ 4 + Polynomial.X + 1 : Polynomial (ZMod 2)) := by
  have hdeg : (Polynomial.X ^ 4 + Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 4 := by
    compute_degree!
  have hmon : (Polynomial.X ^ 4 + Polynomial.X + 1 : Polynomial (ZMod 2)).Monic := by
    monicity!
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    by_contra hnot
    push Not at hnot
    have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact hmon.ne_zero hab
    have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hab; exact hmon.ne_zero hab
    have ha_deg : 1 ≤ a.natDegree := by
      by_contra h0
      have hdeg0 : a.natDegree = 0 := by omega
      have ha_eq : a = Polynomial.C (a.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hc_ne : a.coeff 0 ≠ 0 := fun h => ha0 (by rw [ha_eq, h, map_zero])
      have hc1 : a.coeff 0 = 1 := zmod2_eq_one_of_ne_zero hc_ne
      exact hnot.1 (by rw [ha_eq, hc1, map_one]; exact isUnit_one)
    have hb_deg : 1 ≤ b.natDegree := by
      by_contra h0
      have hdeg0 : b.natDegree = 0 := by omega
      have hb_eq : b = Polynomial.C (b.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hc_ne : b.coeff 0 ≠ 0 := fun h => hb0 (by rw [hb_eq, h, map_zero])
      have hc1 : b.coeff 0 = 1 := zmod2_eq_one_of_ne_zero hc_ne
      exact hnot.2 (by rw [hb_eq, hc1, map_one]; exact isUnit_one)
    have hsum_deg : a.natDegree + b.natDegree = 4 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    have hno_root : ∀ r : ZMod 2, Polynomial.eval r (Polynomial.X ^ 4 + Polynomial.X + 1) ≠ 0 := by
      intro r
      rcases zmod2_eq_zero_or_one r with rfl | rfl <;> simp [zmod2_add_self]
    have hne1 : ∀ p : Polynomial (ZMod 2), p.natDegree = 1 → p ∣ (Polynomial.X ^ 4 + Polynomial.X + 1) → False := by
      intro p hp hdvd
      have hl : p.leadingCoeff = 1 := by
        have hne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
          intro h; rw [h, Polynomial.natDegree_zero] at hp; omega)
        exact zmod2_eq_one_of_ne_zero hne
      have hpeq : p = Polynomial.X + Polynomial.C (p.coeff 0) := by
        ext k
        by_cases hk0 : k = 0
        · subst hk0; simp
        · by_cases hk1 : k = 1
          · subst hk1
            have : p.coeff 1 = p.leadingCoeff := by rw [Polynomial.leadingCoeff, hp]
            simp [this, hl]
          · have hgt : p.natDegree < k := by omega
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt,
              Polynomial.coeff_X, Polynomial.coeff_C, show 1 ≠ k by omega, hk0]
      rcases hdvd with ⟨q, hq⟩
      have hev := congrArg (Polynomial.eval (p.coeff 0)) hq
      have hp_ev : Polynomial.eval (p.coeff 0) p = 0 := by
        rw [hpeq]; simp [zmod2_add_self]
      rw [Polynomial.eval_mul, hp_ev, zero_mul] at hev
      exact hno_root (p.coeff 0) hev
    by_cases ha1 : a.natDegree = 1
    · exact hne1 a ha1 ⟨b, hab⟩
    · by_cases hb1 : b.natDegree = 1
      · exact hne1 b hb1 ⟨a, by rw [mul_comm]; exact hab⟩
      · have ha2 : a.natDegree = 2 := by omega
        have hb2 : b.natDegree = 2 := by omega
        have hform : ∀ p : Polynomial (ZMod 2), p.natDegree = 2 →
            p = Polynomial.X ^ 2 + Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) := by
          intro p hp
          have hl : p.leadingCoeff = 1 := by
            have hne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
              intro h; rw [h, Polynomial.natDegree_zero] at hp; omega)
            exact zmod2_eq_one_of_ne_zero hne
          ext k
          match k with
          | 0 => simp
          | 1 => simp
          | 2 =>
            have : p.coeff 2 = p.leadingCoeff := by rw [Polynomial.leadingCoeff, hp]
            simp [this, hl]
          | k + 3 =>
            have hgt : p.natDegree < k + 3 := by omega
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_X_pow]
        have ha_f := hform a ha2
        have hb_f := hform b hb2
        rw [ha_f, hb_f] at hab
        have hcheck : ∀ c1 c0 d1 d0 : ZMod 2,
            (Polynomial.X ^ 4 + Polynomial.X + 1 : Polynomial (ZMod 2)) ≠
              (Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0) *
              (Polynomial.X ^ 2 + Polynomial.C d1 * Polynomial.X + Polynomial.C d0) := by
          intro c1 c0 d1 d0 h
          have hexp : (Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0) *
              (Polynomial.X ^ 2 + Polynomial.C d1 * Polynomial.X + Polynomial.C d0) =
              Polynomial.X ^ 4 + Polynomial.C (c1 + d1) * Polynomial.X ^ 3 +
              Polynomial.C (c0 + d0 + c1 * d1) * Polynomial.X ^ 2 +
              Polynomial.C (c1 * d0 + c0 * d1) * Polynomial.X + Polynomial.C (c0 * d0) := by
            simp only [map_add, map_mul]; ring
          rw [hexp] at h
          have hc0 : (1 : ZMod 2) = c0 * d0 := by
            have := congrArg (fun q : Polynomial (ZMod 2) => q.coeff 0) h
            simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C,
              Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X] at this
            simpa using this
          have hc1 : (1 : ZMod 2) = c1 * d0 + c0 * d1 := by
            have := congrArg (fun q : Polynomial (ZMod 2) => q.coeff 1) h
            simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C,
              Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X] at this
            simpa using this
          have hc3 : (0 : ZMod 2) = c1 + d1 := by
            have := congrArg (fun q : Polynomial (ZMod 2) => q.coeff 3) h
            simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C,
              Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X] at this
            simpa using this
          have hc0_1 : c0 = 1 := zmod2_eq_one_of_ne_zero (fun h0 => by
            rw [h0, zero_mul] at hc0; exact one_ne_zero hc0)
          have hd0_1 : d0 = 1 := zmod2_eq_one_of_ne_zero (fun h0 => by
            rw [h0, mul_zero] at hc0; exact one_ne_zero hc0)
          rw [hc0_1, hd0_1, mul_one, one_mul, ← hc3] at hc1
          exact one_ne_zero hc1
        exact hcheck (a.coeff 1) (a.coeff 0) (b.coeff 1) (b.coeff 0) hab

/-- The minimal polynomial `Y^4 + G 3 * Y + (G 3)^4` of `F` over `baseField 3` is irreducible. -/
noncomputable def minPolyF : Polynomial (baseField 3) :=
  Polynomial.X ^ 4 + Polynomial.C g3K * Polynomial.X + Polynomial.C (g3K ^ 4)

lemma minPolyF_monic : minPolyF.Monic := by
  unfold minPolyF; monicity!

lemma minPolyF_natDegree : minPolyF.natDegree = 4 := by
  unfold minPolyF; compute_degree!

lemma minPolyF_irreducible : Irreducible minPolyF := by
  let Q : Polynomial (Polynomial (ZMod 2)) :=
    Polynomial.X ^ 4 + Polynomial.C Polynomial.X * Polynomial.X + Polynomial.C (Polynomial.X ^ 4)
  have hQ_monic : Q.Monic := by dsimp only [Q]; monicity!
  have hQ_deg : Q.natDegree = 4 := by dsimp only [Q]; compute_degree!
  have hQ_irred : Irreducible Q := by
    refine ⟨?_, ?_⟩
    · intro hu
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · intro A B hAB
      by_contra hnot
      push Not at hnot
      have hA0 : A ≠ 0 := fun h => by rw [h, zero_mul] at hAB; exact hQ_monic.ne_zero hAB
      have hB0 : B ≠ 0 := fun h => by rw [h, mul_zero] at hAB; exact hQ_monic.ne_zero hAB
      have hlead_mul : A.leadingCoeff * B.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hAB, hQ_monic.leadingCoeff]
      have hA_unit_lc : IsUnit A.leadingCoeff :=
        isUnit_iff_exists_inv.mpr ⟨B.leadingCoeff, hlead_mul⟩
      have hB_unit_lc : IsUnit B.leadingCoeff :=
        isUnit_iff_exists_inv.mpr ⟨A.leadingCoeff, mul_comm A.leadingCoeff B.leadingCoeff ▸ hlead_mul⟩
      have hA_lc1 : A.leadingCoeff = 1 := by
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hA_unit_lc
        have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
        have hc_ne : A.leadingCoeff.coeff 0 ≠ 0 := fun h => hA_unit_lc.ne_zero (by rw [hC, h, map_zero])
        have hc1 : A.leadingCoeff.coeff 0 = 1 := zmod2_eq_one_of_ne_zero hc_ne
        rw [hC, hc1, map_one]
      have hB_lc1 : B.leadingCoeff = 1 := by
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hB_unit_lc
        have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
        have hc_ne : B.leadingCoeff.coeff 0 ≠ 0 := fun h => hB_unit_lc.ne_zero (by rw [hC, h, map_zero])
        have hc1 : B.leadingCoeff.coeff 0 = 1 := zmod2_eq_one_of_ne_zero hc_ne
        rw [hC, hc1, map_one]
      have hA_deg : 1 ≤ A.natDegree := by
        by_contra h0
        have hd0 : A.natDegree = 0 := by omega
        have hA1 : A = 1 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
          have : A.coeff 0 = A.leadingCoeff := by rw [Polynomial.leadingCoeff, hd0]
          rw [this, hA_lc1, map_one]
        exact hnot.1 (hA1 ▸ isUnit_one)
      have hB_deg : 1 ≤ B.natDegree := by
        by_contra h0
        have hd0 : B.natDegree = 0 := by omega
        have hB1 : B = 1 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
          have : B.coeff 0 = B.leadingCoeff := by rw [Polynomial.leadingCoeff, hd0]
          rw [this, hB_lc1, map_one]
        exact hnot.2 (hB1 ▸ isUnit_one)
      let ev1 : Polynomial (ZMod 2) →+* ZMod 2 := Polynomial.evalRingHom 1
      have hmap : Q.map ev1 = A.map ev1 * B.map ev1 := by
        rw [hAB, Polynomial.map_mul]
      have hQ_map : Q.map ev1 = Polynomial.X ^ 4 + Polynomial.X + 1 := by
        simp [Q, ev1]
      rw [hQ_map] at hmap
      have hA_mon : A.Monic := hA_lc1
      have hB_mon : B.Monic := hB_lc1
      have hA_map_deg : (A.map ev1).natDegree = A.natDegree := hA_mon.natDegree_map ev1
      have hB_map_deg : (B.map ev1).natDegree = B.natDegree := hB_mon.natDegree_map ev1
      rcases irreducible_poly_zmod2.isUnit_or_isUnit hmap with hu | hu
      · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
      · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  have hQ_frac : Irreducible (Q.map (algebraMap (Polynomial (ZMod 2))
      (FractionRing (Polynomial (ZMod 2))))) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hQ_monic.isPrimitive).mp hQ_irred
  let e := Polynomial.mapEquiv fracEquivBase
  have hmap_eq : e (Q.map (algebraMap (Polynomial (ZMod 2))
      (FractionRing (Polynomial (ZMod 2))))) = minPolyF := by
    change (Q.map (algebraMap (Polynomial (ZMod 2))
        (FractionRing (Polynomial (ZMod 2))))).map fracEquivBase.toRingHom = minPolyF
    rw [Polynomial.map_map]
    simp [Q, minPolyF, fracEquivBase_algebraMap]
  rw [← hmap_eq]
  refine ⟨fun hu => hQ_frac.not_isUnit ?_, fun a b hab => ?_⟩
  · simpa using hu.map e.symm.toRingHom
  · have hab' : Q.map (algebraMap (Polynomial (ZMod 2))
        (FractionRing (Polynomial (ZMod 2)))) = e.symm a * e.symm b := by
      have := congrArg e.symm hab
      simpa [map_mul] using this
    rcases hQ_frac.isUnit_or_isUnit hab' with hu | hu
    · exact Or.inl (by simpa using hu.map e.toRingHom)
    · exact Or.inr (by simpa using hu.map e.toRingHom)

lemma aeval_fE_minPolyF : Polynomial.aeval fE minPolyF = 0 := by
  apply Subtype.ext
  have hrel := congrArg inFractionField F_rel_G3
  simp only [inFractionField_add, inFractionField_mul, inFractionField_pow,
    inFractionField_zero] at hrel
  simp only [minPolyF, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  change inFractionField F ^ 4 + inFractionField (G 3) * inFractionField F +
      inFractionField (G 3) ^ 4 = 0
  rw [mul_comm (inFractionField (G 3))]
  exact hrel

lemma minpoly_fE : minpoly (baseField 3) fE = minPolyF := by
  have hint : IsIntegral (baseField 3) fE := ⟨minPolyF, minPolyF_monic, aeval_fE_minPolyF⟩
  exact (minpoly.eq_of_irreducible_of_monic minPolyF_irreducible aeval_fE_minPolyF minPolyF_monic).symm

lemma finrank_extensionField_3 : Module.finrank (baseField 3) (extensionField 3) = 4 := by
  have hint : IsIntegral (baseField 3) (inFractionField F) := by
    refine ⟨minPolyF, minPolyF_monic, ?_⟩
    have := congrArg Subtype.val aeval_fE_minPolyF
    simpa [minPolyF, fE, g3K] using this
  have h1 := IntermediateField.adjoin.finrank hint
  have hmin : minpoly (baseField 3) (inFractionField F) = minPolyF := by
    have hev : Polynomial.aeval (inFractionField F) minPolyF = 0 := by
      have := congrArg Subtype.val aeval_fE_minPolyF
      simpa [minPolyF, fE, g3K] using this
    exact (minpoly.eq_of_irreducible_of_monic minPolyF_irreducible hev minPolyF_monic).symm
  rw [extensionField, h1, hmin, minPolyF_natDegree]

/-- `X^3 - C g3K` is irreducible over `baseField 3`. -/
lemma irreducible_cube_g3K : Irreducible (Polynomial.X ^ 3 - Polynomial.C g3K : Polynomial (baseField 3)) := by
  have hdeg : (Polynomial.X ^ 3 - Polynomial.C g3K : Polynomial (baseField 3)).natDegree = 3 := by
    compute_degree!
  have hmon : (Polynomial.X ^ 3 - Polynomial.C g3K : Polynomial (baseField 3)).Monic := by
    monicity!
  have hno_root : ∀ u : baseField 3, u ^ 3 ≠ g3K := by
    intro u hu
    obtain ⟨p, q, hq, rfl⟩ := mem_baseField_exists_frac u
    have hq_ne : Polynomial.aeval g3K q ≠ 0 :=
      fun h => hq (aeval_g3K_injective (by simpa using h))
    rw [div_pow, div_eq_iff (pow_ne_zero 3 hq_ne)] at hu
    have heq : Polynomial.aeval g3K (p ^ 3) = Polynomial.aeval g3K (Polynomial.X * q ^ 3) := by
      simpa [map_pow, map_mul] using hu
    have hpq : p ^ 3 = Polynomial.X * q ^ 3 := aeval_g3K_injective heq
    have hp0 : p ≠ 0 := by
      intro h
      rw [h, zero_pow (by omega)] at hpq
      exact mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 3 hq) hpq.symm
    have hnd := congrArg Polynomial.natDegree hpq
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 3 hq),
      Polynomial.natDegree_X, Polynomial.natDegree_pow] at hnd
    omega
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  · intro a b hab
    by_contra hnot
    push Not at hnot
    have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact hmon.ne_zero hab
    have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hab; exact hmon.ne_zero hab
    have ha_pos : 1 ≤ a.natDegree := by
      by_contra h0
      exact hnot.1 (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree ha0]; exact_mod_cast (by omega : a.natDegree = 0)))
    have hb_pos : 1 ≤ b.natDegree := by
      by_contra h0
      exact hnot.2 (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hb0]; exact_mod_cast (by omega : b.natDegree = 0)))
    have hsum : a.natDegree + b.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    have hex_lin : ∃ c : Polynomial (baseField 3), c.natDegree = 1 ∧
        c ∣ (Polynomial.X ^ 3 - Polynomial.C g3K) := by
      by_cases ha1 : a.natDegree = 1
      · exact ⟨a, ha1, ⟨b, hab⟩⟩
      · exact ⟨b, by omega, ⟨a, by rw [mul_comm]; exact hab⟩⟩
    rcases hex_lin with ⟨c, hc1, d, hcd⟩
    have hc0 : c ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hc1; omega
    have hroot := Polynomial.exists_root_of_degree_eq_one
      (by rw [Polynomial.degree_eq_natDegree hc0, hc1]; rfl)
    rcases hroot with ⟨r, hr⟩
    have hev := congrArg (Polynomial.eval r) hcd
    rw [Polynomial.eval_mul, hr, zero_mul] at hev
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hev
    exact hno_root r (sub_eq_zero.mp hev)

/-! ## Section 4: `traceZero 3 (G 3 * F ^ 2)` -/

lemma odd_of_coeff_G3_mul_F2 {n : ℕ} (hn : PowerSeries.coeff n (G 3 * F ^ 2) ≠ 0) : Odd n := by
  rw [PowerSeries.coeff_mul] at hn
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h1 : PowerSeries.coeff p.1 (G 3) ≠ 0 := left_ne_zero_of_mul hne
  have h2 : PowerSeries.coeff p.2 (F ^ 2) ≠ 0 := right_ne_zero_of_mul hne
  rw [coeff_G3] at h1
  have hp1_odd : Odd p.1 := by
    by_cases h : ∃ k, Odd k ∧ p.1 = 3 * k ^ 2
    · rcases h with ⟨k, hk, heq⟩
      rw [heq]; exact Odd.mul (by decide) (hk.pow)
    · rw [if_neg h] at h1; exact (h1 rfl).elim
  rw [sq_eq_substPow_two, coeff_substPow] at h2
  have hp2_even : Even p.2 := by
    by_cases h : 2 ∣ p.2
    · rcases h with ⟨q, hq⟩; exact ⟨q, by omega⟩
    · rw [if_neg h] at h2; exact (h2 rfl).elim
  rw [← hp]
  exact hp1_odd.add_even hp2_even

lemma trace_gen_sq_eq_zero {K E : Type*} [Field K] [Field E] [Algebra K E]
    (pb : PowerBasis K E) (hdim : pb.dim = 4) (c₁ c₀ : K)
    (hrel : pb.gen ^ 4 = c₁ • pb.gen + c₀ • (1 : E)) :
    Algebra.trace K E (pb.gen ^ 2) = 0 := by
  rw [Algebra.trace_eq_matrix_trace pb.basis, Matrix.trace]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, pb.basis_eq_pow]
  have hrepr : ∀ (m : ℕ) (hm : m < pb.dim),
      pb.basis.repr (pb.gen ^ m) i = if i.1 = m then 1 else 0 := fun m hm => by
    rw [← pb.basis_eq_pow ⟨m, hm⟩, pb.basis.repr_self, Finsupp.single_apply]
    by_cases h : i.1 = m
    · rw [if_pos (Fin.ext h.symm), if_pos h]
    · rw [if_neg (fun he => h (congrArg Fin.val he).symm), if_neg h]
  have h0 : pb.basis.repr (1 : E) i = if i.1 = 0 then 1 else 0 := by
    simpa only [pow_zero] using hrepr 0 (by omega)
  have h1 : pb.basis.repr pb.gen i = if i.1 = 1 then 1 else 0 := by
    simpa only [pow_one] using hrepr 1 (by omega)
  have h2 : pb.basis.repr (pb.gen ^ 2) i = if i.1 = 2 then 1 else 0 := hrepr 2 (by omega)
  have h3 : pb.basis.repr (pb.gen ^ 3) i = if i.1 = 3 then 1 else 0 := hrepr 3 (by omega)
  have h5 : pb.gen ^ 2 * pb.gen ^ 3 = c₁ • (pb.gen ^ 2) + c₀ • pb.gen := by
    calc pb.gen ^ 2 * pb.gen ^ 3 = pb.gen ^ 4 * pb.gen := by ring
      _ = (c₁ • pb.gen + c₀ • (1 : E)) * pb.gen := by rw [hrel]
      _ = c₁ • (pb.gen ^ 2) + c₀ • pb.gen := by
          rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, sq]
  have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by omega
  rcases hi with hv | hv | hv | hv
  · rw [hv, pow_zero, mul_one, h2, if_neg (by omega)]
  · rw [hv, pow_one, show pb.gen ^ 2 * pb.gen = pb.gen ^ 3 by ring, h3, if_neg (by omega)]
  · rw [hv, show pb.gen ^ 2 * pb.gen ^ 2 = pb.gen ^ 4 by ring, hrel,
      map_add, map_smul, map_smul]
    simp [h1, h0, hv]
  · rw [hv, h5, map_add, map_smul, map_smul]
    simp [h2, h1, hv]

lemma traceZero_G3_mul_F2 : traceZero 3 (G 3 * F ^ 2) := by
  have hF_int_base : IsIntegral (polynomialBase 3) (inFractionField F) := by
    let gP : polynomialBase 3 := ⟨inFractionField (G 3), Algebra.subset_adjoin (Set.mem_singleton _)⟩
    refine ⟨Polynomial.X ^ 4 + Polynomial.C gP * Polynomial.X + Polynomial.C (gP ^ 4),
      by monicity!, ?_⟩
    have hrel := congrArg inFractionField F_rel_G3
    simp only [inFractionField_add, inFractionField_mul, inFractionField_pow,
      inFractionField_zero] at hrel
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    change inFractionField F ^ 4 + inFractionField (G 3) * inFractionField F +
        inFractionField (G 3) ^ 4 = 0
    rw [mul_comm (inFractionField (G 3))]
    exact hrel
  have hG_int_base : IsIntegral (polynomialBase 3) (inFractionField (G 3)) :=
    isIntegral_algebraMap (x := (⟨inFractionField (G 3), Algebra.subset_adjoin (Set.mem_singleton _)⟩ : polynomialBase 3))
  have hmem_ext : inFractionField (G 3 * F ^ 2) ∈ extensionField 3 := by
    rw [inFractionField_mul, inFractionField_pow]
    have hG_mem : inFractionField (G 3) ∈ extensionField 3 :=
      (extensionField 3).algebraMap_mem g3K
    have hF_mem : inFractionField F ∈ extensionField 3 := fE.2
    exact mul_mem hG_mem (pow_mem hF_mem 2)
  have hodd_int : oddIntegral 3 (G 3 * F ^ 2) := by
    refine ⟨hmem_ext, ?_, fun n hn => odd_of_coeff_G3_mul_F2 hn⟩
    rw [inFractionField_mul, inFractionField_pow]
    exact hG_int_base.mul (hF_int_base.pow 2)
  refine ⟨hodd_int, hmem_ext, ?_⟩
  have h_eq : (⟨inFractionField (G 3 * F ^ 2), hmem_ext⟩ : extensionField 3) =
      g3K • (fE ^ 2) := by
    apply Subtype.ext
    simp [g3K, fE, Algebra.smul_def]
  rw [h_eq, LinearMap.map_smul]
  have htr_F2 : Algebra.trace (baseField 3) (extensionField 3) (fE ^ 2) = 0 := by
    have hint : IsIntegral (baseField 3) (inFractionField F) := by
      refine ⟨minPolyF, minPolyF_monic, ?_⟩
      have := congrArg Subtype.val aeval_fE_minPolyF
      simpa [minPolyF, fE, g3K] using this
    let pb : PowerBasis (baseField 3) (extensionField 3) :=
      IntermediateField.adjoin.powerBasis hint
    have hpb_gen : pb.gen = fE := by
      apply Subtype.ext; rfl
    have hpb_dim : pb.dim = 4 := by
      have h1 : pb.dim = (minpoly (baseField 3) (inFractionField F)).natDegree := rfl
      have hmin : minpoly (baseField 3) (inFractionField F) = minPolyF := by
        have hev : Polynomial.aeval (inFractionField F) minPolyF = 0 := by
          have := congrArg Subtype.val aeval_fE_minPolyF
          simpa [minPolyF, fE, g3K] using this
        exact (minpoly.eq_of_irreducible_of_monic minPolyF_irreducible hev minPolyF_monic).symm
      rw [h1, hmin, minPolyF_natDegree]
    have hF4 : fE ^ 4 = g3K • fE + (g3K ^ 4) • (1 : extensionField 3) := by
      have h0 := aeval_fE_minPolyF
      simp only [minPolyF, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at h0
      have h2 : (2 : extensionField 3) = 0 := by
        apply Subtype.ext
        change (2 : SeriesField) = 0
        rw [← map_ofNat (algebraMap Series SeriesField) 2, two_eq_zero_series, map_zero]
      have hadd_self : ∀ z : extensionField 3, z + z = 0 := fun z => by
        rw [← two_mul, h2, zero_mul]
      have heq : fE ^ 4 + (g3K • fE + (g3K ^ 4) • (1 : extensionField 3)) = 0 := by
        simpa [Algebra.smul_def, add_assoc] using h0
      calc fE ^ 4 = fE ^ 4 + 0 := (add_zero _).symm
        _ = fE ^ 4 + ((g3K • fE + (g3K ^ 4) • (1 : extensionField 3)) +
              (g3K • fE + (g3K ^ 4) • (1 : extensionField 3))) := by rw [hadd_self]
        _ = (fE ^ 4 + (g3K • fE + (g3K ^ 4) • (1 : extensionField 3))) +
              (g3K • fE + (g3K ^ 4) • (1 : extensionField 3)) := by ring
        _ = g3K • fE + (g3K ^ 4) • (1 : extensionField 3) := by rw [heq, zero_add]
    rw [← hpb_gen]
    exact trace_gen_sq_eq_zero pb hpb_dim g3K (g3K ^ 4) (by rw [hpb_gen]; exact hF4)
  rw [htr_F2, smul_zero]

/-! ## Section 5: Non-Existence of Square/Nonsquare Decomposition & Refutation -/

noncomputable def F9 : Series := substPow 3 (by omega) (G 3)

open Classical in
lemma coeff_F9 (n : ℕ) :
    PowerSeries.coeff n F9 = if ∃ k : ℕ, Odd k ∧ n = 9 * k ^ 2 then 1 else 0 := by
  rw [F9, coeff_substPow, coeff_G3]
  by_cases h3 : 3 ∣ n
  · rw [if_pos h3]
    by_cases h : ∃ k, Odd k ∧ n / 3 = 3 * k ^ 2
    · rw [if_pos h, if_pos]
      rcases h with ⟨k, hk, hq⟩
      exact ⟨k, hk, by omega⟩
    · rw [if_neg h, if_neg]
      rintro ⟨k, hk, rfl⟩
      exact h ⟨k, hk, by omega⟩
  · rw [if_neg h3, if_neg]
    rintro ⟨k, _, rfl⟩
    exact h3 ⟨3 * k ^ 2, by ring⟩

lemma F_add_F9_cube : (F + F9) ^ 3 = G 3 := by
  have h1 : F ^ 4 + F * G 3 + (G 3) ^ 4 = 0 := F_rel_G3
  have h2 : (G 3) ^ 4 + (G 3) * F9 + F9 ^ 4 = 0 := by
    have := congrArg (substPow 3 (by omega)) F_rel_G3
    simpa [F9, G_eq_substPow 3 (by omega), map_add, map_mul, map_pow, map_zero] using this
  have hsum : (F + F9) ^ 4 + (G 3) * (F + F9) = 0 := by
    rw [add_pow_four_series]
    have h3 : (F ^ 4 + F * G 3 + (G 3) ^ 4) + ((G 3) ^ 4 + (G 3) * F9 + F9 ^ 4) = 0 := by
      rw [h1, h2, add_zero]
    have hrew : (F ^ 4 + F * G 3 + (G 3) ^ 4) + ((G 3) ^ 4 + (G 3) * F9 + F9 ^ 4) =
        (F ^ 4 + F9 ^ 4 + G 3 * (F + F9)) + ((G 3) ^ 4 + (G 3) ^ 4) := by ring
    rw [hrew, add_self_series, add_zero] at h3
    exact h3
  have hfac : (F + F9) * ((F + F9) ^ 3 + G 3) = 0 := by
    calc (F + F9) * ((F + F9) ^ 3 + G 3)
        = (F + F9) ^ 4 + (G 3) * (F + F9) := by ring
      _ = 0 := hsum
  have hne : F + F9 ≠ 0 := by
    intro h0
    have hc := congrArg (PowerSeries.coeff 1) h0
    have h1' : ∃ k : ℕ, Odd k ∧ (1 : ℕ) = k ^ 2 := ⟨1, by decide, by norm_num⟩
    rw [map_add, map_zero, coeff_F, coeff_F9, if_pos h1', if_neg] at hc
    · rw [add_zero] at hc
      exact one_ne_zero hc
    · rintro ⟨k, _, hk⟩
      have : 9 ∣ 1 := ⟨k ^ 2, hk⟩
      omega
  have hzero : (F + F9) ^ 3 + G 3 = 0 := (mul_eq_zero.mp hfac).resolve_left hne
  calc (F + F9) ^ 3 = (F + F9) ^ 3 + (G 3 + G 3) := by rw [add_self_series, add_zero]
    _ = ((F + F9) ^ 3 + G 3) + G 3 := by ring
    _ = G 3 := by rw [hzero, zero_add]

lemma b0_cube : (G 3 * (F ^ 2 + F9 ^ 2)) ^ 3 = (G 3) ^ 5 := by
  have hsq : (F ^ 2 + F9 ^ 2) ^ 3 = (G 3) ^ 2 := by
    rw [← add_pow_two_series, ← pow_mul, mul_comm 2 3, pow_mul, F_add_F9_cube]
  calc (G 3 * (F ^ 2 + F9 ^ 2)) ^ 3
      = (G 3) ^ 3 * (F ^ 2 + F9 ^ 2) ^ 3 := mul_pow _ _ 3
    _ = (G 3) ^ 3 * (G 3) ^ 2 := by rw [hsq]
    _ = (G 3) ^ 5 := by ring

lemma supportedOn_a0 : supportedOn 3 IsSquare (G 3 * F9 ^ 2) := by
  intro n hn
  rw [PowerSeries.coeff_mul] at hn
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h1 : PowerSeries.coeff p.1 (G 3) ≠ 0 := left_ne_zero_of_mul hne
  have h2 : PowerSeries.coeff p.2 (F9 ^ 2) ≠ 0 := right_ne_zero_of_mul hne
  rw [coeff_G3] at h1
  have h3p1 : 3 ∣ p.1 := by
    by_cases h : ∃ k, Odd k ∧ p.1 = 3 * k ^ 2
    · rcases h with ⟨k, _, heq⟩; exact ⟨k ^ 2, heq⟩
    · rw [if_neg h] at h1; exact (h1 rfl).elim
  rw [sq_eq_substPow_two, coeff_substPow, coeff_F9] at h2
  have h3p2 : 3 ∣ p.2 := by
    by_cases h2d : 2 ∣ p.2
    · rw [if_pos h2d] at h2
      by_cases h : ∃ k, Odd k ∧ p.2 / 2 = 9 * k ^ 2
      · rcases h with ⟨k, _, hq⟩; exact ⟨6 * k ^ 2, by omega⟩
      · rw [if_neg h] at h2; exact (h2 rfl).elim
    · rw [if_neg h2d] at h2; exact (h2 rfl).elim
  have h3n : 3 ∣ n := hp ▸ dvd_add h3p1 h3p2
  rcases h3n with ⟨q, rfl⟩
  have h0 : ((3 * q : ℕ) : ZMod 3) = 0 := by
    rw [Nat.cast_mul]
    change (0 : ZMod 3) * (q : ZMod 3) = 0
    rw [zero_mul]
  rw [h0]
  exact ⟨0, by simp⟩

lemma supportedOn_b0 : supportedOn 3 (fun r => ¬ IsSquare r) (G 3 * (F ^ 2 + F9 ^ 2)) := by
  intro n hn
  rw [PowerSeries.coeff_mul] at hn
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h1 : PowerSeries.coeff p.1 (G 3) ≠ 0 := left_ne_zero_of_mul hne
  have h2 : PowerSeries.coeff p.2 (F ^ 2 + F9 ^ 2) ≠ 0 := right_ne_zero_of_mul hne
  rw [coeff_G3] at h1
  have h3p1 : 3 ∣ p.1 := by
    by_cases h : ∃ k, Odd k ∧ p.1 = 3 * k ^ 2
    · rcases h with ⟨k, _, heq⟩; exact ⟨k ^ 2, heq⟩
    · rw [if_neg h] at h1; exact (h1 rfl).elim
  rw [map_add, sq_eq_substPow_two, sq_eq_substPow_two, coeff_substPow, coeff_substPow,
    coeff_F, coeff_F9] at h2
  have hmod2 : (p.2 : ZMod 3) = 2 := by
    by_cases h2d : 2 ∣ p.2
    · rw [if_pos h2d, if_pos h2d] at h2
      by_cases hF : ∃ k, Odd k ∧ p.2 / 2 = k ^ 2
      · rcases hF with ⟨k, hk, hq⟩
        have hnot3 : ¬(3 ∣ k) := by
          intro ⟨m, hm⟩
          have hm_odd : Odd m := by
            rcases hk with ⟨t, ht⟩
            exact ⟨(m - 1) / 2, by omega⟩
          have hF9 : ∃ m, Odd m ∧ p.2 / 2 = 9 * m ^ 2 := ⟨m, hm_odd, by rw [hq, hm]; ring⟩
          rw [if_pos ⟨k, hk, hq⟩, if_pos hF9, zmod2_add_self] at h2
          exact h2 rfl
        have hp2_eq : p.2 = 2 * k ^ 2 := by omega
        rw [hp2_eq]
        have hk_mod : k % 3 = 1 ∨ k % 3 = 2 := by omega
        have hp2_mod : (2 * k ^ 2) % 3 = 2 := by
          have hk2 : (k ^ 2) % 3 = 1 := by
            rw [sq, Nat.mul_mod]
            rcases hk_mod with h | h <;> rw [h]
          rw [Nat.mul_mod, hk2]
        have hcast : ((2 * k ^ 2 : ℕ) : ZMod 3) = (((2 * k ^ 2) % 3 : ℕ) : ZMod 3) := by
          rw [ZMod.natCast_mod]
        rw [hcast, hp2_mod]; rfl
      · have hF9 : ¬(∃ m, Odd m ∧ p.2 / 2 = 9 * m ^ 2) := by
          rintro ⟨m, hm, hq⟩
          exact hF ⟨3 * m, Odd.mul (by decide) hm, by rw [hq]; ring⟩
        rw [if_neg hF, if_neg hF9, add_zero] at h2
        exact (h2 rfl).elim
    · rw [if_neg h2d, if_neg h2d, add_zero] at h2
      exact (h2 rfl).elim
  rw [← hp, Nat.cast_add]
  rcases h3p1 with ⟨q, hq⟩
  rw [hq]
  have hq0 : ((3 * q : ℕ) : ZMod 3) = 0 := by
    rw [Nat.cast_mul]
    change (0 : ZMod 3) * (q : ZMod 3) = 0
    rw [zero_mul]
  rw [hq0, zero_add, hmod2]
  decide

lemma not_exists_cube_root_of_finrank_four {K E : Type*} [Field K] [Field E] [Algebra K E]
    (hdim : Module.finrank K E = 4) (c : K)
    (hirr : Irreducible (Polynomial.X ^ 3 - Polynomial.C c : Polynomial K))
    (u : E) (hu : u ^ 3 = algebraMap K E c) : False := by
  have hu_root : Polynomial.aeval u (Polynomial.X ^ 3 - Polynomial.C c) = 0 := by
    simp [hu]
  have hu_minpoly : minpoly K u = Polynomial.X ^ 3 - Polynomial.C c :=
    (minpoly.eq_of_irreducible_of_monic hirr hu_root (by monicity!)).symm
  have hu_int : IsIntegral K u := ⟨Polynomial.X ^ 3 - Polynomial.C c, by monicity!, hu_root⟩
  let L : IntermediateField K E := IntermediateField.adjoin K {u}
  have hL_dim : Module.finrank K L = 3 := by
    rw [IntermediateField.adjoin.finrank hu_int, hu_minpoly]
    compute_degree!
  have hmul : Module.finrank K L * Module.finrank L E = Module.finrank K E :=
    Module.finrank_mul_finrank K L E
  rw [hL_dim, hdim] at hmul
  omega

lemma disproof_main :
    ¬ (∀ N : ℕ, N.Prime → Odd N →
        {g : Series | traceZero N g} =
          {g : Series | ∃ a b : Series,
            oddIntegral N a ∧ supportedOn N IsSquare a ∧
            oddIntegral N b ∧ supportedOn N (fun r ↦ ¬ IsSquare r) b ∧ a + b = g}) := by
  intro hmain
  have h3 := hmain 3 Nat.prime_three (by decide)
  have hmem_lhs : G 3 * F ^ 2 ∈ {g : Series | traceZero 3 g} := traceZero_G3_mul_F2
  rw [h3] at hmem_lhs
  rcases hmem_lhs with ⟨a, b, _, ha_sq, hb_odd, hb_nsq, hab⟩
  -- Deduce `b = G 3 * (F ^ 2 + F9 ^ 2)` by comparing square and nonsquare coefficients mod 3.
  have hb_eq : b = G 3 * (F ^ 2 + F9 ^ 2) := by
    ext n
    by_cases hsq : IsSquare (n : ZMod 3)
    · have hb0 : PowerSeries.coeff n b = 0 := by
        by_contra hne; exact hb_nsq n hne hsq
      have hb0' : PowerSeries.coeff n (G 3 * (F ^ 2 + F9 ^ 2)) = 0 := by
        by_contra hne; exact supportedOn_b0 n hne hsq
      rw [hb0, hb0']
    · have ha0 : PowerSeries.coeff n a = 0 := by
        by_contra hne; exact hsq (ha_sq n hne)
      have ha0' : PowerSeries.coeff n (G 3 * F9 ^ 2) = 0 := by
        by_contra hne; exact hsq (supportedOn_a0 n hne)
      have hsum_eq : a + b = G 3 * F9 ^ 2 + G 3 * (F ^ 2 + F9 ^ 2) := by
        rw [hab]
        calc G 3 * F ^ 2 = G 3 * F ^ 2 + (G 3 * F9 ^ 2 + G 3 * F9 ^ 2) := by
              rw [add_self_series, add_zero]
          _ = G 3 * F9 ^ 2 + G 3 * (F ^ 2 + F9 ^ 2) := by ring
      have hc := congrArg (PowerSeries.coeff n) hsum_eq
      simp only [map_add, ha0, ha0', zero_add] at hc
      exact hc
  -- Extract a cube root `u` of `g3K` in `extensionField 3`.
  have hb0_mem : inFractionField (G 3 * (F ^ 2 + F9 ^ 2)) ∈ extensionField 3 := by
    rw [← hb_eq]; exact hb_odd.1
  let bE : extensionField 3 := ⟨inFractionField (G 3 * (F ^ 2 + F9 ^ 2)), hb0_mem⟩
  have hgK_ne : g3K ≠ 0 := by
    intro h0
    have h1 : inFractionField (G 3) = 0 := congrArg Subtype.val h0
    have h2 : G 3 = 0 := IsFractionRing.injective Series SeriesField (by simpa [inFractionField] using h1)
    have h3 := congrArg (PowerSeries.coeff 3) h2
    have h3' : ∃ k : ℕ, Odd k ∧ (3 : ℕ) = 3 * k ^ 2 := ⟨1, by decide, by norm_num⟩
    rw [coeff_G3, if_pos h3', map_zero] at h3
    exact one_ne_zero h3
  have hbE_cube : bE ^ 3 = (algebraMap (baseField 3) (extensionField 3) g3K) ^ 5 := by
    apply Subtype.ext
    have h := congrArg inFractionField b0_cube
    simpa [bE, g3K] using h
  have hbE_ne : bE ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hbE_cube
    have h5 : (algebraMap (baseField 3) (extensionField 3) g3K) ^ 5 ≠ 0 :=
      pow_ne_zero 5 ((algebraMap (baseField 3) (extensionField 3)).injective.ne hgK_ne)
    exact h5 hbE_cube.symm
  let u : extensionField 3 := (algebraMap (baseField 3) (extensionField 3) g3K) ^ 2 / bE
  have hu_cube : u ^ 3 = algebraMap (baseField 3) (extensionField 3) g3K := by
    dsimp only [u]
    rw [div_pow, ← pow_mul, hbE_cube]
    have hne : (algebraMap (baseField 3) (extensionField 3) g3K) ^ 5 ≠ 0 :=
      pow_ne_zero 5 ((algebraMap (baseField 3) (extensionField 3)).injective.ne hgK_ne)
    rw [div_eq_iff hne]
    ring
  -- `u` generates a degree-3 intermediate field inside the degree-4 extension `extensionField 3`.
  exact not_exists_cube_root_of_finrank_four finrank_extensionField_3 g3K irreducible_cube_g3K u hu_cube

end OMA.P_mo_138495

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_138495.main) :=
  OMA.P_mo_138495.disproof_main
