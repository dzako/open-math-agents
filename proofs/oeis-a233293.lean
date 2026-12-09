/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement by @Interne52105110 (upstream commit co-credits Claude Fable 5.2), statement commit 4d68f46a2a013d13e40d9948fd8395d1d27dd037, based on Jon E. Schoenfield and OEIS A233293.
Proof adapted from @cdev9, lefttosolve2/open-math-agents PR #226984.
Source: https://github.com/cdev9/open-math-agents/blob/363fa6baf43c8685de68a5352fac313c2f6a5ac8/proofs/oeis-a233293.lean
Source commit: 363fa6baf43c8685de68a5352fac313c2f6a5ac8
Changes: added attribution and normalized line endings.
-/

import OMAStatements.S_oeis_a233293
import Mathlib

namespace OMA.Aux233293
open OMA.S_oeis_a233293

theorem step_even (x : ℕ) : step (2 * x) = x := by
  unfold step; simp

theorem step_odd (x : ℕ) (h : x % 2 = 1) : step x = 3 * x + 1 := by
  unfold step; simp [h]

theorem iter_pow (a : ℕ) : ∀ i, i ≤ a → step^[i] (2^a) = 2^(a - i) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    rw [Function.iterate_succ_apply', ih (by omega)]
    have : a - i = (a - (i+1)) + 1 := by omega
    rw [this, pow_succ, mul_comm, step_even]

theorem char (m a : ℕ) (hm : m = 2^a) (S : Finset ℕ)
    (hpos : ∀ z ∈ S, 0 < z ∧ z ≤ m)
    (hmem : m ∈ S)
    (hclosed : ∀ z ∈ S, ∀ w, w ≤ m → step w = z → w ≠ 1 → w ∈ S)
    (hreach : ∀ z ∈ S, ∃ k, step^[k] z = m ∧ ∀ i < k, step^[i] z ∈ S ∧ step^[i] z ≠ 1) :
    {x | 0 < x ∧ IsMaxOfTrajectory x m} = (S : Set ℕ) := by
  ext x
  simp only [Set.mem_ofPred_eq, Finset.mem_coe]
  constructor
  · rintro ⟨_, ⟨k, hk, hk1⟩, hbound⟩
    have key : ∀ k x, step^[k] x = m → (∀ j < k, step^[j] x ≠ 1) →
        (∀ j ≤ k, step^[j] x ≤ m) → x ∈ S := by
      intro k
      induction k with
      | zero => intro x hx _ _; simp at hx; rw [hx]; exact hmem
      | succ k ih =>
        intro x hx h1 hle
        have hx' : step x ∈ S := by
          apply ih (step x)
          · rwa [← Function.iterate_succ_apply]
          · intro j hj; have := h1 (j+1) (by omega); rwa [Function.iterate_succ_apply] at this
          · intro j hj; have := hle (j+1) (by omega); rwa [Function.iterate_succ_apply] at this
        exact hclosed _ hx' x (by simpa using hle 0 (by omega)) rfl (by simpa using h1 0 (by omega))
    apply key k x hk hk1
    intro j hj
    apply hbound
    exact ⟨j, rfl, fun i hi => hk1 i (by omega)⟩
  · intro hx
    refine ⟨(hpos x hx).1, ?_, ?_⟩
    · obtain ⟨k, hk, hk'⟩ := hreach x hx
      exact ⟨k, hk, fun i hi => (hk' i hi).2⟩
    · rintro y ⟨k', hk', hk'1⟩
      obtain ⟨k, hk, hk2⟩ := hreach x hx
      rcases lt_or_ge k' k with h | h
      · rw [← hk']; exact (hpos _ (hk2 k' h).1).2
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
        have e1 : step^[k + d] x = step^[d] m := by
          rw [add_comm, Function.iterate_add_apply, hk]
        have hd : d ≤ a := by
          by_contra hcon
          have := hk'1 (k + a) (by omega)
          rw [add_comm, Function.iterate_add_apply, hk, hm, iter_pow a a le_rfl] at this
          simp at this
        rw [← hk', e1, hm, iter_pow a d hd]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-! Itinerary -/

def B (f k s : ℕ) : ℕ :=
  if (1 ≤ f ∧ k = 1) ∨ (2 ≤ f ∧ k = 3) then 2 else if 3^(k+2) < 2^(s+4) then 1 else 2

def Sx (f : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => Sx f k + B f k (Sx f k)

def bb (f k : ℕ) : ℕ := B f k (Sx f k)

def Cx (f : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => 2^(bb f k) * Cx f k + 3^(k+1)

def len (f k : ℕ) : ℕ := if 3^(k+1) < 2^(Sx f k + 2) then 2 else 3

def T (f k : ℕ) : ℕ := if bb f k = 1 then 2 else 1

def yy (f m : ℕ) : ℕ → ℕ
  | 0 => (m - 1) / 3
  | k+1 => (2^(bb f k) * yy f m k - 1) / 3

def Good (f m k : ℕ) : Prop := m % 3 = 1 ∧ ∀ j < k, yy f m j % 3 = T f j

theorem Sx_succ (f k : ℕ) : Sx f (k+1) = Sx f k + bb f k := rfl

theorem bb_cases (f k : ℕ) : bb f k = 1 ∨ bb f k = 2 := by
  unfold bb B; split_ifs <;> simp

theorem T_spec (f k y : ℕ) (h : y % 3 = T f k) : (2^(bb f k) * y) % 3 = 1 := by
  unfold T at h
  rcases bb_cases f k with hb | hb <;> rw [hb] at h ⊢ <;> simp at h <;> omega

theorem Sx1 (f : ℕ) : Sx f 1 = 1 := by
  simp [Sx, B]

theorem band (f : ℕ) (hf : f ≤ 2) : ∀ k, 2^(Sx f k + 1) < 3^(k+1) ∧ 3^(k+1) < 2^(Sx f k + 3) := by
  intro k
  induction k with
  | zero => simp [Sx]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Sx_succ]
    unfold bb B
    by_cases hF : (1 ≤ f ∧ k = 1) ∨ (2 ≤ f ∧ k = 3)
    · rw [if_pos hF]
      rcases hF with ⟨hf1, rfl⟩ | ⟨hf2, rfl⟩
      · rw [Sx1]; norm_num
      · have hf2' : f = 2 := by omega
        subst hf2'
        have : Sx 2 3 = 4 := by simp [Sx, B]
        rw [this]; norm_num
    · rw [if_neg hF]
      split_ifs with hr
      · constructor
        · rw [show Sx f k + 1 + 1 = (Sx f k + 1) + 1 by ring, pow_succ, pow_succ 3 (k+1)]
          omega
        · rw [show Sx f k + 1 + 3 = Sx f k + 4 by ring]; exact hr
      · have e1 : 2^(Sx f k + 4) = 2 * 2^(Sx f k + 3) := by ring
        have e2 : 3^(k+2) = 3 * 3^(k+1) := by ring
        have e3 : 2^(Sx f k + 5) = 4 * 2^(Sx f k + 3) := by ring
        refine ⟨?_, ?_⟩
        · rw [show Sx f k + 2 + 1 = Sx f k + 3 by ring, show k+1+1 = k+2 by ring]
          omega
        · rw [show Sx f k + 2 + 3 = Sx f k + 5 by ring, show k+1+1 = k+2 by ring]
          omega

end OMA.Aux233293
namespace OMA.Aux233293
open OMA.S_oeis_a233293

theorem good_mono {f m k k' : ℕ} (h : Good f m k) (hk : k' ≤ k) : Good f m k' :=
  ⟨h.1, fun j hj => h.2 j (by omega)⟩

theorem exact (f m : ℕ) : ∀ k, Good f m k → 3^(k+1) * yy f m k + Cx f k = 2^(Sx f k) * m := by
  intro k
  induction k with
  | zero =>
    intro h
    simp only [yy, Cx, Sx, pow_zero, one_mul, zero_add, pow_one]
    have := h.1
    omega
  | succ k ih =>
    intro h
    have h1 := ih (good_mono h (by omega))
    have hr : (2^(bb f k) * yy f m k) % 3 = 1 := T_spec f k _ (h.2 k (by omega))
    have h3 : 3 * yy f m (k+1) + 1 = 2^(bb f k) * yy f m k := by
      show 3 * ((2^(bb f k) * yy f m k - 1) / 3) + 1 = _
      omega
    rw [Cx, Sx_succ]
    have : 3^(k+1+1) * yy f m (k+1) + (2^(bb f k) * Cx f k + 3^(k+1))
        = 3^(k+1) * (3 * yy f m (k+1) + 1) + 2^(bb f k) * Cx f k := by ring
    rw [this, h3]
    calc 3^(k+1) * (2^(bb f k) * yy f m k) + 2^(bb f k) * Cx f k
        = 2^(bb f k) * (3^(k+1) * yy f m k + Cx f k) := by ring
      _ = 2^(bb f k) * (2^(Sx f k) * m) := by rw [h1]
      _ = 2^(Sx f k + bb f k) * m := by rw [pow_add]; ring

theorem step_rel (f m k : ℕ) (h : Good f m (k+1)) :
    3 * yy f m (k+1) + 1 = 2^(bb f k) * yy f m k := by
  have hr : (2^(bb f k) * yy f m k) % 3 = 1 := T_spec f k _ (h.2 k (by omega))
  show 3 * ((2^(bb f k) * yy f m k - 1) / 3) + 1 = _
  omega

theorem shift (f m k Z : ℕ) (h : Good f m k) :
    (∀ j ≤ k, yy f (m + 3^(k+1) * Z) j = yy f m j + 2^(Sx f j) * 3^(k-j) * Z) ∧
    Good f (m + 3^(k+1) * Z) k := by
  have hj : ∀ j ≤ k, yy f (m + 3^(k+1) * Z) j = yy f m j + 2^(Sx f j) * 3^(k-j) * Z := by
    intro j
    induction j with
    | zero =>
      intro _
      have hm := h.1
      simp only [yy, Sx, pow_zero, one_mul, Nat.sub_zero]
      have : 3^(k+1) * Z = 3 * (3^k * Z) := by ring
      rw [this]
      omega
    | succ j ih =>
      intro hjk
      have ih' := ih (by omega)
      have hr : (2^(bb f j) * yy f m j) % 3 = 1 := T_spec f j _ (h.2 j (by omega))
      show (2^(bb f j) * yy f (m + 3^(k+1) * Z) j - 1) / 3
        = (2^(bb f j) * yy f m j - 1) / 3 + 2^(Sx f (j+1)) * 3^(k-(j+1)) * Z
      rw [ih', Sx_succ]
      have e : 3^(k-j) = 3 * 3^(k-(j+1)) := by
        rw [← pow_succ']; congr 1; omega
      have : 2^(bb f j) * (yy f m j + 2^(Sx f j) * 3^(k-j) * Z)
          = 2^(bb f j) * yy f m j + 3 * (2^(Sx f j + bb f j) * 3^(k-(j+1)) * Z) := by
        rw [e, pow_add]; ring
      rw [this]
      omega
  refine ⟨hj, ?_, ?_⟩
  · have := h.1
    rw [show 3^(k+1) * Z = 3 * (3^k * Z) by ring, Nat.add_mul_mod_self_left]
    exact this
  · intro j hjk
    rw [hj j (by omega)]
    have e : 3^(k-j) = 3 * 3^(k-(j+1)) := by rw [← pow_succ']; congr 1; omega
    rw [e, show 2^(Sx f j) * (3 * 3^(k-(j+1))) * Z = 3 * (2^(Sx f j) * 3^(k-(j+1)) * Z) by ring]
    rw [Nat.add_mul_mod_self_left]
    exact h.2 j hjk

theorem pow4 (k : ℕ) : ∃ v, 4^(3^k) = 1 + 3^(k+1) + 3^(k+2) * v := by
  induction k with
  | zero => exact ⟨0, by norm_num⟩
  | succ k ih =>
    obtain ⟨v, hv⟩ := ih
    refine ⟨v + 3^k * (1 + 3*v)^2 + 3^(2*k) * (1 + 3*v)^3, ?_⟩
    rw [pow_succ 3 k, pow_mul, hv]
    ring

theorem powP (k : ℕ) : ∀ i, ∃ w, (4^(3^k))^i = 1 + i * 3^(k+1) + 3^(k+2) * w := by
  obtain ⟨v, hv⟩ := pow4 k
  intro i
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨v + w + i * 3^k + i * 3^(k+1) * v + 3^(k+1) * w + 3^(k+2) * w * v, ?_⟩
    rw [pow_succ, hw, hv]
    ring

theorem pick (y a r : ℕ) (ha : a % 3 ≠ 0) (hr : r < 3) : ∃ i < 3, (y + a * i) % 3 = r := by
  have : a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hy3 : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases this with ha1 | ha1 <;> rcases hy3 with hy | hy | hy <;> rcases hr3 with rfl | rfl | rfl
  all_goals first
    | exact ⟨0, by norm_num, by omega⟩
    | exact ⟨1, by norm_num, by omega⟩
    | exact ⟨2, by norm_num, by omega⟩

theorem lift (f e k r : ℕ) (hr : r < 3) (h : Good f (4^e) k) :
    ∃ e', Good f (4^e') k ∧ yy f (4^e') k % 3 = r := by
  have key : ∀ i, ∃ Z, 4^(e + 3^k * i) = 4^e + 3^(k+1) * Z ∧ Z % 3 = (4^e * i) % 3 := by
    intro i
    obtain ⟨w, hw⟩ := powP k i
    refine ⟨4^e * i + 3 * (4^e * w), ?_, ?_⟩
    · rw [pow_add, pow_mul, hw]; ring
    · rw [Nat.add_mul_mod_self_left]
  have hc : (2^(Sx f k) * 4^e) % 3 ≠ 0 := by
    intro h0
    have h3 : 3 ∣ 2^(Sx f k) * 4^e := Nat.dvd_of_mod_eq_zero h0
    have hp : Nat.Prime 3 := by norm_num
    rcases (Nat.Prime.dvd_mul hp).1 h3 with h1 | h1
    · have := Nat.Prime.dvd_of_dvd_pow hp h1; omega
    · have := Nat.Prime.dvd_of_dvd_pow hp h1; omega
  obtain ⟨i, _, hi⟩ := pick (yy f (4^e) k) (2^(Sx f k) * 4^e) r hc hr
  obtain ⟨Z, hZ, hZ3⟩ := key i
  obtain ⟨h1, h2⟩ := shift f (4^e) k Z h
  refine ⟨e + 3^k * i, ?_, ?_⟩
  · rw [hZ]; exact h2
  · rw [hZ, h1 k le_rfl, Nat.sub_self, pow_zero, mul_one, ← hi]
    have hm : Z ≡ 4^e * i [MOD 3] := hZ3
    have := (hm.mul_left (2^(Sx f k))).add_left (yy f (4^e) k)
    rw [mul_assoc]; exact this

theorem exists_good (f : ℕ) : ∀ k, ∃ e, Good f (4^e) k := by
  intro k
  induction k with
  | zero => exact ⟨0, by simp [Good]⟩
  | succ k ih =>
    obtain ⟨e, he⟩ := ih
    have hT : T f k < 3 := by unfold T; split_ifs <;> norm_num
    obtain ⟨e', he', hy⟩ := lift f e k (T f k) hT he
    exact ⟨e', he'.1, fun j hj => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
      · exact he'.2 j h
      · rw [h]; exact hy⟩

theorem exists_final (f K N0 : ℕ) :
    ∃ e, Good f (4^e) K ∧ yy f (4^e) K % 3 = 0 ∧ N0 < 4^e := by
  obtain ⟨e, he⟩ := exists_good f K
  obtain ⟨e', he', hy⟩ := lift f e K 0 (by norm_num) he
  obtain ⟨w, hw⟩ := powP (K+1) N0
  have hm : 4^(e' + 3^(K+1) * N0)
      = 4^e' + 3^(K+1) * (3 * (4^e' * N0 + 3 * 4^e' * w)) := by
    rw [pow_add, pow_mul, hw]; ring
  obtain ⟨h1, h2⟩ := shift f (4^e') K (3 * (4^e' * N0 + 3 * 4^e' * w)) he'
  refine ⟨e' + 3^(K+1) * N0, ?_, ?_, ?_⟩
  · rw [hm]; exact h2
  · rw [hm, h1 K le_rfl]
    rw [show 2^(Sx f K) * 3^(K-K) * (3 * (4^e' * N0 + 3 * 4^e' * w))
        = 3 * (2^(Sx f K) * 3^(K-K) * (4^e' * N0 + 3 * 4^e' * w)) by ring]
    rw [Nat.add_mul_mod_self_left]; exact hy
  · have h4 : N0 < 4^N0 := Nat.lt_pow_self (by norm_num)
    have h5 : 4^N0 ≤ 4^(e' + 3^(K+1) * N0) := Nat.pow_le_pow_right (by norm_num) (by
      have : N0 ≤ 3^(K+1) * N0 := Nat.le_mul_of_pos_left N0 (by positivity)
      omega)
    omega

end OMA.Aux233293
namespace OMA.Aux233293
open OMA.S_oeis_a233293

theorem len_cases (f k : ℕ) : len f k = 2 ∨ len f k = 3 := by
  unfold len; split_ifs <;> simp

theorem lenspec (f k : ℕ) (hf : f ≤ 2) :
    2^(Sx f k + len f k - 1) ≤ 3^(k+1) ∧ 3^(k+1) < 2^(Sx f k + len f k) := by
  obtain ⟨h1, h2⟩ := band f hf k
  unfold len
  split_ifs with h
  · refine ⟨?_, h⟩
    rw [show Sx f k + 2 - 1 = Sx f k + 1 by omega]; omega
  · refine ⟨?_, h2⟩
    rw [show Sx f k + 3 - 1 = Sx f k + 2 by omega]; omega

theorem bb_lt_len (f k : ℕ) (hf : f ≤ 2) : bb f k < len f k := by
  rcases bb_cases f k with hb | hb
  · rw [hb]; rcases len_cases f k with h | h <;> omega
  · rw [hb]
    obtain ⟨h1, h2⟩ := band f hf k
    have hb' := hb
    unfold bb B at hb'
    unfold len
    split_ifs at hb' with hF hr
    · rcases hF with ⟨_, rfl⟩ | ⟨hf2, rfl⟩
      · rw [if_neg]
        · norm_num
        · rw [Sx1]; norm_num
      · have : f = 2 := by omega
        subst this
        have : Sx 2 3 = 4 := by simp [Sx, B]
        rw [if_neg]
        · norm_num
        · rw [this]; norm_num
    · exact absurd hb' (by norm_num)
    · rw [if_neg]
      · norm_num
      · have e1 : 2^(Sx f k + 4) = 4 * 2^(Sx f k + 2) := by ring
        have e2 : 3^(k+2) = 3 * 3^(k+1) := by ring
        omega

theorem tail_step (f k : ℕ) (hF : ¬((1 ≤ f ∧ k = 1) ∨ (2 ≤ f ∧ k = 3)))
    (h1 : 2^(Sx f k + 2) < 3^(k+1)) (h2 : 3^(k+1) < 2^(Sx f k + 3)) :
    2^(Sx f (k+1) + 2) < 3^(k+2) ∧ 3^(k+2) < 2^(Sx f (k+1) + 3) := by
  rw [Sx_succ]
  unfold bb B
  rw [if_neg hF]
  have e2 : 3^(k+2) = 3 * 3^(k+1) := by ring
  split_ifs with hr
  · have e1 : 2^(Sx f k + 1 + 2) = 2 * 2^(Sx f k + 2) := by ring
    have e3 : 2^(Sx f k + 1 + 3) = 2^(Sx f k + 4) := by ring
    rw [e1, e3]; omega
  · have e1 : 2^(Sx f k + 2 + 2) = 2^(Sx f k + 4) := by ring
    have e3 : 2^(Sx f k + 2 + 3) = 4 * 2^(Sx f k + 3) := by ring
    have e4 : 2^(Sx f k + 4) = 2 * 2^(Sx f k + 3) := by ring
    have hne : 2^(Sx f k + 4) ≠ 3^(k+2) := by
      intro heq
      have h2' : 2 ∣ 3^(k+2) := by rw [← heq]; exact dvd_pow_self 2 (by omega)
      have : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2'
      omega
    rw [e1, e3]; omega

theorem len3_tail (f : ℕ) (hf : f ≤ 2) : ∀ d,
    2^(Sx f (2*f+1+d) + 2) < 3^(2*f+1+d+1) ∧ 3^(2*f+1+d+1) < 2^(Sx f (2*f+1+d) + 3) := by
  intro d
  induction d with
  | zero => interval_cases f <;> simp [Sx, B]
  | succ d ih =>
    exact tail_step f (2*f+1+d) (by omega) ih.1 ih.2

theorem len_eq3 (f k : ℕ) (h1 : 2^(Sx f k + 2) < 3^(k+1)) : len f k = 3 := by
  unfold len; rw [if_neg (by omega)]

theorem len_sum (f : ℕ) (hf : f ≤ 2) : ∀ d,
    (∑ k ∈ Finset.range (2*f+1+d), len f k) + f + 1 = 3 * (2*f+1+d) := by
  intro d
  induction d with
  | zero => interval_cases f <;> simp [Finset.sum_range_succ, len, Sx, B]
  | succ d ih =>
    rw [show 2*f+1+(d+1) = (2*f+1+d)+1 by ring, Finset.sum_range_succ,
      len_eq3 f _ (len3_tail f hf d).1]
    omega

end OMA.Aux233293
namespace OMA.Aux233293
open OMA.S_oeis_a233293

theorem iter_half (y : ℕ) : ∀ j i, i ≤ j → step^[i] (2^j * y) = 2^(j-i) * y := by
  intro j i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    rw [Function.iterate_succ_apply', ih (by omega)]
    have : j - i = (j - (i+1)) + 1 := by omega
    rw [this, pow_succ, show 2^(j-(i+1)) * 2 * y = 2 * (2^(j-(i+1)) * y) by ring, step_even]

theorem oddpart_aux {i j u v : ℕ} (hu : u % 2 = 1) (h : 2^i * u = 2^j * v) (hij : i < j) :
    False := by
  have e : 2^j = 2^i * 2^(j-i) := by rw [← pow_add]; congr 1; omega
  rw [e, mul_assoc] at h
  have h2 := Nat.eq_of_mul_eq_mul_left (by positivity) h
  have e2 : 2^(j-i) = 2 * 2^(j-i-1) := by rw [← pow_succ']; congr 1; omega
  rw [e2, mul_assoc] at h2
  omega

theorem oddpart {i j u v : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1) (h : 2^i * u = 2^j * v) :
    i = j ∧ u = v := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact (oddpart_aux hu h hij).elim
  · exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) h⟩
  · exact (oddpart_aux hv h.symm hij).elim

def tset (f K m : ℕ) : Finset ℕ :=
  insert m ((Finset.range (K+1)).biUnion
    (fun k => (Finset.range (len f k)).image (fun j => 2^j * yy f m k)))

theorem mem_tset (f K m z : ℕ) :
    z ∈ tset f K m ↔ z = m ∨ ∃ k ≤ K, ∃ j < len f k, z = 2^j * yy f m k := by
  unfold tset
  simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro (h | ⟨k, hk, j, hj, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k, by omega, j, hj, rfl⟩
  · rintro (h | ⟨k, hk, j, hj, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k, by omega, j, hj, rfl⟩

theorem tree_count (f K e m : ℕ) (hm : m = 4^e) (hf : f ≤ 2) (hG : Good f m K)
    (h0 : yy f m K % 3 = 0)
    (hbig : 64 + 8 * (∑ k ∈ Finset.range (K+1), Cx f k) < m) :
    {x | 0 < x ∧ IsMaxOfTrajectory x m}.ncard = 1 + ∑ k ∈ Finset.range (K+1), len f k := by
  have hm2 : m = 2^(2*e) := by rw [hm, pow_mul]; norm_num
  have hCk : ∀ k ≤ K, 8 * Cx f k < m := by
    intro k hk
    have : Cx f k ≤ ∑ k ∈ Finset.range (K+1), Cx f k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
    omega
  have hex : ∀ k ≤ K, 3^(k+1) * yy f m k + Cx f k = 2^(Sx f k) * m :=
    fun k hk => exact f m k (good_mono hG hk)
  have hrel : ∀ k < K, 3 * yy f m (k+1) + 1 = 2^(bb f k) * yy f m k :=
    fun k hk => step_rel f m k (good_mono hG hk)
  have hex0 : 3 * yy f m 0 + 1 = m := by
    have := hex 0 (by omega)
    simp only [Cx, Sx, pow_zero, one_mul, zero_add, pow_one] at this
    exact this
  have hbd : ∀ k ≤ K, 2^(len f k - 1) * yy f m k ≤ m ∧ m < 2^(len f k) * yy f m k := by
    intro k hk
    obtain ⟨l1, l2⟩ := lenspec f k hf
    have hx := hex k hk
    have hC := hCk k hk
    have hl := len_cases f k
    have h3pos : 0 < 3^(k+1) := by positivity
    constructor
    · apply Nat.le_of_mul_le_mul_left _ h3pos
      calc 3^(k+1) * (2^(len f k - 1) * yy f m k)
          = 2^(len f k - 1) * (3^(k+1) * yy f m k) := by ring
        _ ≤ 2^(len f k - 1) * (3^(k+1) * yy f m k + Cx f k) := Nat.mul_le_mul_left _ (by omega)
        _ = 2^(len f k - 1) * (2^(Sx f k) * m) := by rw [hx]
        _ = 2^(Sx f k + len f k - 1) * m := by
            rw [show Sx f k + len f k - 1 = Sx f k + (len f k - 1) by omega, pow_add]; ring
        _ ≤ 3^(k+1) * m := Nat.mul_le_mul_right _ l1
    · have hP : 3^(k+1) + 1 ≤ 2^(Sx f k + len f k) := l2
      have e1 : 3^(k+1) * (2^(len f k) * yy f m k) + 2^(len f k) * Cx f k
          = 2^(Sx f k + len f k) * m := by
        calc 3^(k+1) * (2^(len f k) * yy f m k) + 2^(len f k) * Cx f k
            = 2^(len f k) * (3^(k+1) * yy f m k + Cx f k) := by ring
          _ = 2^(len f k) * (2^(Sx f k) * m) := by rw [hx]
          _ = 2^(Sx f k + len f k) * m := by rw [pow_add]; ring
      have e2 : 2^(len f k) * Cx f k < m := by
        rcases hl with h | h <;> rw [h] <;> norm_num <;> omega
      have e3 : 3^(k+1) * m + m ≤ 2^(Sx f k + len f k) * m := by
        have := Nat.mul_le_mul_right m hP
        rw [add_mul, one_mul] at this; exact this
      by_contra hcon
      have hcon' : 2^(len f k) * yy f m k ≤ m := not_lt.mp hcon
      have : 3^(k+1) * (2^(len f k) * yy f m k) ≤ 3^(k+1) * m := Nat.mul_le_mul_left _ hcon'
      omega
  have hodd : ∀ k ≤ K, yy f m k % 2 = 1 ∧ 8 ≤ yy f m k := by
    have hmeven : m % 2 = 0 := by
      have he : e ≠ 0 := by rintro rfl; simp [hm] at hbig
      obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
      rw [hm, pow_succ]; omega
    intro k hk
    constructor
    · cases k with
      | zero => omega
      | succ k =>
        have := hrel k (by omega)
        rcases bb_cases f k with hb | hb <;> rw [hb] at this <;> norm_num at this <;> omega
    · obtain ⟨_, h2⟩ := hbd k hk
      rcases len_cases f k with h | h <;> rw [h] at h2 <;> norm_num at h2 <;> omega
  have hres : ∀ k < K, yy f m k % 3 = T f k := fun k hk => hG.2 k hk
  have hbranch : ∀ k ≤ K, ∀ j, 1 ≤ j → j < len f k → (2^j * yy f m k) % 3 = 1 →
      k < K ∧ j = bb f k := by
    intro k hk j hj1 hj2 hmod
    have hl : len f k ≤ 3 := by rcases len_cases f k with h | h <;> omega
    have hm' : (j = 1 ∧ (2 * yy f m k) % 3 = 1) ∨ (j = 2 ∧ (4 * yy f m k) % 3 = 1) := by
      have hj : j = 1 ∨ j = 2 := by omega
      rcases hj with rfl | rfl
      · left; exact ⟨rfl, by simpa using hmod⟩
      · right; refine ⟨rfl, ?_⟩
        have : (2:ℕ)^2 = 4 := by norm_num
        rw [this] at hmod; exact hmod
    rcases lt_or_eq_of_le hk with hk' | hk'
    · refine ⟨hk', ?_⟩
      have hr := hres k hk'
      unfold T at hr
      rcases bb_cases f k with hb | hb <;> rw [hb] at hr ⊢ <;> simp at hr <;> omega
    · subst hk'
      omega
  have hpos : ∀ z ∈ tset f K m, 0 < z ∧ z ≤ m := by
    intro z hz
    rw [mem_tset] at hz
    rcases hz with rfl | ⟨k, hk, j, hj, rfl⟩
    · omega
    · have h8 := (hodd k hk).2
      have hb := (hbd k hk).1
      have hp : 2^j ≤ 2^(len f k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := Nat.mul_le_mul_right (yy f m k) hp
      have : 0 < 2^j * yy f m k := by positivity
      omega
  have hmem : m ∈ tset f K m := (mem_tset _ _ _ _).2 (Or.inl rfl)
  have hclosed : ∀ z ∈ tset f K m, ∀ w, w ≤ m → step w = z → w ≠ 1 → w ∈ tset f K m := by
    intro z hz w hwm hstep hw1
    rw [mem_tset] at hz ⊢
    by_cases hpar : w % 2 = 0
    · have hs : step w = w / 2 := by unfold step; rw [if_pos hpar]
      rw [hs] at hstep
      have hw2 : w = 2 * z := by omega
      rcases hz with rfl | ⟨k, hk, j, hj, rfl⟩
      · omega
      · right
        refine ⟨k, hk, j+1, ?_, by rw [hw2, pow_succ]; ring⟩
        by_contra hcon
        have hle : len f k ≤ j + 1 := by omega
        have hb := (hbd k hk).2
        have : 2^(len f k) * yy f m k ≤ 2^(j+1) * yy f m k :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hle)
        rw [hw2, show 2 * (2^j * yy f m k) = 2^(j+1) * yy f m k by ring] at hwm
        omega
    · have hs : step w = 3 * w + 1 := by unfold step; rw [if_neg hpar]
      rw [hs] at hstep
      rcases hz with rfl | ⟨k, hk, j, hj, rfl⟩
      · right
        refine ⟨0, by omega, 0, by rcases len_cases f 0 with h | h <;> omega, ?_⟩
        simp only [pow_zero, one_mul]
        omega
      · have hjpos : 1 ≤ j := by
          by_contra h0'
          have : j = 0 := by omega
          subst this
          have := (hodd k hk).1
          simp only [pow_zero, one_mul] at hstep
          omega
        have hmod : (2^j * yy f m k) % 3 = 1 := by omega
        obtain ⟨hkK, hjb⟩ := hbranch k hk j hjpos hj hmod
        right
        refine ⟨k+1, by omega, 0, by rcases len_cases f (k+1) with h | h <;> omega, ?_⟩
        have := hrel k hkK
        rw [← hjb] at this
        simp only [pow_zero, one_mul]
        omega
  have hreach0 : ∀ k ≤ K, ∀ j < len f k, ∃ n, step^[n] (2^j * yy f m k) = m ∧
      ∀ i < n, step^[i] (2^j * yy f m k) ∈ tset f K m ∧ step^[i] (2^j * yy f m k) ≠ 1 := by
    intro k
    induction k with
    | zero =>
      intro hk j hj
      refine ⟨j + 1, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', iter_half _ j j le_rfl, Nat.sub_self, pow_zero,
          one_mul, step_odd _ (hodd 0 hk).1]
        exact hex0
      · intro i hi
        rw [iter_half _ j i (by omega)]
        refine ⟨(mem_tset _ _ _ _).2 (Or.inr ⟨0, hk, j - i, by omega, rfl⟩), ?_⟩
        have h8 := (hodd 0 hk).2
        have hp : 1 ≤ 2^(j-i) := Nat.one_le_two_pow
        have : yy f m 0 ≤ 2^(j-i) * yy f m 0 := Nat.le_mul_of_pos_left _ hp
        omega
    | succ k ih =>
      intro hk j hj
      obtain ⟨n, hn, hn'⟩ := ih (by omega) (bb f k) (bb_lt_len f k hf)
      have hstep1 : step^[j+1] (2^j * yy f m (k+1)) = 2^(bb f k) * yy f m k := by
        rw [Function.iterate_succ_apply', iter_half _ j j le_rfl, Nat.sub_self, pow_zero,
          one_mul, step_odd _ (hodd (k+1) hk).1]
        exact hrel k (by omega)
      refine ⟨n + (j+1), ?_, ?_⟩
      · rw [Function.iterate_add_apply, hstep1, hn]
      · intro i hi
        rcases lt_or_ge i (j+1) with hij | hij
        · rw [iter_half _ j i (by omega)]
          refine ⟨(mem_tset _ _ _ _).2 (Or.inr ⟨k+1, hk, j - i, by omega, rfl⟩), ?_⟩
          have h8 := (hodd (k+1) hk).2
          have hp : 1 ≤ 2^(j-i) := Nat.one_le_two_pow
          have : yy f m (k+1) ≤ 2^(j-i) * yy f m (k+1) := Nat.le_mul_of_pos_left _ hp
          omega
        · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le hij
          rw [add_comm, Function.iterate_add_apply, hstep1]
          exact hn' i' (by omega)
  have hreach : ∀ z ∈ tset f K m, ∃ n, step^[n] z = m ∧
      ∀ i < n, step^[i] z ∈ tset f K m ∧ step^[i] z ≠ 1 := by
    intro z hz
    rw [mem_tset] at hz
    rcases hz with rfl | ⟨k, hk, j, hj, rfl⟩
    · exact ⟨0, rfl, fun i hi => absurd hi (by omega)⟩
    · exact hreach0 k hk j hj
  have hdistinct : ∀ i j, i < j → j ≤ K → yy f m i ≠ yy f m j := by
    intro i
    induction i with
    | zero =>
      intro j hij hjK heq
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have h2 := hrel j' (by omega)
      rw [← heq] at h2
      have h3 : 2^(2*e) * 1 = 2^(bb f j') * yy f m j' := by rw [mul_one, ← hm2]; omega
      obtain ⟨_, h4⟩ := oddpart (by norm_num) (hodd j' (by omega)).1 h3
      have := (hodd j' (by omega)).2
      omega
    | succ i ih =>
      intro j hij hjK heq
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have h1 := hrel i (by omega)
      have h2 := hrel j' (by omega)
      rw [heq] at h1
      have h3 : 2^(bb f i) * yy f m i = 2^(bb f j') * yy f m j' := by omega
      obtain ⟨_, h4⟩ := oddpart (hodd i (by omega)).1 (hodd j' (by omega)).1 h3
      exact ih j' (by omega) (by omega) h4
  have hcard : (tset f K m).card = 1 + ∑ k ∈ Finset.range (K+1), len f k := by
    unfold tset
    rw [Finset.card_insert_of_notMem, Finset.card_biUnion]
    · rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.card_image_of_injective _ ?_, Finset.card_range]
      intro a b hab
      have hy := (hodd k (by simp at hk; omega)).2
      have : 2^a = 2^b := Nat.eq_of_mul_eq_mul_right (by omega) hab
      exact Nat.pow_right_injective le_rfl this
    · intro k hk k' hk' hne
      simp only [Finset.coe_range, Set.mem_Iio] at hk hk'
      rw [Function.onFun, Finset.disjoint_left]
      intro z hz hz'
      simp only [Finset.mem_image, Finset.mem_range] at hz hz'
      obtain ⟨a, ha, rfl⟩ := hz
      obtain ⟨b, hb, hab⟩ := hz'
      obtain ⟨_, h4⟩ := oddpart (hodd k' (by omega)).1 (hodd k (by omega)).1 hab
      rcases lt_or_gt_of_ne hne with h | h
      · exact hdistinct k k' h (by omega) h4.symm
      · exact hdistinct k' k h (by omega) h4
    · simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, not_exists, not_and]
      intro k hk j hj heq
      have h3 : 2^j * yy f m k = 2^(2*e) * 1 := by rw [heq, hm2, mul_one]
      obtain ⟨_, h4⟩ := oddpart (hodd k (by omega)).1 (by norm_num) h3
      have := (hodd k (by omega)).2
      omega
  rw [char m (2*e) hm2 (tset f K m) hpos hmem hclosed hreach, Set.ncard_coe_finset, hcard]

end OMA.Aux233293
theorem OMA.solution : type_of% @OMA.S_oeis_a233293.main := by
  intro n hn
  obtain ⟨f, d, hf, hnd⟩ : ∃ f d, f ≤ 2 ∧ n = 3 * (2*f+1+d) - f := by
    have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases this with h | h | h
    · exact ⟨0, n/3 - 1, by norm_num, by omega⟩
    · exact ⟨2, (n+2)/3 - 5, by norm_num, by omega⟩
    · exact ⟨1, (n+1)/3 - 3, by norm_num, by omega⟩
  obtain ⟨e, hG, h0, hbig⟩ := OMA.Aux233293.exists_final f (2*f+d)
    (64 + 8 * ∑ k ∈ Finset.range (2*f+d+1), OMA.Aux233293.Cx f k)
  refine ⟨4^e, ?_⟩
  rw [OMA.Aux233293.tree_count f (2*f+d) e (4^e) rfl hf hG h0 hbig]
  have := OMA.Aux233293.len_sum f hf d
  rw [show 2*f+d+1 = 2*f+1+d by omega]
  omega
