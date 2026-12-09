import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1_H1_R1
import Mathlib

/-!
# Proof of `Erdos1191.erdos_1191.parts.i.R2.H2.R2.H1.R1.H1.R1.H1`

Proves the finite Sidon-set density-drop theorem via:
1. Sliding-window quadratic upper bound `∑_{t=1}^{M+L-1} c(t)^2 ≤ L^2 + L · f(M+L-1)` for any
   finite Sidon set `S` with `0 ∉ S` and window width `L = 2^(j - j/8)`.
2. Exact telescoping of window sums across quadrupling cutoffs `n_r = 2^(j + 2r)` (`r = 0..2q`,
   `q = j/8`) using the smoothed counting function `Y_r = (1/L) ∑_{u ∈ [n_r, n_r + L)} f(u)`.
3. A 3-line discrete weighted Hardy telescoping inequality on `Z_r = Y_r - Y_0` (`Z_0 = 0`),
   yielding `1 / (156 d) < 1 / (900 d)` and an immediate contradiction.
-/

namespace Erdos1191DensityDrop

open Finset Set

lemma sidon_diff_inj {S : Finset ℕ} (hsid : IsSidon (S : Set ℕ))
    {a b c e : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (he : e ∈ S)
    (hba : b < a) (hec : e < c) (hdiff : a - b = c - e) : a = c ∧ b = e := by
  have hsum : a + e = c + b := by omega
  rcases hsid a ha c hc e he b hb hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · omega

lemma card_filter_eq_add_ne {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  congr 1
  ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

lemma two_mul_sum_Icc_sub (L : ℕ) :
    2 * ∑ u ∈ Finset.Icc 1 (L - 1), (L - u) = L * (L - 1) := by
  induction L with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      have hstep : ∑ u ∈ Finset.Icc 1 (m + 1), (m + 2 - u) =
          1 + ∑ u ∈ Finset.Icc 1 m, (m + 1 - u + 1) := by
        rw [hIcc, Finset.sum_insert hnot]
        have h1 : m + 2 - (m + 1) = 1 := by omega
        rw [h1]
        congr 1
        apply Finset.sum_congr rfl
        intro u hu; simp only [Finset.mem_Icc] at hu; omega
      have hadd : ∑ u ∈ Finset.Icc 1 m, (m + 1 - u + 1) =
          (∑ u ∈ Finset.Icc 1 m, (m + 1 - u)) + m := by
        rw [Finset.sum_add_distrib]; simp
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [hstep, hadd]
      linarith

lemma sidon_card_sq_le {S : Finset ℕ} (hsid : IsSidon (S : Set ℕ))
    {M : ℕ} (hM : 1 ≤ M) (hsub : ∀ x ∈ S, 1 ≤ x ∧ x ≤ M) :
    S.card ^ 2 ≤ 4 * M := by
  let P := (S ×ˢ S).filter fun p : ℕ × ℕ => p.1 < p.2
  have hP_card : 2 * P.card = S.card * (S.card - 1) := by
    have hdisj : Disjoint P ((S ×ˢ S).filter fun p : ℕ × ℕ => p.2 < p.1) := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2; omega
    have hswap : ((S ×ˢ S).filter fun p : ℕ × ℕ => p.2 < p.1).card = P.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [P, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p1 _ p2 _ h
        cases p1; cases p2; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · intro q hq
        simp only [P, Finset.mem_filter, Finset.mem_product] at hq
        exact ⟨(q.2, q.1), by simp [hq.1.2, hq.1.1, hq.2], rfl⟩
    have hunion : P ∪ ((S ×ˢ S).filter fun p : ℕ × ℕ => p.2 < p.1) =
        (S ×ˢ S).filter fun p : ℕ × ℕ => p.1 ≠ p.2 := by
      ext p; simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro (⟨h, hlt⟩ | ⟨h, hgt⟩) <;> exact ⟨h, by omega⟩
      · rintro ⟨h, hne⟩; rcases lt_or_gt_of_ne hne with hlt | hgt
        · left; exact ⟨h, hlt⟩
        · right; exact ⟨h, hgt⟩
    have hoff : ((S ×ˢ S).filter fun p : ℕ × ℕ => p.1 ≠ p.2).card + S.card = S.card * S.card := by
      have hdiag : ((S ×ˢ S).filter fun p : ℕ × ℕ => p.1 = p.2).card = S.card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1
        · intro p1 hp1 p2 hp2 h
          simp only [Finset.mem_filter] at hp1 hp2
          exact Prod.ext h (hp1.2.symm.trans (h.trans hp2.2))
        · intro x hx; exact ⟨(x, x), by simp [hx], rfl⟩
      have hpart : ((S ×ˢ S).filter fun p : ℕ × ℕ => p.1 = p.2).card +
          ((S ×ˢ S).filter fun p : ℕ × ℕ => p.1 ≠ p.2).card = S.card * S.card := by
        simpa [ne_eq, Finset.card_product] using card_filter_eq_add_ne (S ×ˢ S) (fun p : ℕ × ℕ => p.1 = p.2)
      omega
    have hcard_u := Finset.card_union_of_disjoint hdisj
    rw [hunion, hswap] at hcard_u
    have hmul : S.card * (S.card - 1) + S.card = S.card * S.card := by
      cases S.card with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    omega
  have hP_le : P.card ≤ M := by
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (P : Set (ℕ × ℕ)) := by
      intro p1 hp1 p2 hp2 heq
      simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp1 hp2
      have h := sidon_diff_inj hsid hp1.1.2 hp1.1.1 hp2.1.2 hp2.1.1 hp1.2 hp2.2 heq
      exact Prod.ext h.2 h.1
    have hmaps : Set.MapsTo (fun p : ℕ × ℕ => p.2 - p.1) (P : Set (ℕ × ℕ)) (Finset.Icc 1 M : Set ℕ) := by
      intro p hp
      simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      have h1 := hsub p.1 hp.1.1
      have h2 := hsub p.2 hp.1.2
      simp only [Finset.mem_coe, Finset.mem_Icc]
      omega
    calc P.card ≤ (Finset.Icc 1 M).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = M := by simp
  by_cases h2 : S.card ≤ 1
  · have : S.card ^ 2 ≤ 1 := by nlinarith
    omega
  · have hge : 2 ≤ S.card := by omega
    have hsq : S.card ^ 2 ≤ 2 * (S.card * (S.card - 1)) := by
      have : S.card ≤ 2 * (S.card - 1) := by omega
      calc S.card ^ 2 = S.card * S.card := sq S.card
        _ ≤ S.card * (2 * (S.card - 1)) := Nat.mul_le_mul_left _ this
        _ = 2 * (S.card * (S.card - 1)) := by ring
    omega

lemma sliding_window_sq_le (S : Finset ℕ) (hsid : IsSidon (S : Set ℕ)) (_h0 : 0 ∉ S)
    (M L : ℕ) (hL : 1 ≤ L) :
    ∑ t ∈ Finset.Icc 1 (M + L - 1),
      ((S.filter fun x => x ≤ t ∧ t < x + L).card : ℝ) ^ 2 ≤
      (L : ℝ) ^ 2 + (L : ℝ) * ((S.filter fun x => x ≤ M + L - 1).card : ℝ) := by
  let I := Finset.Icc 1 (M + L - 1)
  let c : ℕ → ℕ := fun t => (S.filter fun x => x ≤ t ∧ t < x + L).card
  have hlin : ∑ t ∈ I, c t ≤ L * (S.filter fun x => x ≤ M + L - 1).card := by
    let S' := S.filter fun x => x ≤ M + L - 1
    have hswap : ∑ t ∈ I, c t =
        ∑ x ∈ S', (I.filter fun t => x ≤ t ∧ t < x + L).card := by
      simp only [c, Finset.card_eq_sum_ones]
      calc ∑ t ∈ I, ∑ x ∈ S.filter (fun x => x ≤ t ∧ t < x + L), 1
          = ∑ t ∈ I, ∑ x ∈ S', if x ≤ t ∧ t < x + L then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro t ht
            rw [← Finset.sum_filter]
            apply Finset.sum_congr _ (fun _ _ => rfl)
            ext x
            simp only [S', I, Finset.mem_filter, Finset.mem_Icc] at ht ⊢
            constructor
            · rintro ⟨hx, hxt, htl⟩; exact ⟨⟨hx, by omega⟩, hxt, htl⟩
            · rintro ⟨⟨hx, _⟩, hxt, htl⟩; exact ⟨hx, hxt, htl⟩
        _ = ∑ x ∈ S', ∑ t ∈ I, if x ≤ t ∧ t < x + L then 1 else 0 := Finset.sum_comm
        _ = ∑ x ∈ S', ∑ t ∈ I.filter (fun t => x ≤ t ∧ t < x + L), 1 := by
            apply Finset.sum_congr rfl; intro x _; rw [Finset.sum_filter]
    rw [hswap]
    calc ∑ x ∈ S', (I.filter fun t => x ≤ t ∧ t < x + L).card
        ≤ ∑ _x ∈ S', L := by
          apply Finset.sum_le_sum
          intro x _
          have hsub : I.filter (fun t => x ≤ t ∧ t < x + L) ⊆ Finset.Ico x (x + L) := by
            intro t ht; simp only [Finset.mem_filter, Finset.mem_Ico] at ht ⊢; exact ht.2
          exact (Finset.card_le_card hsub).trans (by simp)
      _ = L * S'.card := by simp [mul_comm]
  have hquad : ∑ t ∈ I, c t * (c t - 1) ≤ L * (L - 1) := by
    let W : ℕ → Finset ℕ := fun t => S.filter fun x => x ≤ t ∧ t < x + L
    have hpair : ∀ t : ℕ, c t * (c t - 1) =
        2 * ((W t ×ˢ W t).filter fun p : ℕ × ℕ => p.1 < p.2).card := by
      intro t
      let P := (W t ×ˢ W t).filter fun p : ℕ × ℕ => p.1 < p.2
      have hdisj : Disjoint P ((W t ×ˢ W t).filter fun p : ℕ × ℕ => p.2 < p.1) := by
        rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
      have hswap : ((W t ×ˢ W t).filter fun p : ℕ × ℕ => p.2 < p.1).card = P.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp; simp only [P, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
        · intro p1 _ p2 _ h; cases p1; cases p2; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
        · intro q hq; simp only [P, Finset.mem_filter, Finset.mem_product] at hq
          exact ⟨(q.2, q.1), by simp [hq.1.2, hq.1.1, hq.2], rfl⟩
      have hunion : P ∪ ((W t ×ˢ W t).filter fun p : ℕ × ℕ => p.2 < p.1) =
          (W t ×ˢ W t).filter fun p : ℕ × ℕ => p.1 ≠ p.2 := by
        ext p; simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro (⟨h, hlt⟩ | ⟨h, hgt⟩) <;> exact ⟨h, by omega⟩
        · rintro ⟨h, hne⟩; rcases lt_or_gt_of_ne hne with hlt | hgt
          · left; exact ⟨h, hlt⟩
          · right; exact ⟨h, hgt⟩
      have hdiag : ((W t ×ˢ W t).filter fun p : ℕ × ℕ => p.1 = p.2).card = c t := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1
        · intro p1 hp1 p2 hp2 h; simp only [Finset.mem_filter] at hp1 hp2
          exact Prod.ext h (hp1.2.symm.trans (h.trans hp2.2))
        · intro x hx; exact ⟨(x, x), by simp [W, hx], rfl⟩
      have hcw : (W t).card = c t := rfl
      have hpart : ((W t ×ˢ W t).filter fun p : ℕ × ℕ => p.1 = p.2).card +
          ((W t ×ˢ W t).filter fun p : ℕ × ℕ => p.1 ≠ p.2).card = c t * c t := by
        simpa [ne_eq, Finset.card_product, hcw] using
          card_filter_eq_add_ne (W t ×ˢ W t) (fun p : ℕ × ℕ => p.1 = p.2)
      have hcard_u := Finset.card_union_of_disjoint hdisj
      rw [hunion, hswap] at hcard_u
      have hmul : c t * (c t - 1) + c t = c t * c t := by
        cases hc : c t with
        | zero => simp
        | succ k => simp [Nat.mul_succ]
      change c t * (c t - 1) = 2 * P.card
      omega
    simp_rw [hpair]
    rw [← Finset.mul_sum]
    let Q := (S ×ˢ S).filter fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 < p.1 + L
    have hsum_eq : ∑ t ∈ I, ((W t ×ˢ W t).filter fun p : ℕ × ℕ => p.1 < p.2).card ≤
        ∑ p ∈ Q, (L - (p.2 - p.1)) := by
      have h1 : ∑ t ∈ I, ((W t ×ˢ W t).filter fun p : ℕ × ℕ => p.1 < p.2).card =
          ∑ p ∈ Q, (I.filter fun t => p.2 ≤ t ∧ t < p.1 + L).card := by
        simp only [Finset.card_eq_sum_ones]
        calc ∑ t ∈ I, ∑ p ∈ (W t ×ˢ W t).filter (fun p : ℕ × ℕ => p.1 < p.2), 1
            = ∑ t ∈ I, ∑ p ∈ Q, if p.2 ≤ t ∧ t < p.1 + L then 1 else 0 := by
              apply Finset.sum_congr rfl
              intro t _
              rw [← Finset.sum_filter]
              apply Finset.sum_congr _ (fun _ _ => rfl)
              ext p
              simp only [W, Q, Finset.mem_filter, Finset.mem_product]
              constructor
              · rintro ⟨⟨⟨h1, h1t, h1l⟩, ⟨h2, h2t, h2l⟩⟩, hlt⟩
                exact ⟨⟨⟨h1, h2⟩, hlt, by omega⟩, h2t, h1l⟩
              · rintro ⟨⟨⟨h1, h2⟩, hlt, _⟩, h2t, h1l⟩
                exact ⟨⟨⟨h1, by omega, h1l⟩, ⟨h2, h2t, by omega⟩⟩, hlt⟩
          _ = ∑ p ∈ Q, ∑ t ∈ I, if p.2 ≤ t ∧ t < p.1 + L then 1 else 0 := Finset.sum_comm
          _ = ∑ p ∈ Q, ∑ t ∈ I.filter (fun t => p.2 ≤ t ∧ t < p.1 + L), 1 := by
              apply Finset.sum_congr rfl; intro p _; rw [Finset.sum_filter]
      rw [h1]
      apply Finset.sum_le_sum
      intro p hp
      simp only [Q, Finset.mem_filter] at hp
      have hsub : I.filter (fun t => p.2 ≤ t ∧ t < p.1 + L) ⊆ Finset.Ico p.2 (p.1 + L) := by
        intro t ht; simp only [Finset.mem_filter, Finset.mem_Ico] at ht ⊢; exact ht.2
      calc (I.filter fun t => p.2 ≤ t ∧ t < p.1 + L).card
          ≤ (Finset.Ico p.2 (p.1 + L)).card := Finset.card_le_card hsub
        _ = p.1 + L - p.2 := by simp
        _ = L - (p.2 - p.1) := by omega
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (Q : Set (ℕ × ℕ)) := by
      intro p1 hp1 p2 hp2 heq
      simp only [Q, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp1 hp2
      have h := sidon_diff_inj hsid hp1.1.2 hp1.1.1 hp2.1.2 hp2.1.1 hp1.2.1 hp2.2.1 heq
      exact Prod.ext h.2 h.1
    have hmaps : Q.image (fun p : ℕ × ℕ => p.2 - p.1) ⊆ Finset.Icc 1 (L - 1) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
      simp only [Q, Finset.mem_filter] at hp
      simp only [Finset.mem_Icc]
      omega
    have hsum_le : ∑ p ∈ Q, (L - (p.2 - p.1)) ≤ ∑ u ∈ Finset.Icc 1 (L - 1), (L - u) := by
      rw [← Finset.sum_image (fun p1 hp1 p2 hp2 h => hinj hp1 hp2 h)]
      exact Finset.sum_le_sum_of_subset hmaps
    have htri : 2 * ∑ u ∈ Finset.Icc 1 (L - 1), (L - u) = L * (L - 1) :=
      two_mul_sum_Icc_sub L
    omega
  have hsq_nat : ∑ t ∈ I, c t ^ 2 ≤ L * (L - 1) + L * (S.filter fun x => x ≤ M + L - 1).card := by
    have hsplit : ∀ t ∈ I, c t ^ 2 = c t * (c t - 1) + c t := by
      intro t _
      cases hc : c t with
      | zero => simp
      | succ k => simp [sq, Nat.mul_succ]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    omega
  have hsq_r : ∑ t ∈ I, (c t : ℝ) ^ 2 ≤
      ((L * (L - 1) : ℕ) : ℝ) + ((L * (S.filter fun x => x ≤ M + L - 1).card : ℕ) : ℝ) := by
    exact_mod_cast hsq_nat
  have hLL : ((L * (L - 1) : ℕ) : ℝ) ≤ (L : ℝ) ^ 2 := by
    have : L * (L - 1) ≤ L ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left L (Nat.sub_le L 1)
    exact_mod_cast this
  push_cast at hsq_r hLL
  linarith

lemma hardy_quadrupling (Z : ℕ → ℝ) (hZ0 : Z 0 = 0) (N₀ : ℝ) (hN₀ : 0 < N₀) (K : ℕ) :
    (1 / 4 : ℝ) * ∑ r ∈ Finset.Icc 1 K, (Z r) ^ 2 / (4 ^ r * N₀) ≤
      ∑ r ∈ Finset.Icc 1 K, (Z r - Z (r - 1)) ^ 2 / (4 ^ r * N₀) := by
  have hstep : ∀ r : ℕ, 1 ≤ r →
      (Z r) ^ 2 / (2 * (4 ^ r * N₀)) - (Z (r - 1)) ^ 2 / (4 * (4 ^ (r - 1) * N₀)) ≤
        (Z r - Z (r - 1)) ^ 2 / (4 ^ r * N₀) := by
    intro r hr
    have hden : 0 < (4 : ℝ) ^ r * N₀ := by positivity
    have hpow : (4 : ℝ) * (4 ^ (r - 1) * N₀) = 4 ^ r * N₀ := by
      cases r with
      | zero => omega
      | succ m => simp [pow_succ]; ring
    rw [hpow]
    have halg : (Z r) ^ 2 / 2 - (Z (r - 1)) ^ 2 ≤ (Z r - Z (r - 1)) ^ 2 := by
      nlinarith [sq_nonneg (Z r - 2 * Z (r - 1))]
    have hdiv := div_le_div_of_nonneg_right halg hden.le
    have hL : ((Z r) ^ 2 / 2 - (Z (r - 1)) ^ 2) / (4 ^ r * N₀) =
        (Z r) ^ 2 / (2 * (4 ^ r * N₀)) - (Z (r - 1)) ^ 2 / (4 ^ r * N₀) := by ring
    linarith
  have hind : ∀ k : ℕ,
      (1 / 4 : ℝ) * (∑ r ∈ Finset.Icc 1 k, (Z r) ^ 2 / (4 ^ r * N₀)) +
        (Z k) ^ 2 / (4 * (4 ^ k * N₀)) ≤
      ∑ r ∈ Finset.Icc 1 k, (Z r - Z (r - 1)) ^ 2 / (4 ^ r * N₀) := by
    intro k
    induction k with
    | zero => simp [hZ0]
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot]
      have hs := hstep (m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hs ⊢
      have hhalf : (Z (m + 1)) ^ 2 / (2 * (4 ^ (m + 1) * N₀)) =
          (1 / 4 : ℝ) * ((Z (m + 1)) ^ 2 / (4 ^ (m + 1) * N₀)) +
          (Z (m + 1)) ^ 2 / (4 * (4 ^ (m + 1) * N₀)) := by ring
      linarith
  have hK := hind K
  have hnn : 0 ≤ (Z K) ^ 2 / (4 * (4 ^ K * N₀)) := by positivity
  linarith

lemma sum_window_eq_avg_diff (S : Finset ℕ) (L A B : ℕ) (hLA : L ≤ A) (hAB : A ≤ B) :
    ∑ t ∈ Finset.Ico A B, ((S.filter fun x => x ≤ t ∧ t < x + L).card : ℝ) =
      (∑ u ∈ Finset.Ico (B - L) B, ((S.filter fun x => x ≤ u).card : ℝ)) -
      (∑ u ∈ Finset.Ico (A - L) A, ((S.filter fun x => x ≤ u).card : ℝ)) := by
  let f : ℕ → ℝ := fun u => ((S.filter fun x => x ≤ u).card : ℝ)
  have hc : ∀ t ∈ Finset.Ico A B,
      ((S.filter fun x => x ≤ t ∧ t < x + L).card : ℝ) = f t - f (t - L) := by
    intro t ht
    simp only [Finset.mem_Ico] at ht
    have hdisj : Disjoint (S.filter fun x => x ≤ t - L) (S.filter fun x => x ≤ t ∧ t < x + L) := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
    have hunion : (S.filter fun x => x ≤ t - L) ∪ (S.filter fun x => x ≤ t ∧ t < x + L) =
        S.filter fun x => x ≤ t := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, hle⟩ | ⟨hx, hle, _⟩) <;> exact ⟨hx, by omega⟩
      · rintro ⟨hx, hle⟩
        by_cases h : x ≤ t - L
        · left; exact ⟨hx, h⟩
        · right; exact ⟨hx, hle, by omega⟩
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hcard
    have hr : ((S.filter fun x => x ≤ t - L).card : ℝ) +
        ((S.filter fun x => x ≤ t ∧ t < x + L).card : ℝ) = ((S.filter fun x => x ≤ t).card : ℝ) := by
      exact_mod_cast hcard.symm
    dsimp only [f]; linarith
  rw [Finset.sum_congr rfl hc, Finset.sum_sub_distrib]
  have hshift : ∑ t ∈ Finset.Ico A B, f (t - L) = ∑ u ∈ Finset.Ico (A - L) (B - L), f u := by
    refine Finset.sum_bij (fun t _ => t - L) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_Ico] at ht ⊢; omega
    · intro t1 ht1 t2 ht2 h; simp only [Finset.mem_Ico] at ht1 ht2; omega
    · intro u hu; simp only [Finset.mem_Ico] at hu
      exact ⟨u + L, by simp only [Finset.mem_Ico]; omega, by omega⟩
    · intro t _; rfl
  rw [hshift]
  -- Now `∑ Ico A B f - ∑ Ico (A-L) (B-L) f = ∑ Ico (B-L) B f - ∑ Ico (A-L) A f`
  have h1 : (∑ u ∈ Finset.Ico (A - L) A, f u) + (∑ u ∈ Finset.Ico A B, f u) =
      ∑ u ∈ Finset.Ico (A - L) B, f u :=
    Finset.sum_Ico_consecutive f (by omega) hAB
  have h2 : (∑ u ∈ Finset.Ico (A - L) (B - L), f u) + (∑ u ∈ Finset.Ico (B - L) B, f u) =
      ∑ u ∈ Finset.Ico (A - L) B, f u :=
    Finset.sum_Ico_consecutive f (by omega) (by omega)
  linarith

lemma ncard_inter_Icc_eq (S : Finset ℕ) (h0 : 0 ∉ S) (M : ℕ) :
    ((S : Set ℕ) ∩ Set.Icc 1 M).ncard = (S.filter fun x => x ≤ M).card := by
  have hset : (S : Set ℕ) ∩ Set.Icc 1 M = ((S.filter fun x => x ≤ M : Finset ℕ) : Set ℕ) := by
    ext x
    simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨hx, _, hle⟩; exact ⟨hx, hle⟩
    · rintro ⟨hx, hle⟩
      have hne0 : x ≠ 0 := fun h => h0 (h ▸ hx)
      exact ⟨hx, by omega, hle⟩
  rw [hset, Set.ncard_coe_finset]

lemma two_pow_ge_mul (k : ℕ) : k ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ]; omega

lemma sixteen_mul_le_two_pow (k : ℕ) (hk : 7 ≤ k) : 16 * k ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : 7 ≤ m
    · have := ih hm; rw [pow_succ]; omega
    · have : m = 6 := by omega
      subst this; decide

lemma lower_bound_of_contra (d j q : ℕ) (hd : 0 < d) (hq_ge : 64000 * d + 7 ≤ q)
    (hj_lo : 8 * q ≤ j) (hj_hi : j ≤ 8 * q + 7)
    (n : ℕ → ℕ) (N₀ : ℕ) (hN₀_pos : 0 < N₀)
    (hn_eq : ∀ r : ℕ, (n r : ℝ) = (4 : ℝ) ^ r * (N₀ : ℝ))
    (f : ℕ → ℕ) (Y Z : ℕ → ℝ) (hZ_def : ∀ r, Z r = Y r - Y 0)
    (hY_lo : ∀ r, (f (n r) : ℝ) ≤ Y r)
    (hY0_nn : 0 ≤ Y 0) (hY0_sq : (Y 0) ^ 2 ≤ 8 * (N₀ : ℝ))
    (hcontra : ∀ r ∈ Finset.Icc q (2 * q),
      (n r : ℝ) < (d : ℝ) * (f (n r) : ℝ) ^ 2 * ((j + 2 * r : ℕ) : ℝ)) :
    1 / (156 * (d : ℝ)) <
      (4 / 3 : ℝ) * ∑ r ∈ Finset.Icc 1 (2 * q), (Z r - Z (r - 1)) ^ 2 / (n r : ℝ) := by
  have hZ0 : Z 0 = 0 := by rw [hZ_def]; ring
  have hN₀_rpos : (0 : ℝ) < N₀ := by exact_mod_cast hN₀_pos
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hZ_ge : ∀ r ∈ Finset.Icc q (2 * q), (f (n r) : ℝ) / 2 ≤ Z r := by
    intro r hr
    have hfr_sq := hcontra r hr
    simp only [Finset.mem_Icc] at hr
    have h4r_ge : 32 * (d : ℝ) * ((j + 2 * r : ℕ) : ℝ) ≤ (4 : ℝ) ^ r := by
      have h2q : 32 * d * (j + 2 * r) ≤ 4 ^ r := by
        have hjr : j + 2 * r ≤ 13 * q := by omega
        have hpow_q : 2 ^ q ≥ q := two_pow_ge_mul q
        have hpow_r : 4 ^ r ≥ 2 ^ q * 2 ^ q := by
          have : 2 ^ q * 2 ^ q = 4 ^ q := by rw [← mul_pow]; norm_num
          rw [this]
          exact Nat.pow_le_pow_right (by decide) hr.1
        have h1 : 32 * d ≤ q := by omega
        have h2 : 13 * q ≤ 2 ^ q := by
          have := sixteen_mul_le_two_pow q (by omega)
          omega
        calc 32 * d * (j + 2 * r) ≤ q * (13 * q) := Nat.mul_le_mul h1 hjr
          _ ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul hpow_q h2
          _ ≤ 4 ^ r := hpow_r
      exact_mod_cast h2q
    have hY0_le_half : Y 0 ≤ (f (n r) : ℝ) / 2 := by
      have hsq : (Y 0) ^ 2 ≤ ((f (n r) : ℝ) / 2) ^ 2 := by
        have hA : (Y 0) ^ 2 * (32 * (d : ℝ) * ((j + 2 * r : ℕ) : ℝ)) ≤ 8 * (n r : ℝ) := by
          rw [hn_eq r]
          have := mul_le_mul hY0_sq h4r_ge (by positivity) (by positivity)
          linarith
        have hB : 8 * (n r : ℝ) ≤ 8 * ((d : ℝ) * (f (n r) : ℝ) ^ 2 * ((j + 2 * r : ℕ) : ℝ)) := by
          linarith
        have hjr_pos : (0 : ℝ) < ((j + 2 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j + 2 * r)
        have hpos : (0 : ℝ) < 32 * (d : ℝ) * ((j + 2 * r : ℕ) : ℝ) := by positivity
        have heq : 8 * ((d : ℝ) * (f (n r) : ℝ) ^ 2 * ((j + 2 * r : ℕ) : ℝ)) =
            ((f (n r) : ℝ) / 2) ^ 2 * (32 * (d : ℝ) * ((j + 2 * r : ℕ) : ℝ)) := by ring
        rw [heq] at hB
        exact le_of_mul_le_mul_right (hA.trans hB) hpos
      nlinarith [show (0 : ℝ) ≤ (f (n r) : ℝ) / 2 by positivity]
    have hYr := hY_lo r
    rw [hZ_def]
    linarith
  have hhardy := hardy_quadrupling Z hZ0 (N₀ : ℝ) hN₀_rpos (2 * q)
  have hsub : Finset.Icc q (2 * q) ⊆ Finset.Icc 1 (2 * q) := by
    intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
  have h1 : (1 / 3 : ℝ) * ∑ r ∈ Finset.Icc q (2 * q), (Z r) ^ 2 / (n r : ℝ) ≤
      (4 / 3 : ℝ) * ∑ r ∈ Finset.Icc 1 (2 * q), (Z r - Z (r - 1)) ^ 2 / (n r : ℝ) := by
    have hsub_le : ∑ r ∈ Finset.Icc q (2 * q), (Z r) ^ 2 / (n r : ℝ) ≤
        ∑ r ∈ Finset.Icc 1 (2 * q), (Z r) ^ 2 / (n r : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hhardy' : (1 / 4 : ℝ) * ∑ r ∈ Finset.Icc 1 (2 * q), (Z r) ^ 2 / (n r : ℝ) ≤
        ∑ r ∈ Finset.Icc 1 (2 * q), (Z r - Z (r - 1)) ^ 2 / (n r : ℝ) := by
      simpa only [hn_eq] using hhardy
    linarith
  have hterm : ∀ r ∈ Finset.Icc q (2 * q),
      1 / (4 * (d : ℝ) * (13 * (q : ℝ))) < (Z r) ^ 2 / (n r : ℝ) := by
    intro r hr
    have hZ := hZ_ge r hr
    have hfr_sq := hcontra r hr
    simp only [Finset.mem_Icc] at hr
    have hjr_le : ((j + 2 * r : ℕ) : ℝ) ≤ 13 * (q : ℝ) := by
      exact_mod_cast (by omega : j + 2 * r ≤ 13 * q)
    have hnr_pos : (0 : ℝ) < n r := by rw [hn_eq r]; positivity
    have hZ_sq : ((f (n r) : ℝ) / 2) ^ 2 ≤ (Z r) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hZ 2
    rw [div_lt_div_iff₀ (by positivity) hnr_pos]
    have h1' : (n r : ℝ) < (d : ℝ) * (f (n r) : ℝ) ^ 2 * (13 * (q : ℝ)) := by
      have hle := mul_le_mul_of_nonneg_left hjr_le (by positivity : (0 : ℝ) ≤ (d : ℝ) * (f (n r) : ℝ) ^ 2)
      linarith
    have h2' : (d : ℝ) * (f (n r) : ℝ) ^ 2 * (13 * (q : ℝ)) ≤
        (Z r) ^ 2 * (4 * (d : ℝ) * (13 * (q : ℝ))) := by
      have := mul_le_mul_of_nonneg_right hZ_sq (by positivity : (0 : ℝ) ≤ 4 * (d : ℝ) * (13 * (q : ℝ)))
      linarith
    linarith
  have hsum_lt : ∑ _r ∈ Finset.Icc q (2 * q), (1 / (4 * (d : ℝ) * (13 * (q : ℝ)))) <
      ∑ r ∈ Finset.Icc q (2 * q), (Z r) ^ 2 / (n r : ℝ) :=
    Finset.sum_lt_sum_of_nonempty ⟨q, by simp only [Finset.mem_Icc]; omega⟩ hterm
  have hcard_q : ((Finset.Icc q (2 * q)).card : ℝ) = (q : ℝ) + 1 := by
    have : (Finset.Icc q (2 * q)).card = q + 1 := by simp; omega
    rw [this]; push_cast; ring
  have hsum_const : ∑ _r ∈ Finset.Icc q (2 * q), (1 / (4 * (d : ℝ) * (13 * (q : ℝ)))) =
      ((q : ℝ) + 1) / (52 * (d : ℝ) * (q : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard_q]; ring
  rw [hsum_const] at hsum_lt
  have hlb2 : 1 / (156 * (d : ℝ)) < (1 / 3 : ℝ) * (((q : ℝ) + 1) / (52 * (d : ℝ) * (q : ℝ))) := by
    have heq : (1 / 3 : ℝ) * (((q : ℝ) + 1) / (52 * (d : ℝ) * (q : ℝ))) =
        ((q : ℝ) + 1) / (156 * (d : ℝ) * (q : ℝ)) := by ring
    rw [heq, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

lemma upper_bound_of_dense (d j q : ℕ) (hd : 0 < d) (hq_ge : 64000 * d + 7 ≤ q)
    (hj_lo : 8 * q ≤ j)
    (N₀ L M_end f0 f_end : ℕ) (hN₀_eq : N₀ = 2 ^ j) (hL_eq : L = 2 ^ (j - q))
    (hM_eq : M_end = 2 ^ (j + 4 * q))
    (hdense : (1000 * d - 1) * 2 ^ j ≤ 1000 * d * f0 ^ 2)
    (hf_end_sq : (f_end : ℝ) ^ 2 ≤ 4 * ((M_end + L - 1 : ℕ) : ℝ))
    (S_val : ℝ)
    (hcomb : (f0 : ℝ) ^ 2 / ((N₀ : ℝ) + (L : ℝ)) + S_val ≤ 1 + (f_end : ℝ) / (L : ℝ)) :
    S_val < 1 / (900 * (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hN₀_pos : 1 ≤ N₀ := by rw [hN₀_eq]; exact Nat.one_le_two_pow
  have hL_pos : 1 ≤ L := by rw [hL_eq]; exact Nat.one_le_two_pow
  have hN₀_rpos : (0 : ℝ) < N₀ := by exact_mod_cast hN₀_pos
  have hL_rpos : (0 : ℝ) < L := by exact_mod_cast hL_pos
  have h2q_ge : (64000 * d : ℝ) ≤ (2 : ℝ) ^ q := by
    have : 64000 * d ≤ 2 ^ q := (by omega : 64000 * d ≤ q).trans (two_pow_ge_mul q)
    exact_mod_cast this
  have hL_ratio : (L : ℝ) / (N₀ : ℝ) ≤ 1 / (64000 * (d : ℝ)) := by
    have hNL : (N₀ : ℝ) = (2 : ℝ) ^ q * (L : ℝ) := by
      have : N₀ = 2 ^ q * L := by
        rw [hN₀_eq, hL_eq, ← pow_add, Nat.add_sub_cancel' (by omega)]
      exact_mod_cast this
    rw [hNL, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hdense_r : (1 - 1 / (1000 * (d : ℝ))) * (N₀ : ℝ) ≤ (f0 : ℝ) ^ 2 := by
    have h1 : ((1000 * d - 1 : ℕ) : ℝ) * (N₀ : ℝ) ≤ 1000 * (d : ℝ) * (f0 : ℝ) ^ 2 := by
      rw [hN₀_eq]; exact_mod_cast hdense
    have hsub1 : ((1000 * d - 1 : ℕ) : ℝ) = 1000 * (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hsub1] at h1
    have h2 : (1000 * (d : ℝ) - 1) / (1000 * (d : ℝ)) * (N₀ : ℝ) ≤ (f0 : ℝ) ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 1000 * d)]; linarith
    have heq : 1 - 1 / (1000 * (d : ℝ)) = (1000 * (d : ℝ) - 1) / (1000 * (d : ℝ)) := by field_simp
    rw [heq]; exact h2
  have hgap1 : 1 - (f0 : ℝ) ^ 2 / ((N₀ : ℝ) + (L : ℝ)) ≤
      1 / (1000 * (d : ℝ)) + 1 / (64000 * (d : ℝ)) := by
    have hden_pos : (0 : ℝ) < (N₀ : ℝ) + (L : ℝ) := by positivity
    have h1 : 1 - (f0 : ℝ) ^ 2 / ((N₀ : ℝ) + (L : ℝ)) =
        (((N₀ : ℝ) + (L : ℝ)) - (f0 : ℝ) ^ 2) / ((N₀ : ℝ) + (L : ℝ)) := by field_simp
    rw [h1]
    have h2 : ((N₀ : ℝ) + (L : ℝ)) - (f0 : ℝ) ^ 2 ≤
        (1 / (1000 * (d : ℝ))) * (N₀ : ℝ) + (L : ℝ) := by linarith
    have h3 : ((1 / (1000 * (d : ℝ))) * (N₀ : ℝ) + (L : ℝ)) / ((N₀ : ℝ) + (L : ℝ)) ≤
        1 / (1000 * (d : ℝ)) + (L : ℝ) / (N₀ : ℝ) := by
      have hA : (1 / (1000 * (d : ℝ))) * (N₀ : ℝ) / ((N₀ : ℝ) + (L : ℝ)) ≤ 1 / (1000 * (d : ℝ)) := by
        rw [div_le_iff₀ hden_pos]; nlinarith [show (0 : ℝ) < 1 / (1000 * (d : ℝ)) by positivity]
      have hB : (L : ℝ) / ((N₀ : ℝ) + (L : ℝ)) ≤ (L : ℝ) / (N₀ : ℝ) :=
        div_le_div_of_nonneg_left hL_rpos.le hN₀_rpos (by linarith)
      linarith [add_div ((1 / (1000 * (d : ℝ))) * (N₀ : ℝ)) (L : ℝ) ((N₀ : ℝ) + (L : ℝ))]
    have h4 := div_le_div_of_nonneg_right h2 hden_pos.le
    linarith
  have htail_ub : (f_end : ℝ) / (L : ℝ) ≤ 4 / (64000 * (d : ℝ)) := by
    have hM_le : M_end + L - 1 ≤ 2 * M_end := by
      have hLn : L ≤ M_end := by rw [hL_eq, hM_eq]; exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hf2' : (f_end : ℝ) ^ 2 ≤ 8 * (M_end : ℝ) := by
      have : ((M_end + L - 1 : ℕ) : ℝ) ≤ 2 * (M_end : ℝ) := by exact_mod_cast hM_le
      linarith
    have hratio_sq : (8 * (M_end : ℝ)) / (L : ℝ) ^ 2 ≤ (4 / (2 : ℝ) ^ q) ^ 2 := by
      have hpow_nat : M_end * (2 ^ q) ^ 2 ≤ L ^ 2 := by
        rw [hM_eq, hL_eq, ← pow_mul, ← pow_add, ← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        omega
      have hpow_r : (M_end : ℝ) * ((2 : ℝ) ^ q) ^ 2 ≤ (L : ℝ) ^ 2 := by exact_mod_cast hpow_nat
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) ^ 2)]
      have h16 : (4 / (2 : ℝ) ^ q) ^ 2 * (L : ℝ) ^ 2 = 16 * ((L : ℝ) ^ 2 / ((2 : ℝ) ^ q) ^ 2) := by ring
      rw [h16]
      have hdiv : (M_end : ℝ) ≤ (L : ℝ) ^ 2 / ((2 : ℝ) ^ q) ^ 2 := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((2 : ℝ) ^ q) ^ 2)]; linarith
      linarith
    have hsq_le : ((f_end : ℝ) / (L : ℝ)) ^ 2 ≤ (4 / (2 : ℝ) ^ q) ^ 2 := by
      rw [div_pow]
      exact (div_le_div_of_nonneg_right hf2' (by positivity)).trans hratio_sq
    have h1 : (f_end : ℝ) / (L : ℝ) ≤ 4 / (2 : ℝ) ^ q := by
      nlinarith [show (0 : ℝ) ≤ (f_end : ℝ) / (L : ℝ) by positivity,
        show (0 : ℝ) ≤ 4 / (2 : ℝ) ^ q by positivity]
    have h2 : 4 / (2 : ℝ) ^ q ≤ 4 / (64000 * (d : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) h2q_ge
    exact h1.trans h2
  have hsum_ub : S_val ≤ 1 / (1000 * (d : ℝ)) + 1 / (64000 * (d : ℝ)) + 4 / (64000 * (d : ℝ)) := by
    linarith
  have hnum : 1 / (1000 * (d : ℝ)) + 1 / (64000 * (d : ℝ)) + 4 / (64000 * (d : ℝ)) <
      1 / (900 * (d : ℝ)) := by
    have heq : 1 / (1000 * (d : ℝ)) + 1 / (64000 * (d : ℝ)) + 4 / (64000 * (d : ℝ)) =
        (69 / 64000 : ℝ) / (d : ℝ) := by ring
    have heq2 : 1 / (900 * (d : ℝ)) = (1 / 900 : ℝ) / (d : ℝ) := by ring
    rw [heq, heq2, div_lt_div_iff_of_pos_right hd_pos]
    norm_num
  exact hsum_ub.trans_lt hnum

theorem main_density_drop :
    OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1_H1_R1.H1 := by
  intro d j hd hq S hsid h0 hdense
  by_contra hcontra
  push Not at hcontra
  let q := j / 8
  have hq_ge : 64000 * d + 7 ≤ q := hq
  have hj_lo : 8 * q ≤ j := by omega
  have hj_hi : j ≤ 8 * q + 7 := by omega
  let L := 2 ^ (j - q)
  have hL_pos : 1 ≤ L := Nat.one_le_two_pow
  have hL_rpos : (0 : ℝ) < L := by exact_mod_cast hL_pos
  let n : ℕ → ℕ := fun r => 2 ^ (j + 2 * r)
  let N₀ : ℕ := n 0
  have hN₀_eq : N₀ = 2 ^ j := by simp [N₀, n]
  have hN₀_rpos : (0 : ℝ) < N₀ := by positivity
  have hn_eq : ∀ r : ℕ, (n r : ℝ) = (4 : ℝ) ^ r * (N₀ : ℝ) := by
    intro r
    have : n r = 4 ^ r * N₀ := by
      simp only [n, N₀, hN₀_eq]
      rw [pow_add, mul_comm, show (4 : ℕ) ^ r = 2 ^ (2 * r) by rw [pow_mul]; norm_num]
    exact_mod_cast this
  let f : ℕ → ℕ := fun u => (S.filter fun x => x ≤ u).card
  let c : ℕ → ℕ := fun t => (S.filter fun x => x ≤ t ∧ t < x + L).card
  let Y : ℕ → ℝ := fun r => (∑ u ∈ Finset.Ico (n r) (n r + L), (f u : ℝ)) / (L : ℝ)
  let Z : ℕ → ℝ := fun r => Y r - Y 0
  have hZ0 : Z 0 = 0 := sub_self (Y 0)
  have hY_lo : ∀ r : ℕ, (f (n r) : ℝ) ≤ Y r := by
    intro r
    dsimp only [Y]
    rw [le_div_iff₀ hL_rpos]
    have hmono : ∀ u ∈ Finset.Ico (n r) (n r + L), (f (n r) : ℝ) ≤ (f u : ℝ) := by
      intro u hu
      simp only [Finset.mem_Ico] at hu
      have hsub : S.filter (fun x => x ≤ n r) ⊆ S.filter (fun x => x ≤ u) := by
        intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
      exact_mod_cast Finset.card_le_card hsub
    calc (f (n r) : ℝ) * (L : ℝ) = ∑ _u ∈ Finset.Ico (n r) (n r + L), (f (n r) : ℝ) := by
          simp [mul_comm]
      _ ≤ ∑ u ∈ Finset.Ico (n r) (n r + L), (f u : ℝ) := Finset.sum_le_sum hmono
  have hY0_hi : Y 0 ≤ (f (n 0 + L) : ℝ) := by
    dsimp only [Y]
    rw [div_le_iff₀ hL_rpos]
    have hmono : ∀ u ∈ Finset.Ico (n 0) (n 0 + L), (f u : ℝ) ≤ (f (n 0 + L) : ℝ) := by
      intro u hu
      simp only [Finset.mem_Ico] at hu
      have hsub : S.filter (fun x => x ≤ u) ⊆ S.filter (fun x => x ≤ n 0 + L) := by
        intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
      exact_mod_cast Finset.card_le_card hsub
    calc ∑ u ∈ Finset.Ico (n 0) (n 0 + L), (f u : ℝ)
        ≤ ∑ _u ∈ Finset.Ico (n 0) (n 0 + L), (f (n 0 + L) : ℝ) := Finset.sum_le_sum hmono
      _ = (f (n 0 + L) : ℝ) * (L : ℝ) := by simp [mul_comm]
  have hf_bound : ∀ M : ℕ, 1 ≤ M → (f M : ℝ) ^ 2 ≤ 4 * (M : ℝ) := by
    intro M hM
    have hsub : ∀ x ∈ S.filter (fun x => x ≤ M), 1 ≤ x ∧ x ≤ M := by
      intro x hx
      simp only [Finset.mem_filter] at hx
      have hne0 : x ≠ 0 := fun h => h0 (h ▸ hx.1)
      exact ⟨by omega, hx.2⟩
    have hsid' : IsSidon ((S.filter (fun x => x ≤ M) : Finset ℕ) : Set ℕ) := by
      intro a ha b hb u hu v hv heq
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb hu hv
      exact hsid a ha.1 b hb.1 u hu.1 v hv.1 heq
    exact_mod_cast sidon_card_sq_le hsid' hM hsub
  -- Upper bound on total window sum over `Icc 1 (n (2*q) + L - 1)`
  have htot_ub := sliding_window_sq_le S hsid h0 (n (2 * q)) L hL_pos
  -- Disjoint decomposition: `I₀ = Icc 1 (N₀ + L - 1)` and `I_r = Ico (n (r-1) + L) (n r + L)` for `r ∈ Icc 1 (2*q)`
  let I₀ := Finset.Icc 1 (N₀ + L - 1)
  let Ir : ℕ → Finset ℕ := fun r => Finset.Ico (n (r - 1) + L) (n r + L)
  have hI₀_lb : (L : ℝ) ^ 2 * (f N₀ : ℝ) ^ 2 / ((N₀ : ℝ) + (L : ℝ)) ≤
      ∑ t ∈ I₀, (c t : ℝ) ^ 2 := by
    have hI₀_card : (I₀.card : ℝ) = (N₀ : ℝ) + (L : ℝ) - 1 := by
      have hpos : 1 ≤ N₀ + L := by omega
      have : I₀.card = N₀ + L - 1 := by simp [I₀]
      rw [this, Nat.cast_sub hpos]; push_cast; ring
    have hI₀_pos : (0 : ℝ) < I₀.card := by
      have : 1 ≤ N₀ := Nat.one_le_two_pow
      rw [hI₀_card]; linarith [show (1 : ℝ) ≤ N₀ by exact_mod_cast this, show (1 : ℝ) ≤ L by exact_mod_cast hL_pos]
    have hlin0 : (L : ℝ) * (f N₀ : ℝ) ≤ ∑ t ∈ I₀, (c t : ℝ) := by
      have hnat : L * f N₀ ≤ ∑ t ∈ I₀, c t := by
        let S0 := S.filter fun x => x ≤ N₀
        have hswap : ∑ t ∈ I₀, c t ≥ ∑ x ∈ S0, (I₀.filter fun t => x ≤ t ∧ t < x + L).card := by
          simp only [c, Finset.card_eq_sum_ones]
          have hle1 : ∑ t ∈ I₀, ∑ x ∈ S0, (if x ≤ t ∧ t < x + L then 1 else 0) ≤
              ∑ t ∈ I₀, ∑ x ∈ S.filter (fun x => x ≤ t ∧ t < x + L), 1 := by
            apply Finset.sum_le_sum; intro t _
            rw [← Finset.sum_filter]
            apply Finset.sum_le_sum_of_subset
            intro x hx; simp only [S0, Finset.mem_filter] at hx ⊢; exact ⟨hx.1.1, hx.2⟩
          calc ∑ x ∈ S0, ∑ t ∈ I₀.filter (fun t => x ≤ t ∧ t < x + L), 1
              = ∑ x ∈ S0, ∑ t ∈ I₀, if x ≤ t ∧ t < x + L then 1 else 0 := by
                apply Finset.sum_congr rfl; intro x _; rw [Finset.sum_filter]
            _ = ∑ t ∈ I₀, ∑ x ∈ S0, if x ≤ t ∧ t < x + L then 1 else 0 := Finset.sum_comm
            _ ≤ ∑ t ∈ I₀, ∑ x ∈ S.filter (fun x => x ≤ t ∧ t < x + L), 1 := hle1
        have hfull : ∀ x ∈ S0, (I₀.filter fun t => x ≤ t ∧ t < x + L).card = L := by
          intro x hx
          simp only [S0, Finset.mem_filter] at hx
          have hx1 : 1 ≤ x := by have hne0 : x ≠ 0 := fun h => h0 (h ▸ hx.1); omega
          have heq : I₀.filter (fun t => x ≤ t ∧ t < x + L) = Finset.Ico x (x + L) := by
            ext t; simp only [I₀, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega
          rw [heq]; simp
        calc L * f N₀ = ∑ _x ∈ S0, L := by simp [f, S0, mul_comm]
          _ = ∑ x ∈ S0, (I₀.filter fun t => x ≤ t ∧ t < x + L).card :=
              (Finset.sum_congr rfl hfull).symm
          _ ≤ ∑ t ∈ I₀, c t := hswap
      exact_mod_cast hnat
    have hcs := sq_sum_le_card_mul_sum_sq (s := I₀) (f := fun t => (c t : ℝ))
    have hsq : ((L : ℝ) * (f N₀ : ℝ)) ^ 2 ≤ (∑ t ∈ I₀, (c t : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlin0 2
    have h1 : (L : ℝ) ^ 2 * (f N₀ : ℝ) ^ 2 ≤ (I₀.card : ℝ) * ∑ t ∈ I₀, (c t : ℝ) ^ 2 := by
      have : ((L : ℝ) * (f N₀ : ℝ)) ^ 2 = (L : ℝ) ^ 2 * (f N₀ : ℝ) ^ 2 := by ring
      linarith
    have hle_den : (I₀.card : ℝ) ≤ (N₀ : ℝ) + (L : ℝ) := by rw [hI₀_card]; linarith
    have hnn : 0 ≤ ∑ t ∈ I₀, (c t : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (N₀ : ℝ) + (L : ℝ))]
    nlinarith
  have hIr_lb : ∀ r ∈ Finset.Icc 1 (2 * q),
      (L : ℝ) ^ 2 * (Z r - Z (r - 1)) ^ 2 / ((3 / 4 : ℝ) * (n r : ℝ)) ≤
      ∑ t ∈ Ir r, (c t : ℝ) ^ 2 := by
    intro r hr
    simp only [Finset.mem_Icc] at hr
    have hnr_lt : n (r - 1) ≤ n r := Nat.pow_le_pow_right (by decide) (by omega)
    have hsum_r := sum_window_eq_avg_diff S L (n (r - 1) + L) (n r + L) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hsum_r
    have hsum_Z : ∑ t ∈ Ir r, (c t : ℝ) = (L : ℝ) * (Z r - Z (r - 1)) := by
      have hYZ : Z r - Z (r - 1) = Y r - Y (r - 1) := by dsimp only [Z]; ring
      rw [hYZ]
      dsimp only [Ir, c, Y, f]
      rw [hsum_r]
      field_simp
    have hcard_r : ((Ir r).card : ℝ) = (3 / 4 : ℝ) * (n r : ℝ) := by
      have hcard_nat : (Ir r).card = n r - n (r - 1) := by simp [Ir]; omega
      rw [hcard_nat, Nat.cast_sub hnr_lt, hn_eq r, hn_eq (r - 1)]
      cases r with
      | zero => omega
      | succ m => simp only [Nat.add_sub_cancel, pow_succ]; ring
    have hcs := sq_sum_le_card_mul_sum_sq (s := Ir r) (f := fun t => (c t : ℝ))
    rw [hsum_Z, hcard_r] at hcs
    have hden_pos : (0 : ℝ) < (3 / 4 : ℝ) * (n r : ℝ) := by
      have : (0 : ℝ) < n r := by positivity
      positivity
    rw [div_le_iff₀ hden_pos]
    have heq : ((L : ℝ) * (Z r - Z (r - 1))) ^ 2 = (L : ℝ) ^ 2 * (Z r - Z (r - 1)) ^ 2 := by ring
    linarith
  -- Combine `I₀` and `⋃_{r=1}^{2q} Ir r` inside `Icc 1 (n (2*q) + L - 1)`
  have hsum_blocks : (∑ t ∈ I₀, (c t : ℝ) ^ 2) +
      ∑ r ∈ Finset.Icc 1 (2 * q), ∑ t ∈ Ir r, (c t : ℝ) ^ 2 ≤
      ∑ t ∈ Finset.Icc 1 (n (2 * q) + L - 1), (c t : ℝ) ^ 2 := by
    have hbi : ∑ r ∈ Finset.Icc 1 (2 * q), ∑ t ∈ Ir r, (c t : ℝ) ^ 2 =
        ∑ t ∈ (Finset.Icc 1 (2 * q)).biUnion Ir, (c t : ℝ) ^ 2 := by
      rw [Finset.sum_biUnion]
      intro r1 hr1 r2 hr2 hne
      simp only [Finset.mem_coe, Finset.mem_Icc] at hr1 hr2
      change Disjoint (Ir r1) (Ir r2)
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Ir, Finset.mem_Ico] at ht1 ht2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : n r1 ≤ n (r2 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · have : n r2 ≤ n (r1 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    rw [hbi]
    have hdisj0 : Disjoint I₀ ((Finset.Icc 1 (2 * q)).biUnion Ir) := by
      rw [Finset.disjoint_left]
      intro t ht0 ht1
      simp only [I₀, Finset.mem_Icc] at ht0
      rcases Finset.mem_biUnion.mp ht1 with ⟨r, hr, htr⟩
      simp only [Finset.mem_Icc] at hr
      simp only [Ir, Finset.mem_Ico] at htr
      have : N₀ ≤ n (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [← Finset.sum_union hdisj0]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro t ht
      rcases Finset.mem_union.mp ht with ht0 | ht1
      · simp only [I₀, Finset.mem_Icc] at ht0 ⊢
        have : N₀ ≤ n (2 * q) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · rcases Finset.mem_biUnion.mp ht1 with ⟨r, hr, htr⟩
        simp only [Finset.mem_Icc] at hr ⊢
        simp only [Ir, Finset.mem_Ico] at htr
        have : n r ≤ n (2 * q) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    · intro _ _ _; exact sq_nonneg _
  -- Assemble the combined inequality and divide by `L^2`
  have hcomb : (f N₀ : ℝ) ^ 2 / ((N₀ : ℝ) + (L : ℝ)) +
      (4 / 3 : ℝ) * ∑ r ∈ Finset.Icc 1 (2 * q), (Z r - Z (r - 1)) ^ 2 / (n r : ℝ) ≤
      1 + (f (n (2 * q) + L - 1) : ℝ) / (L : ℝ) := by
    have hL2_pos : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
    have h1 : (L : ℝ) ^ 2 * ((f N₀ : ℝ) ^ 2 / ((N₀ : ℝ) + (L : ℝ)) +
        (4 / 3 : ℝ) * ∑ r ∈ Finset.Icc 1 (2 * q), (Z r - Z (r - 1)) ^ 2 / (n r : ℝ)) ≤
        (L : ℝ) ^ 2 * (1 + (f (n (2 * q) + L - 1) : ℝ) / (L : ℝ)) := by
      have hA : (L : ℝ) ^ 2 * ((f N₀ : ℝ) ^ 2 / ((N₀ : ℝ) + (L : ℝ))) ≤
          ∑ t ∈ I₀, (c t : ℝ) ^ 2 := by
        have heq : (L : ℝ) ^ 2 * ((f N₀ : ℝ) ^ 2 / ((N₀ : ℝ) + (L : ℝ))) =
            (L : ℝ) ^ 2 * (f N₀ : ℝ) ^ 2 / ((N₀ : ℝ) + (L : ℝ)) := by ring
        rw [heq]; exact hI₀_lb
      have hB : (L : ℝ) ^ 2 * ((4 / 3 : ℝ) * ∑ r ∈ Finset.Icc 1 (2 * q), (Z r - Z (r - 1)) ^ 2 / (n r : ℝ)) ≤
          ∑ r ∈ Finset.Icc 1 (2 * q), ∑ t ∈ Ir r, (c t : ℝ) ^ 2 := by
        rw [← mul_assoc, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro r hr
        have hlb := hIr_lb r hr
        have heq : (L : ℝ) ^ 2 * (4 / 3 : ℝ) * ((Z r - Z (r - 1)) ^ 2 / (n r : ℝ)) =
            (L : ℝ) ^ 2 * (Z r - Z (r - 1)) ^ 2 / ((3 / 4 : ℝ) * (n r : ℝ)) := by ring
        rw [heq]; exact hlb
      have hR : (L : ℝ) ^ 2 * (1 + (f (n (2 * q) + L - 1) : ℝ) / (L : ℝ)) =
          (L : ℝ) ^ 2 + (L : ℝ) * (f (n (2 * q) + L - 1) : ℝ) := by
        field_simp
      rw [mul_add, hR]
      exact (add_le_add hA hB).trans (hsum_blocks.trans htot_ub)
    exact le_of_mul_le_mul_left h1 hL2_pos
  -- Upper bound on RHS via `upper_bound_of_dense`
  have hdense' : (1000 * d - 1) * 2 ^ j ≤ 1000 * d * f N₀ ^ 2 := by
    rw [ncard_inter_Icc_eq S h0 (2 ^ j)] at hdense
    simpa only [f, N₀, hN₀_eq] using hdense
  have hM_end_eq : n (2 * q) = 2 ^ (j + 4 * q) := by
    simp only [n]; ring_nf
  have hf_end_sq : (f (n (2 * q) + L - 1) : ℝ) ^ 2 ≤ 4 * ((n (2 * q) + L - 1 : ℕ) : ℝ) :=
    hf_bound (n (2 * q) + L - 1) (by have : 1 ≤ n (2 * q) := Nat.one_le_two_pow; omega)
  have hRHS := upper_bound_of_dense d j q hd hq_ge hj_lo N₀ L (n (2 * q)) (f N₀)
    (f (n (2 * q) + L - 1)) hN₀_eq rfl hM_end_eq hdense' hf_end_sq
    ((4 / 3 : ℝ) * ∑ r ∈ Finset.Icc 1 (2 * q), (Z r - Z (r - 1)) ^ 2 / (n r : ℝ)) hcomb
  -- Lower bound on LHS via `lower_bound_of_contra`
  have hY0_nn : 0 ≤ Y 0 := div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) hL_rpos.le
  have hY0_sq : (Y 0) ^ 2 ≤ 8 * (N₀ : ℝ) := by
    have h1 : (Y 0) ^ 2 ≤ (f (n 0 + L) : ℝ) ^ 2 := pow_le_pow_left₀ hY0_nn hY0_hi 2
    have h2 := hf_bound (n 0 + L) (by have : 1 ≤ n 0 := Nat.one_le_two_pow; omega)
    have h3 : ((n 0 + L : ℕ) : ℝ) ≤ 2 * (N₀ : ℝ) := by
      have : L ≤ N₀ := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast (by omega : n 0 + L ≤ 2 * N₀)
    linarith
  have hcontra_r : ∀ r ∈ Finset.Icc q (2 * q),
      (n r : ℝ) < (d : ℝ) * (f (n r) : ℝ) ^ 2 * ((j + 2 * r : ℕ) : ℝ) := by
    intro r hr
    simp only [Finset.mem_Icc] at hr
    have hi_mem : j + 2 * r ∈ Finset.Icc j (j + 4 * q) := by
      simp only [Finset.mem_Icc]; omega
    have hci := hcontra (j + 2 * r) hi_mem
    rw [ncard_inter_Icc_eq S h0 (2 ^ (j + 2 * r))] at hci
    exact_mod_cast hci
  have hLHS := lower_bound_of_contra d j q hd hq_ge hj_lo hj_hi n N₀ (by rw [hN₀_eq]; positivity)
    hn_eq f Y Z (fun _ => rfl) hY_lo hY0_nn hY0_sq hcontra_r
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hbad : 1 / (156 * (d : ℝ)) < 1 / (900 * (d : ℝ)) := hLHS.trans hRHS
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hbad
  linarith

end Erdos1191DensityDrop

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1_H1_R1.H1 :=
  Erdos1191DensityDrop.main_density_drop
