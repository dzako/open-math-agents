import OMAReductions.R_Erdos104_erdos_104_R3
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #184839 by Oceanswave.

-- Credit: @Oceanswave

/-!
Non-antipodal minimum-degree core extraction for Erdős Problem 104 (`Erdos104.erdos_104.R3.H1`).
Given `ε > 0` and a finite planar point set `P` with `|P| ≥ N(ε)` determining strictly more than
`ε |P|²` three-rich unit circles:
1. Two circles of the same radius in `ℝ²` intersect in at most two points
   (`eq_of_dist_eq_of_dist_eq_of_finrank_eq_two`), making the distance-2 graph on `P` `K_{2,3}`-free.
2. By Cauchy–Schwarz (`sq_sum_le_card_mul_sum_sq`), the number `|E|` of ordered distance-2 pairs
   in `P` satisfies `|E|² ≤ 2 |P|³ + |P| |E|`, hence `|E| ≤ (ε / 2) |P|²` for large `|P|`.
3. Every unit circle containing an antipodal pair `(p₁, p₂)` has center `(p₁ + p₂) / 2` by the
   parallelogram law, so deleting all antipodal unit circles leaves strictly more than `(ε / 2) |P|²`
   non-antipodal three-rich unit circles.
4. Iteratively deleting points incident to fewer than `(ε / 4) |P|` remaining circles (and their
   incident circles) preserves at least three contacts on every surviving circle and terminates at
   `(P', C')` with `|C'| > (ε / 4) |P|²`, `3 |C'| ≤ |P'|²` (giving `|P'| ≥ (ε / 4) |P|`), and every
   point of `P'` incident to at least `(ε / 4) |P'|` circles of `C'`.
-/

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

namespace OMA.Erdos104R3H1

lemma card_filter_dist_eq_le_two (S : Finset ℝ²) {a b : ℝ²} (hab : a ≠ b) (r : ℝ) :
    (S.filter fun c => dist a c = r ∧ dist b c = r).card ≤ 2 := by
  set T := S.filter fun c => dist a c = r ∧ dist b c = r
  by_cases h1 : T.card ≤ 1
  · omega
  · obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
    have hsub : T ⊆ {p₁, p₂} := by
      intro p hp
      obtain ⟨_, h1a, h1b⟩ := mem_filter.mp hp₁
      obtain ⟨_, h2a, h2b⟩ := mem_filter.mp hp₂
      obtain ⟨_, hpa, hpb⟩ := mem_filter.mp hp
      rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (V := ℝ²) (r₁ := r) (r₂ := r) (by simp) hab hp₁₂
          ((dist_comm _ _).trans h1a) ((dist_comm _ _).trans h2a)
          ((dist_comm _ _).trans hpa) ((dist_comm _ _).trans h1b)
          ((dist_comm _ _).trans h2b) ((dist_comm _ _).trans hpb) with rfl | rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_singleton_self _)
    exact (card_le_card hsub).trans card_le_two

lemma antipodal_center_eq {a b c : ℝ²} (hac : dist a c = 1) (hbc : dist b c = 1)
    (hab : dist a b = 2) : c = (1 / 2 : ℝ) • (a + b) := by
  have h1 : ‖a - c‖ = 1 := by rwa [← dist_eq_norm]
  have h2 : ‖c - b‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hbc
  have h3 : ‖(a - c) + (c - b)‖ = 2 := by rw [sub_add_sub_cancel, ← dist_eq_norm]; exact hab
  have hp := parallelogram_law_with_norm (𝕜 := ℝ) (a - c) (c - b)
  rw [h1, h2, h3] at hp
  have hsq : ‖(a - c) - (c - b)‖ ^ 2 = 0 := by linarith
  have hsub : a - c = c - b := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have h2c : c + c = a + b := by
    calc c + c = (c - b) + (c + b) := by abel
      _ = (a - c) + (c + b) := by rw [← hsub]
      _ = a + b := by abel
  calc c = (1 / 2 : ℝ) • ((2 : ℝ) • c) := by rw [smul_smul]; norm_num
    _ = (1 / 2 : ℝ) • (c + c) := by rw [two_smul]
    _ = (1 / 2 : ℝ) • (a + b) := by rw [h2c]

lemma pair_unit_spheres_finite {a b : ℝ²} (hab : a ≠ b) :
    ({s : Sphere ℝ² | s.radius = 1 ∧ a ∈ s ∧ b ∈ s}).Finite := by
  by_cases hsub : ({s : Sphere ℝ² | s.radius = 1 ∧ a ∈ s ∧ b ∈ s}).Subsingleton
  · exact hsub.finite
  · obtain ⟨s, hs, t, ht, hst⟩ := Set.not_subsingleton_iff.mp hsub
    have by_center : ∀ {u v : Sphere ℝ²}, u.radius = 1 → v.radius = 1 → u.center = v.center → u = v := by
      intro u v hu hv hc
      cases u with | mk c₁ r₁ =>
      cases v with | mk c₂ r₂ =>
      have hr₁ : r₁ = 1 := hu
      have hr₂ : r₂ = 1 := hv
      have hcc : c₁ = c₂ := hc
      rw [hcc, hr₁, hr₂]
    have hstc : s.center ≠ t.center := fun hc => hst (by_center hs.1 ht.1 hc)
    have hsub2 : {u : Sphere ℝ² | u.radius = 1 ∧ a ∈ u ∧ b ∈ u} ⊆ ({s, t} : Set (Sphere ℝ²)) := by
      intro u hu
      have hsc : ∀ {w : Sphere ℝ²}, w.radius = 1 → a ∈ w → b ∈ w →
          dist w.center a = 1 ∧ dist w.center b = 1 := fun hw ha hb =>
        ⟨by rw [dist_comm, ← hw]; exact mem_sphere.mp ha,
         by rw [dist_comm, ← hw]; exact mem_sphere.mp hb⟩
      obtain ⟨hsa, hsb⟩ := hsc hs.1 hs.2.1 hs.2.2
      obtain ⟨hta, htb⟩ := hsc ht.1 ht.2.1 ht.2.2
      obtain ⟨hua, hub⟩ := hsc hu.1 hu.2.1 hu.2.2
      rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (V := ℝ²) (by simp) hab hstc
          hsa hta hua hsb htb hub with hc | hc
      · exact Set.mem_insert_iff.mpr (Or.inl (by_center hu.1 hs.1 hc))
      · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (by_center hu.1 ht.1 hc)))
    exact (Set.toFinite ({s, t} : Set (Sphere ℝ²))).subset hsub2

lemma unit_spheres_finite (P : Finset ℝ²) :
    ({s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}).Finite := by
  have hsub : {s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} ⊆
      ⋃ q ∈ (P.offDiag : Set (ℝ² × ℝ²)), {s : Sphere ℝ² | s.radius = 1 ∧ q.1 ∈ s ∧ q.2 ∈ s} := by
    intro s hs
    have hset : {p ∈ (P : Set ℝ²) | p ∈ s} = ((P.filter fun p => p ∈ s : Finset ℝ²) : Set ℝ²) := by
      ext p; simp
    have hcard : 3 ≤ (P.filter fun p => p ∈ s).card := by
      have hhs : 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard := hs.2
      rw [hset, Set.ncard_coe_finset] at hhs
      exact hhs
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (P.filter fun p => p ∈ s).card)
    refine Set.mem_biUnion (x := (a, b)) ?_ ?_
    · exact mem_coe.mpr (mem_offDiag.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp hb).1, hab⟩)
    · exact ⟨hs.1, (mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
  exact ((P.offDiag.finite_toSet).biUnion fun q hq =>
    pair_unit_spheres_finite (mem_offDiag.mp (mem_coe.mp hq)).2.2).subset hsub

lemma kst_dist_two_bound (P : Finset ℝ²) :
    let E := (P ×ˢ P).filter fun q => dist q.1 q.2 = 2
    E.card ^ 2 ≤ P.card * (2 * P.card ^ 2 + E.card) := by
  intro E
  let N : ℝ² → Finset ℝ² := fun p => P.filter fun q => dist p q = 2
  let d : ℝ² → ℕ := fun p => (N p).card
  have hE_sum : ∑ p ∈ P, d p = E.card := by
    dsimp only [E, d, N]
    rw [card_filter, sum_product]
    exact sum_congr rfl fun p _ => by rw [card_filter]
  have hcherries : ∑ p ∈ P, d p * (d p - 1) ≤ 2 * P.card ^ 2 := by
    calc ∑ p ∈ P, d p * (d p - 1)
        = ∑ p ∈ P, (N p).offDiag.card := sum_congr rfl fun p _ => by
            dsimp only [d]; rw [offDiag_card, Nat.mul_sub_one]
      _ = ∑ p ∈ P, ∑ q ∈ P.offDiag, if dist p q.1 = 2 ∧ dist p q.2 = 2 then 1 else 0 :=
            sum_congr rfl fun p _ => by
              have hfilt : (N p).offDiag =
                  P.offDiag.filter fun q => dist p q.1 = 2 ∧ dist p q.2 = 2 := by
                ext ⟨a, b⟩
                simp only [N, mem_offDiag, mem_filter]
                tauto
              rw [hfilt, card_filter]
      _ = ∑ q ∈ P.offDiag, ∑ p ∈ P, if dist p q.1 = 2 ∧ dist p q.2 = 2 then 1 else 0 := sum_comm
      _ = ∑ q ∈ P.offDiag, (P.filter fun p => dist q.1 p = 2 ∧ dist q.2 p = 2).card :=
            sum_congr rfl fun q _ => by
              rw [card_filter]
              exact sum_congr rfl fun p _ => by simp only [dist_comm]
      _ ≤ ∑ _ ∈ P.offDiag, 2 :=
            sum_le_sum fun q hq => card_filter_dist_eq_le_two P (mem_offDiag.mp hq).2.2 2
      _ = P.offDiag.card * 2 := by rw [sum_const, Nat.nsmul_eq_mul]
      _ ≤ 2 * P.card ^ 2 := by rw [offDiag_card, sq]; omega
  have hsum_sq : ∑ p ∈ P, d p ^ 2 ≤ 2 * P.card ^ 2 + E.card := by
    have hsplit : ∑ p ∈ P, d p ^ 2 = ∑ p ∈ P, d p * (d p - 1) + ∑ p ∈ P, d p := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      rcases hdp : d p with _ | m
      · simp
      · simp only [Nat.add_sub_cancel]; ring
    rw [hsplit, hE_sum]
    exact Nat.add_le_add_right hcherries E.card
  have hcs : (∑ p ∈ P, d p) ^ 2 ≤ P.card * ∑ p ∈ P, d p ^ 2 := by
    have hz : (∑ p ∈ P, (d p : ℤ)) ^ 2 ≤ (P.card : ℤ) * ∑ p ∈ P, (d p : ℤ) ^ 2 :=
      sq_sum_le_card_mul_sum_sq (s := P) (f := fun p => (d p : ℤ))
    exact_mod_cast hz
  calc E.card ^ 2 = (∑ p ∈ P, d p) ^ 2 := by rw [hE_sum]
    _ ≤ P.card * ∑ p ∈ P, d p ^ 2 := hcs
    _ ≤ P.card * (2 * P.card ^ 2 + E.card) := Nat.mul_le_mul_left _ hsum_sq

lemma three_mul_circles_le_sq (P' C' : Finset ℝ²)
    (hdeg3 : ∀ c ∈ C', 3 ≤ (P'.filter fun p => dist p c = 1).card) :
    3 * C'.card ≤ P'.card ^ 2 := by
  let N : ℝ² → Finset ℝ² := fun c => P'.filter fun p => dist p c = 1
  have h6 : 6 * C'.card ≤ 2 * P'.card ^ 2 := by
    calc 6 * C'.card
        = ∑ _ ∈ C', 6 := by rw [sum_const, Nat.nsmul_eq_mul, mul_comm]
      _ ≤ ∑ c ∈ C', (N c).card * ((N c).card - 1) := by
            refine sum_le_sum fun c hc => ?_
            have h3 : 3 ≤ (N c).card := hdeg3 c hc
            have h2 : 2 ≤ (N c).card - 1 := by omega
            exact Nat.mul_le_mul h3 h2
      _ = ∑ c ∈ C', (N c).offDiag.card := sum_congr rfl fun c _ => by
            rw [offDiag_card, Nat.mul_sub_one]
      _ = ∑ c ∈ C', ∑ q ∈ P'.offDiag, if dist q.1 c = 1 ∧ dist q.2 c = 1 then 1 else 0 :=
            sum_congr rfl fun c _ => by
              have hfilt : (N c).offDiag =
                  P'.offDiag.filter fun q => dist q.1 c = 1 ∧ dist q.2 c = 1 := by
                ext ⟨a, b⟩
                simp only [N, mem_offDiag, mem_filter]
                tauto
              rw [hfilt, card_filter]
      _ = ∑ q ∈ P'.offDiag, ∑ c ∈ C', if dist q.1 c = 1 ∧ dist q.2 c = 1 then 1 else 0 := sum_comm
      _ = ∑ q ∈ P'.offDiag, (C'.filter fun c => dist q.1 c = 1 ∧ dist q.2 c = 1).card :=
            sum_congr rfl fun q _ => (card_filter _ _).symm
      _ ≤ ∑ _ ∈ P'.offDiag, 2 :=
            sum_le_sum fun q hq => card_filter_dist_eq_le_two C' (mem_offDiag.mp hq).2.2 1
      _ = P'.offDiag.card * 2 := by rw [sum_const, Nat.nsmul_eq_mul]
      _ ≤ 2 * P'.card ^ 2 := by rw [offDiag_card, sq]; omega
  omega

lemma peel_core (P C₀ : Finset ℝ²) (ε : ℝ) :
    ∀ m (P' C' : Finset ℝ²), P'.card = m → P' ⊆ P → C' ⊆ C₀ →
      (∀ c ∈ C', 3 ≤ (P'.filter fun p => dist p c = 1).card) →
      (ε / 2) * (P.card : ℝ) ^ 2 <
        (C'.card : ℝ) + (ε / 4) * (P.card : ℝ) * ((P.card - P'.card : ℕ) : ℝ) →
      ∃ P'' C'' : Finset ℝ², P'' ⊆ P ∧ C'' ⊆ C₀ ∧
        (∀ c ∈ C'', 3 ≤ (P''.filter fun p => dist p c = 1).card) ∧
        (∀ p ∈ P'', (ε / 4) * (P.card : ℝ) ≤ ((C''.filter fun c => dist p c = 1).card : ℝ)) ∧
        (ε / 2) * (P.card : ℝ) ^ 2 <
          (C''.card : ℝ) + (ε / 4) * (P.card : ℝ) * ((P.card - P''.card : ℕ) : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro P' C' hm hP' hC' hdeg3 hinv
    by_cases hlow : ∃ p ∈ P', ((C'.filter fun c => dist p c = 1).card : ℝ) < (ε / 4) * (P.card : ℝ)
    · obtain ⟨p, hpP', hpDeg⟩ := hlow
      let P₁ := P'.erase p
      let C₁ := C'.filter fun c => dist p c ≠ 1
      have hP₁card : P₁.card < m := by
        dsimp only [P₁]
        rw [card_erase_of_mem hpP']
        have := card_pos.mpr ⟨p, hpP'⟩
        omega
      have hP₁sub : P₁ ⊆ P := (erase_subset p P').trans hP'
      have hC₁sub : C₁ ⊆ C₀ := (filter_subset _ _).trans hC'
      have hdeg3' : ∀ c ∈ C₁, 3 ≤ (P₁.filter fun q => dist q c = 1).card := by
        intro c hc
        obtain ⟨hcC', hpc⟩ := mem_filter.mp hc
        have heq : P₁.filter (fun q => dist q c = 1) = P'.filter (fun q => dist q c = 1) := by
          ext q
          simp only [P₁, mem_filter, mem_erase]
          constructor
          · rintro ⟨⟨_, hq⟩, hd⟩; exact ⟨hq, hd⟩
          · rintro ⟨hq, hd⟩; exact ⟨⟨fun hqp => hpc (hqp ▸ hd), hq⟩, hd⟩
        rw [heq]
        exact hdeg3 c hcC'
      have hCsplit : C₁.card + (C'.filter fun c => dist p c = 1).card = C'.card := by
        dsimp only [C₁]
        rw [add_comm]
        exact card_filter_add_card_filter_not (fun c => dist p c = 1)
      have hPcard_le : P'.card ≤ P.card := card_le_card hP'
      have hPdiff : P.card - P₁.card = (P.card - P'.card) + 1 := by
        dsimp only [P₁]
        rw [card_erase_of_mem hpP']
        have := card_pos.mpr ⟨p, hpP'⟩
        omega
      have hCsplitR : (C₁.card : ℝ) + ((C'.filter fun c => dist p c = 1).card : ℝ) = (C'.card : ℝ) := by
        exact_mod_cast hCsplit
      have hPdiffR : ((P.card - P₁.card : ℕ) : ℝ) = ((P.card - P'.card : ℕ) : ℝ) + 1 := by
        exact_mod_cast hPdiff
      have hinv' : (ε / 2) * (P.card : ℝ) ^ 2 <
          (C₁.card : ℝ) + (ε / 4) * (P.card : ℝ) * ((P.card - P₁.card : ℕ) : ℝ) := by
        rw [hPdiffR, mul_add, mul_one]
        linarith
      exact ih P₁.card hP₁card P₁ C₁ rfl hP₁sub hC₁sub hdeg3' hinv'
    · push Not at hlow
      exact ⟨P', C', hP', hC', hdeg3, hlow, hinv⟩

end OMA.Erdos104R3H1

open OMA.Erdos104R3H1

theorem OMA.solution : OMA.R_Erdos104_erdos_104_R3.H1 := by
  intro ε hε
  refine ⟨ε / 4, by linarith, max 1 (⌈16 / ε ^ 2 + 4 / ε⌉₊ + 1), ?_⟩
  intro P hPN hcount
  have hPpos_nat : 1 ≤ P.card := (le_max_left _ _).trans hPN
  have hPpos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast hPpos_nat
  have hceil : ⌈16 / ε ^ 2 + 4 / ε⌉₊ + 1 ≤ P.card := (le_max_right _ _).trans hPN
  have hPgt : 16 / ε ^ 2 + 4 / ε < (P.card : ℝ) := by
    have h1 : 16 / ε ^ 2 + 4 / ε ≤ (⌈16 / ε ^ 2 + 4 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈16 / ε ^ 2 + 4 / ε⌉₊ : ℕ) : ℝ) + 1 ≤ (P.card : ℝ) := by exact_mod_cast hceil
    linarith
  have h4eps : 4 < ε * (P.card : ℝ) := by
    have h1 : 4 / ε < (P.card : ℝ) := by
      have : 0 < 16 / ε ^ 2 := by positivity
      linarith
    linarith [(div_lt_iff₀ hε).mp h1]
  have h16eps : 16 < ε ^ 2 * (P.card : ℝ) := by
    have h1 : 16 / ε ^ 2 < (P.card : ℝ) := by
      have : 0 < 4 / ε := by positivity
      linarith
    linarith [(div_lt_iff₀ (sq_pos_of_pos hε)).mp h1]
  let E := (P ×ˢ P).filter fun q => dist q.1 q.2 = 2
  have hE_le : (E.card : ℝ) ≤ (ε / 2) * (P.card : ℝ) ^ 2 := by
    by_contra hgt
    push Not at hgt
    have hCS_R : (E.card : ℝ) ^ 2 ≤ (P.card : ℝ) * (2 * (P.card : ℝ) ^ 2 + (E.card : ℝ)) := by
      exact_mod_cast kst_dist_two_bound P
    have hPlt : (P.card : ℝ) < (ε / 4) * (P.card : ℝ) ^ 2 := by
      have hmul := mul_lt_mul_of_pos_right h4eps hPpos
      have heq : (ε / 4) * (P.card : ℝ) ^ 2 = (ε * (P.card : ℝ)) * (P.card : ℝ) / 4 := by ring
      linarith
    have hsub_pos : (ε / 4) * (P.card : ℝ) ^ 2 < (E.card : ℝ) - (P.card : ℝ) := by linarith
    have hprod : (ε / 2) * (P.card : ℝ) ^ 2 * ((ε / 4) * (P.card : ℝ) ^ 2) <
        (E.card : ℝ) * ((E.card : ℝ) - (P.card : ℝ)) := by
      have h1 : 0 < (ε / 4) * (P.card : ℝ) ^ 2 := by positivity
      have h2 : 0 < (ε / 2) * (P.card : ℝ) ^ 2 := by positivity
      nlinarith
    have h4 : 2 * (P.card : ℝ) ^ 3 < (ε / 2) * (P.card : ℝ) ^ 2 * ((ε / 4) * (P.card : ℝ) ^ 2) := by
      have hmul := mul_lt_mul_of_pos_right h16eps (pow_pos hPpos 3)
      have heq : (ε / 2) * (P.card : ℝ) ^ 2 * ((ε / 4) * (P.card : ℝ) ^ 2) =
          (ε ^ 2 * (P.card : ℝ)) * (P.card : ℝ) ^ 3 / 8 := by ring
      linarith
    nlinarith
  let S_set := {s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}
  have hS_fin : S_set.Finite := unit_spheres_finite P
  let C : Finset ℝ² := hS_fin.toFinset.image Sphere.center
  have hC_card : C.card = Erdos104.unitCircleCount P := by
    dsimp only [C, Erdos104.unitCircleCount]
    rw [card_image_of_injOn, ← Set.ncard_eq_toFinset_card S_set hS_fin]
    intro s hs t ht hct
    have hs' : s ∈ S_set := hS_fin.mem_toFinset.mp (mem_coe.mp hs)
    have ht' : t ∈ S_set := hS_fin.mem_toFinset.mp (mem_coe.mp ht)
    cases s with | mk c₁ r₁ =>
    cases t with | mk c₂ r₂ =>
    have hr₁ : r₁ = 1 := hs'.1
    have hr₂ : r₂ = 1 := ht'.1
    have hcc : c₁ = c₂ := hct
    rw [hcc, hr₁, hr₂]
  have hC_deg3 : ∀ c ∈ C, 3 ≤ (P.filter fun p => dist p c = 1).card := by
    intro c hc
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hc
    have hs' : s ∈ S_set := hS_fin.mem_toFinset.mp hs
    have hset : {p ∈ (P : Set ℝ²) | p ∈ s} = ((P.filter fun p => dist p s.center = 1 : Finset ℝ²) : Set ℝ²) := by
      ext p
      simp only [Set.mem_ofPred_eq, mem_coe, mem_filter, mem_sphere, hs'.1]
    have := hs'.2
    rw [hset, Set.ncard_coe_finset] at this
    exact this
  let C₀ : Finset ℝ² :=
    C.filter fun c => ∀ p₁ ∈ P, ∀ p₂ ∈ P, dist p₁ c = 1 → dist p₂ c = 1 → dist p₁ p₂ ≠ 2
  have hCdiff_le : (C \ C₀).card ≤ E.card := by
    have hsub : C \ C₀ ⊆ E.image fun q => (1 / 2 : ℝ) • (q.1 + q.2) := by
      intro c hc
      obtain ⟨hcC, hcNot⟩ := mem_sdiff.mp hc
      have hbad : ¬ ∀ p₁ ∈ P, ∀ p₂ ∈ P, dist p₁ c = 1 → dist p₂ c = 1 → dist p₁ p₂ ≠ 2 :=
        fun h => hcNot (mem_filter.mpr ⟨hcC, h⟩)
      push Not at hbad
      obtain ⟨p₁, hp₁, p₂, hp₂, hd1, hd2, hd12⟩ := hbad
      refine mem_image.mpr ⟨(p₁, p₂), mem_filter.mpr ⟨mem_product.mpr ⟨hp₁, hp₂⟩, hd12⟩, ?_⟩
      exact (antipodal_center_eq hd1 hd2 hd12).symm
    exact (card_le_card hsub).trans card_image_le
  have hC₀_card : (ε / 2) * (P.card : ℝ) ^ 2 < (C₀.card : ℝ) := by
    have hsum_nat : C₀.card + (C \ C₀).card = C.card := by
      rw [add_comm]
      exact card_sdiff_add_card_eq_card (filter_subset _ _)
    have hsum_R : (C₀.card : ℝ) + ((C \ C₀).card : ℝ) = (C.card : ℝ) := by exact_mod_cast hsum_nat
    have hdiff_R : ((C \ C₀).card : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast hCdiff_le
    rw [hC_card] at hsum_R
    linarith
  have hinv0 : (ε / 2) * (P.card : ℝ) ^ 2 <
      (C₀.card : ℝ) + (ε / 4) * (P.card : ℝ) * ((P.card - P.card : ℕ) : ℝ) := by
    simpa only [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero] using hC₀_card
  obtain ⟨P', C', hP'sub, hC'sub, hdeg3', hmindeg, hinv'⟩ :=
    peel_core P C₀ ε P.card P C₀ rfl Finset.Subset.rfl Finset.Subset.rfl
      (fun c hc => hC_deg3 c (filter_subset _ _ hc)) hinv0
  have hP'le : (P'.card : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast card_le_card hP'sub
  have hdiff_le : ((P.card - P'.card : ℕ) : ℝ) ≤ (P.card : ℝ) := by
    exact_mod_cast Nat.sub_le P.card P'.card
  have hC'gt : (ε / 4) * (P.card : ℝ) ^ 2 < (C'.card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hdiff_le (by positivity : (0 : ℝ) ≤ (ε / 4) * (P.card : ℝ))
    have hsq : (ε / 4) * (P.card : ℝ) * (P.card : ℝ) = (ε / 4) * (P.card : ℝ) ^ 2 := by ring
    linarith
  have h3C : 3 * (C'.card : ℝ) ≤ (P'.card : ℝ) ^ 2 := by
    exact_mod_cast three_mul_circles_le_sq P' C' hdeg3'
  have hP'nn : (0 : ℝ) ≤ (P'.card : ℝ) := Nat.cast_nonneg P'.card
  have hP'ge : (ε / 4) * (P.card : ℝ) ≤ (P'.card : ℝ) := by
    have h1 : (P'.card : ℝ) ^ 2 ≤ (P'.card : ℝ) * (P.card : ℝ) := by nlinarith
    have h2 : (ε / 4) * (P.card : ℝ) * (P.card : ℝ) < (P'.card : ℝ) * (P.card : ℝ) := by nlinarith
    exact le_of_lt (lt_of_mul_lt_mul_right h2 hPpos.le)
  refine ⟨P', C', hP'sub, hP'ge, ?_, ?_, ?_, ?_⟩
  · have hsq_le : (P'.card : ℝ) ^ 2 ≤ (P.card : ℝ) ^ 2 := by nlinarith
    have : (ε / 4) * (P'.card : ℝ) ^ 2 ≤ (ε / 4) * (P.card : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_le (by positivity)
    linarith
  · intro p1 _ p2 _ hne
    exact card_filter_dist_eq_le_two C' hne 1
  · intro p hp
    have h1 : (ε / 4) * (P'.card : ℝ) ≤ (ε / 4) * (P.card : ℝ) := by nlinarith
    exact h1.trans (hmindeg p hp)
  · intro c hc
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (hdeg3' c hc)
    obtain ⟨p1, p2, p3, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hTcard
    have hm1 := mem_filter.mp (hTsub (mem_insert_self p1 _))
    have hm2 := mem_filter.mp (hTsub (mem_insert_of_mem (mem_insert_self p2 _)))
    have hm3 := mem_filter.mp (hTsub (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self p3))))
    have hno2 := (mem_filter.mp (hC'sub hc)).2
    have hlt2 : ∀ {a b : ℝ²}, a ∈ P' → b ∈ P' → dist a c = 1 → dist b c = 1 → dist a b < 2 := by
      intro a b ha hb hda hdb
      have hle : dist a b ≤ 2 := by
        calc dist a b ≤ dist a c + dist c b := dist_triangle a c b
          _ = dist a c + dist b c := by rw [dist_comm c b]
          _ = 2 := by rw [hda, hdb]; norm_num
      exact lt_of_le_of_ne hle (hno2 a (hP'sub ha) b (hP'sub hb) hda hdb)
    exact ⟨p1, hm1.1, p2, hm2.1, p3, hm3.1, h12, h23, h13, hm1.2, hm2.2, hm3.2,
      hlt2 hm1.1 hm2.1 hm1.2 hm2.2, hlt2 hm2.1 hm3.1 hm2.2 hm3.2, hlt2 hm1.1 hm3.1 hm1.2 hm3.2⟩
