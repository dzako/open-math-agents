import OMAStatements.S_mo_64349
import Mathlib

namespace OMA.Aux64349

open OMA.S_mo_64349

lemma sum_pos_iff (l : List ℝ) (h : ∀ a ∈ l, 0 ≤ a) : 0 < l.sum ↔ ∃ a ∈ l, 0 < a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : 0 ≤ a := h a (List.mem_cons.mpr (Or.inl rfl))
    have hl : ∀ b ∈ l, 0 ≤ b := fun b hb => h b (List.mem_cons.mpr (Or.inr hb))
    have hs : 0 ≤ l.sum := List.sum_nonneg hl
    rw [List.sum_cons]
    constructor
    · intro hpos
      by_cases h0 : 0 < a
      · exact ⟨a, List.mem_cons.mpr (Or.inl rfl), h0⟩
      · have h1 : 0 < l.sum := by linarith
        obtain ⟨b, hb, hb0⟩ := (ih hl).mp h1
        exact ⟨b, List.mem_cons.mpr (Or.inr hb), hb0⟩
    · rintro ⟨b, hb, hb0⟩
      rcases List.mem_cons.mp hb with h1 | h1
      · rw [h1] at hb0
        linarith
      · have h2 := (ih hl).mpr ⟨b, h1, hb0⟩
        linarith

variable {X : Type} [DecidableEq X]

lemma mass_cons (p : X × ℝ) (P : Particles X) (x : X) :
    mass (p :: P) x = (if p.1 = x then p.2 else 0) + mass P x := by
  simp [mass]

lemma mass_append (P P' : Particles X) (x : X) :
    mass (P ++ P') x = mass P x + mass P' x := by
  simp [mass]

lemma mass_nonneg (P : Particles X) (hP : ∀ p ∈ P, 0 ≤ p.2) (x : X) : 0 ≤ mass P x := by
  unfold mass
  apply List.sum_nonneg
  intro a ha
  rw [List.mem_map] at ha
  obtain ⟨p, hp, rfl⟩ := ha
  split_ifs
  · exact hP p hp
  · exact le_rfl

lemma total_cons (p : X × ℝ) (P : Particles X) : total (p :: P) = p.2 + total P := by
  simp [total]

lemma total_append (P P' : Particles X) : total (P ++ P') = total P + total P' := by
  simp [total]

lemma mass_piece (a : X) (w : ℝ) (Q : Particles X) (x : X) :
    mass ((Q.filter fun q => decide (q.1 = a)).map fun q => (a, w * q.2)) x =
      (if a = x then w else 0) * mass Q x := by
  induction Q with
  | nil => simp [mass]
  | cons q Q ih =>
    by_cases hq : q.1 = a
    · rw [List.filter_cons_of_pos (by simpa using hq), List.map_cons, mass_cons, ih, mass_cons]
      dsimp only
      subst hq
      split_ifs <;> ring
    · rw [List.filter_cons_of_neg (by simpa using hq), ih, mass_cons]
      by_cases hax : a = x
      · have h1 : ¬ q.1 = x := fun h => hq (h.trans hax.symm)
        rw [if_neg h1, zero_add]
      · rw [if_neg hax, zero_mul, zero_mul]

lemma total_piece (a : X) (w : ℝ) (Q : Particles X) :
    total ((Q.filter fun q => decide (q.1 = a)).map fun q => (a, w * q.2)) = w * mass Q a := by
  induction Q with
  | nil => simp [total, mass]
  | cons q Q ih =>
    by_cases hq : q.1 = a
    · rw [List.filter_cons_of_pos (by simpa using hq), List.map_cons, total_cons, ih, mass_cons,
        if_pos hq]
      dsimp only
      ring
    · rw [List.filter_cons_of_neg (by simpa using hq), ih, mass_cons, if_neg hq, zero_add]

lemma match_cons (p : X × ℝ) (P Q : Particles X) :
    matchParticles (p :: P) Q =
      ((Q.filter fun q => decide (q.1 = p.1)).map fun q => (p.1, p.2 * q.2)) ++
        matchParticles P Q := by
  simp [matchParticles]

lemma mass_match (P Q : Particles X) (x : X) :
    mass (matchParticles P Q) x = mass P x * mass Q x := by
  induction P with
  | nil => simp [matchParticles, mass]
  | cons p P ih =>
    rw [match_cons, mass_append, mass_piece, ih, mass_cons]
    ring

lemma total_match (P Q : Particles X) :
    total (matchParticles P Q) = (P.map fun p => p.2 * mass Q p.1).sum := by
  induction P with
  | nil => simp [matchParticles, total]
  | cons p P ih =>
    rw [match_cons, total_append, total_piece, ih, List.map_cons, List.sum_cons]

lemma mass_pos_iff (P : Particles X) (hP : ∀ p ∈ P, 0 ≤ p.2) (x : X) :
    0 < mass P x ↔ ∃ p ∈ P, p.1 = x ∧ 0 < p.2 := by
  unfold mass
  rw [sum_pos_iff]
  · constructor
    · rintro ⟨a, ha, ha0⟩
      rw [List.mem_map] at ha
      obtain ⟨p, hp, rfl⟩ := ha
      by_cases h : p.1 = x
      · rw [if_pos h] at ha0
        exact ⟨p, hp, h, ha0⟩
      · rw [if_neg h] at ha0
        exact absurd ha0 (lt_irrefl 0)
    · rintro ⟨p, hp, h, hp0⟩
      exact ⟨p.2, List.mem_map.mpr ⟨p, hp, by rw [if_pos h]⟩, hp0⟩
  · intro a ha
    rw [List.mem_map] at ha
    obtain ⟨p, hp, rfl⟩ := ha
    split_ifs
    · exact hP p hp
    · exact le_rfl

lemma total_pos_iff (P Q : Particles X) (hP : ∀ p ∈ P, 0 ≤ p.2) (hQ : ∀ q ∈ Q, 0 ≤ q.2) :
    0 < total (matchParticles P Q) ↔ ∃ x, 0 < mass P x ∧ 0 < mass Q x := by
  rw [total_match, sum_pos_iff]
  · constructor
    · rintro ⟨a, ha, ha0⟩
      rw [List.mem_map] at ha
      obtain ⟨p, hp, rfl⟩ := ha
      have h1 : 0 ≤ p.2 := hP p hp
      have h2 : 0 ≤ mass Q p.1 := mass_nonneg Q hQ p.1
      have h3 : 0 < p.2 := by
        rcases h1.lt_or_eq with h | h
        · exact h
        · rw [← h, zero_mul] at ha0
          exact absurd ha0 (lt_irrefl 0)
      have h4 : 0 < mass Q p.1 := by
        rcases h2.lt_or_eq with h | h
        · exact h
        · rw [← h, mul_zero] at ha0
          exact absurd ha0 (lt_irrefl 0)
      exact ⟨p.1, (mass_pos_iff P hP p.1).mpr ⟨p, hp, rfl, h3⟩, h4⟩
    · rintro ⟨x, hx1, hx2⟩
      obtain ⟨p, hp, hpx, hp0⟩ := (mass_pos_iff P hP x).mp hx1
      refine ⟨p.2 * mass Q p.1, List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
      rw [hpx]
      exact mul_pos hp0 hx2
  · intro a ha
    rw [List.mem_map] at ha
    obtain ⟨p, hp, rfl⟩ := ha
    exact mul_nonneg (hP p hp) (mass_nonneg Q hQ p.1)

lemma total_scale (R : Particles X) (T : ℝ) :
    ((R.map fun p => (p.1, p.2 / T)).map Prod.snd).sum = (R.map Prod.snd).sum / T := by
  induction R with
  | nil => simp
  | cons r R ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

lemma mass_scale (R : Particles X) (T : ℝ) (x : X) :
    mass (R.map fun p => (p.1, p.2 / T)) x = mass R x / T := by
  induction R with
  | nil => simp [mass]
  | cons r R ih =>
    rw [List.map_cons, mass_cons, mass_cons, ih]
    dsimp only
    split_ifs <;> ring

end OMA.Aux64349

open OMA.S_mo_64349 OMA.Aux64349 in
theorem OMA.solution : type_of% @OMA.S_mo_64349.main := by
  intro X _ P Q hP hQ
  show (∀ x, mass (matchParticles P Q) x = mass P x * mass Q x) ∧
    (0 < total (matchParticles P Q) ↔ ∃ x, 0 < mass P x ∧ 0 < mass Q x) ∧
    (0 < total (matchParticles P Q) → total (normalize (matchParticles P Q)) = 1 ∧
      ∀ x, mass (normalize (matchParticles P Q)) x =
        mass P x * mass Q x / total (matchParticles P Q))
  refine ⟨fun x => mass_match P Q x, total_pos_iff P Q hP hQ, ?_⟩
  intro hpos
  constructor
  · show (((matchParticles P Q).map
      fun p => (p.1, p.2 / total (matchParticles P Q))).map Prod.snd).sum = 1
    rw [total_scale]
    exact div_self hpos.ne'
  · intro x
    show mass ((matchParticles P Q).map
      fun p => (p.1, p.2 / total (matchParticles P Q))) x = _
    rw [mass_scale, mass_match]
