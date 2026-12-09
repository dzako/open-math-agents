import OMAStatements.S_oeis_a194701

open OMA.S_oeis_a194701

namespace OMA.P_oeis_a194701

/-! 1. Basic geometry of full and half segments -/

def IsEvenPt (p : Point) : Prop :=
  2 ∣ p.1 ∧ 2 ∣ p.2

def IsOddPt (p : Point) : Prop :=
  p.1 % 2 = 1 ∧ p.2 % 2 = 1

def IsOrtho (e : Segment) : Prop :=
  IsEvenPt e.1 ∧ IsEvenPt e.2 ∧
    ((e.2.1 - e.1.1 = 2 ∧ e.2.2 = e.1.2) ∨ (e.2.1 = e.1.1 ∧ e.2.2 - e.1.2 = 2))

def IsDiag (e : Segment) : Prop :=
  IsEvenPt e.1 ∧ IsEvenPt e.2 ∧ e.2.1 - e.1.1 = 2 ∧
    (e.2.2 - e.1.2 = 2 ∨ e.2.2 - e.1.2 = -2)

def IsFull (e : Segment) : Prop :=
  IsOrtho e ∨ IsDiag e

def IsHalf (e : Segment) : Prop :=
  e.2.1 - e.1.1 = 1 ∧ (e.2.2 - e.1.2 = 1 ∨ e.2.2 - e.1.2 = -1) ∧
    ((IsEvenPt e.1 ∧ IsOddPt e.2) ∨ (IsOddPt e.1 ∧ IsEvenPt e.2))

def oddEnd (e : Segment) : Point :=
  if e.1.1 % 2 = 1 then e.1 else e.2

def evenEnd (e : Segment) : Point :=
  if e.1.1 % 2 = 0 then e.1 else e.2

lemma isEvenPt_iff_mod (p : Point) : IsEvenPt p ↔ p.1 % 2 = 0 ∧ p.2 % 2 = 0 := by
  simp only [IsEvenPt, Int.dvd_iff_emod_eq_zero]

lemma not_even_and_odd (p : Point) : IsEvenPt p → IsOddPt p → False := by
  rw [isEvenPt_iff_mod]
  rintro ⟨h1, _⟩ ⟨h2, _⟩
  omega

lemma isFull_endpoints_even {e : Segment} (h : IsFull e) : IsEvenPt e.1 ∧ IsEvenPt e.2 := by
  rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> exact ⟨h1, h2⟩

lemma isHalf_oddEnd_spec {e : Segment} (h : IsHalf e) :
    (oddEnd e = e.1 ∨ oddEnd e = e.2) ∧ IsOddPt (oddEnd e) := by
  rcases h with ⟨_, _, ⟨he, ho⟩ | ⟨ho, he⟩⟩
  · rw [isEvenPt_iff_mod] at he
    have : oddEnd e = e.2 := by simp [oddEnd, he.1]
    rw [this]; exact ⟨Or.inr rfl, ho⟩
  · have : oddEnd e = e.1 := by simp [oddEnd, ho.1]
    rw [this]; exact ⟨Or.inl rfl, ho⟩

lemma isHalf_evenEnd_spec {e : Segment} (h : IsHalf e) :
    (evenEnd e = e.1 ∨ evenEnd e = e.2) ∧ IsEvenPt (evenEnd e) := by
  rcases h with ⟨_, _, ⟨he, ho⟩ | ⟨ho, he⟩⟩
  · rw [isEvenPt_iff_mod] at he
    have : evenEnd e = e.1 := by simp [evenEnd, he.1]
    rw [this]; exact ⟨Or.inl rfl, (isEvenPt_iff_mod _).2 he⟩
  · have : evenEnd e = e.2 := by simp [evenEnd, ho.1]
    rw [this]; exact ⟨Or.inr rfl, he⟩

lemma isHalf_endpoints_eq_pair {e : Segment} (h : IsHalf e) :
    (e.1 = evenEnd e ∧ e.2 = oddEnd e) ∨ (e.1 = oddEnd e ∧ e.2 = evenEnd e) := by
  rcases h with ⟨_, _, ⟨he, ho⟩ | ⟨ho, he⟩⟩
  · rw [isEvenPt_iff_mod] at he
    left; simp [evenEnd, oddEnd, he.1]
  · right; simp [evenEnd, oddEnd, ho.1]

lemma segment_mem_endpoints (a b : Point) :
    ((segment a b).1 = a ∧ (segment a b).2 = b) ∨ ((segment a b).1 = b ∧ (segment a b).2 = a) := by
  unfold S_oeis_a194701.segment
  split_ifs <;> simp

lemma segment_symm_eq (a b : Point) : segment a b = segment b a := by
  unfold S_oeis_a194701.segment
  split_ifs with h1 h2
  · rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    have : a1 = b1 ∧ a2 = b2 := by omega
    simp [this.1, this.2]
  · rfl
  · rfl
  · omega

lemma inInterior_false_of_even_full {p : Point} {e : Segment}
    (hp : IsEvenPt p) (he : IsFull e) : inInterior p e = false := by
  rw [isEvenPt_iff_mod] at hp
  unfold inInterior
  rw [decide_eq_false_iff_not]
  rintro ⟨hne1, hne2, hturn, hx1, hx2, hy1, hy2⟩
  unfold turn at hturn
  rcases he with ⟨h1, h2, hdir⟩ | ⟨h1, h2, hdx, hdy⟩
  · rw [isEvenPt_iff_mod] at h1 h2
    rcases hdir with ⟨hdx, hdy⟩ | ⟨hdx, hdy⟩
    · have : p.1 = e.1.1 ∨ p.1 = e.2.1 := by omega
      rcases this with hx | hx
      · apply hne1; ext <;> omega
      · apply hne2; ext <;> omega
    · have : p.2 = e.1.2 ∨ p.2 = e.2.2 := by omega
      rcases this with hy | hy
      · apply hne1; ext <;> omega
      · apply hne2; ext <;> omega
  · rw [isEvenPt_iff_mod] at h1 h2
    have : p.1 = e.1.1 ∨ p.1 = e.2.1 := by omega
    rcases this with hx | hx
    · apply hne1; ext
      · exact hx
      · rw [hdx, hx] at hturn; omega
    · apply hne2; ext
      · exact hx
      · rw [hdx, hx] at hturn; rcases hdy with hdy | hdy <;> rw [hdy] at hturn <;> omega

lemma inInterior_false_of_half {p : Point} {e : Segment} (he : IsHalf e) :
    inInterior p e = false := by
  unfold inInterior
  rw [decide_eq_false_iff_not]
  rintro ⟨hne1, hne2, hturn, hx1, hx2, hy1, hy2⟩
  unfold turn at hturn
  rcases he with ⟨hdx, hdy, _⟩
  have : p.1 = e.1.1 ∨ p.1 = e.2.1 := by omega
  rcases this with hx | hx
  · apply hne1; ext
    · exact hx
    · rw [hdx, hx] at hturn; omega
  · apply hne2; ext
    · exact hx
    · rw [hdx, hx] at hturn; rcases hdy with hdy | hdy <;> rw [hdy] at hturn <;> omega

lemma crosses_false_of_ortho_left {e f : Segment} (he : IsOrtho e) (hf : IsFull f) :
    crosses e f = false := by
  unfold crosses
  rw [decide_eq_false_iff_not]
  rintro ⟨h1, _⟩
  unfold turn at h1
  rcases he with ⟨he1, he2, ⟨hdx, hdy⟩ | ⟨hdx, hdy⟩⟩
  · have hfe := isFull_endpoints_even hf
    rw [isEvenPt_iff_mod] at he1 he2 hfe
    rw [hdx, show e.2.2 - e.1.2 = 0 by omega] at h1
    have hdiff : -2 ≤ f.2.2 - f.1.2 ∧ f.2.2 - f.1.2 ≤ 2 := by
      rcases hf with ⟨_, _, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, _, _, h | h⟩ <;> omega
    have hprod : (f.1.2 - e.1.2) * (f.2.2 - e.1.2) < 0 := by
      have ha : 2 * (f.1.2 - e.1.2) - 0 * (f.1.1 - e.1.1) = 2 * (f.1.2 - e.1.2) := by omega
      have hb : 2 * (f.2.2 - e.1.2) - 0 * (f.2.1 - e.1.1) = 2 * (f.2.2 - e.1.2) := by omega
      rw [ha, hb] at h1; linarith
    have hcases : (f.1.2 < e.1.2 ∧ e.1.2 < f.2.2) ∨ (f.2.2 < e.1.2 ∧ e.1.2 < f.1.2) := by
      rcases lt_trichotomy f.1.2 e.1.2 with h | h | h
      · left; exact ⟨h, by nlinarith⟩
      · exfalso; rw [h] at hprod; linarith
      · right; exact ⟨by nlinarith, h⟩
    omega
  · have hfe := isFull_endpoints_even hf
    rw [isEvenPt_iff_mod] at he1 he2 hfe
    rw [show e.2.1 - e.1.1 = 0 by omega, hdy] at h1
    have hdiff : -2 ≤ f.2.1 - f.1.1 ∧ f.2.1 - f.1.1 ≤ 2 := by
      rcases hf with ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, h, _⟩ <;> omega
    have hprod : (f.1.1 - e.1.1) * (f.2.1 - e.1.1) < 0 := by
      have ha : 0 * (f.1.2 - e.1.2) - 2 * (f.1.1 - e.1.1) = -(2 * (f.1.1 - e.1.1)) := by omega
      have hb : 0 * (f.2.2 - e.1.2) - 2 * (f.2.1 - e.1.1) = -(2 * (f.2.1 - e.1.1)) := by omega
      rw [ha, hb] at h1; linarith
    have hcases : (f.1.1 < e.1.1 ∧ e.1.1 < f.2.1) ∨ (f.2.1 < e.1.1 ∧ e.1.1 < f.1.1) := by
      rcases lt_trichotomy f.1.1 e.1.1 with h | h | h
      · left; exact ⟨h, by nlinarith⟩
      · exfalso; rw [h] at hprod; linarith
      · right; exact ⟨by nlinarith, h⟩
    omega

lemma crosses_symm (e f : Segment) : crosses e f = crosses f e := by
  unfold crosses
  by_cases h1 : turn e.1 e.2 f.1 * turn e.1 e.2 f.2 < 0 <;>
  by_cases h2 : turn f.1 f.2 e.1 * turn f.1 f.2 e.2 < 0 <;> simp [h1, h2]

lemma crosses_full_full_spec {e f : Segment} (he : IsFull e) (hf : IsFull f)
    (hc : crosses e f = true) :
    IsDiag e ∧ IsDiag f ∧
    e.1.1 = f.1.1 ∧ e.2.1 = f.2.1 ∧
    ((e.2.2 - e.1.2 = 2 ∧ f.2.2 - f.1.2 = -2 ∧ f.1.2 = e.1.2 + 2) ∨
     (e.2.2 - e.1.2 = -2 ∧ f.2.2 - f.1.2 = 2 ∧ e.1.2 = f.1.2 + 2)) := by
  have he_diag : IsDiag e := by
    rcases he with ho | hd
    · exfalso; rw [crosses_false_of_ortho_left ho hf] at hc; exact Bool.noConfusion hc
    · exact hd
  have hf_diag : IsDiag f := by
    rcases hf with ho | hd
    · exfalso; rw [crosses_symm, crosses_false_of_ortho_left ho he] at hc; exact Bool.noConfusion hc
    · exact hd
  refine ⟨he_diag, hf_diag, ?_⟩
  unfold crosses at hc
  rw [decide_eq_true_eq] at hc
  rcases hc with ⟨h1, h2⟩
  unfold turn at h1 h2
  rcases he_diag with ⟨he1, he2, hed1, hed2 | hed2⟩ <;>
  rcases hf_diag with ⟨hf1, hf2, hfd1, hfd2 | hfd2⟩
  · -- both slope +1: parallel
    rw [hed1, hed2] at h1
    have ht1 : 2 * (f.1.2 - e.1.2) - 2 * (f.1.1 - e.1.1) =
        2 * (f.2.2 - e.1.2) - 2 * (f.2.1 - e.1.1) := by omega
    rw [ht1] at h1
    nlinarith
  · -- e slope +1, f slope -1
    rw [isEvenPt_iff_mod] at he1 he2 hf1 hf2
    rw [hed1, hed2] at h1
    rw [hfd1, hfd2] at h2
    set u := (f.1.2 - e.1.2) - (f.1.1 - e.1.1)
    set v := (e.1.2 - f.1.2) + (e.1.1 - f.1.1)
    have h1' : 4 * (u * (u - 4)) < 0 := by
      have ha : 2 * (f.1.2 - e.1.2) - 2 * (f.1.1 - e.1.1) = 2 * u := by omega
      have hb : 2 * (f.2.2 - e.1.2) - 2 * (f.2.1 - e.1.1) = 2 * (u - 4) := by omega
      rw [ha, hb] at h1; linarith
    have h2' : 4 * (v * (v + 4)) < 0 := by
      have ha : 2 * (e.1.2 - f.1.2) - -2 * (e.1.1 - f.1.1) = 2 * v := by omega
      have hb : 2 * (e.2.2 - f.1.2) - -2 * (e.2.1 - f.1.1) = 2 * (v + 4) := by omega
      rw [ha, hb] at h2; linarith
    have hu : 0 < u ∧ u < 4 := by constructor <;> nlinarith only [h1']
    have hv : -4 < v ∧ v < 0 := by constructor <;> nlinarith only [h2']
    have hu2 : u = 2 := by omega
    have hv2 : v = -2 := by omega
    refine ⟨by omega, by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩
  · -- e slope -1, f slope +1
    rw [isEvenPt_iff_mod] at he1 he2 hf1 hf2
    rw [hed1, hed2] at h1
    rw [hfd1, hfd2] at h2
    set u := (f.1.2 - e.1.2) + (f.1.1 - e.1.1)
    set v := (e.1.2 - f.1.2) - (e.1.1 - f.1.1)
    have h1' : 4 * (u * (u + 4)) < 0 := by
      have ha : 2 * (f.1.2 - e.1.2) - -2 * (f.1.1 - e.1.1) = 2 * u := by omega
      have hb : 2 * (f.2.2 - e.1.2) - -2 * (f.2.1 - e.1.1) = 2 * (u + 4) := by omega
      rw [ha, hb] at h1; linarith
    have h2' : 4 * (v * (v - 4)) < 0 := by
      have ha : 2 * (e.1.2 - f.1.2) - 2 * (e.1.1 - f.1.1) = 2 * v := by omega
      have hb : 2 * (e.2.2 - f.1.2) - 2 * (e.2.1 - f.1.1) = 2 * (v - 4) := by omega
      rw [ha, hb] at h2; linarith
    have hu : -4 < u ∧ u < 0 := by constructor <;> nlinarith only [h1']
    have hv : 0 < v ∧ v < 4 := by constructor <;> nlinarith only [h2']
    have hu2 : u = -2 := by omega
    have hv2 : v = 2 := by omega
    refine ⟨by omega, by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
  · -- both slope -1: parallel
    rw [hed1, hed2] at h1
    have ht1 : 2 * (f.1.2 - e.1.2) - -2 * (f.1.1 - e.1.1) =
        2 * (f.2.2 - e.1.2) - -2 * (f.2.1 - e.1.1) := by omega
    rw [ht1] at h1
    nlinarith

lemma clashes_full_full_iff {e f : Segment} (he : IsFull e) (hf : IsFull f) :
    clashes e f = true ↔ e = f ∨ crosses e f = true := by
  have he_ev := isFull_endpoints_even he
  have hf_ev := isFull_endpoints_even hf
  unfold clashes
  rw [inInterior_false_of_even_full he_ev.1 hf,
      inInterior_false_of_even_full he_ev.2 hf,
      inInterior_false_of_even_full hf_ev.1 he,
      inInterior_false_of_even_full hf_ev.2 he]
  simp

lemma crosses_full_half_false {e h : Segment} (he : IsFull e) (hh : IsHalf h) :
    crosses e h = false := by
  unfold crosses
  rw [decide_eq_false_iff_not]
  rintro ⟨h1, _⟩
  unfold turn at h1
  rcases hh with ⟨hdx, hdy, hpar⟩
  have h1_mod : h.1.1 % 2 = h.1.2 % 2 := by
    rcases hpar with ⟨ha, _⟩ | ⟨⟨ha1, ha2⟩, _⟩
    · rw [isEvenPt_iff_mod] at ha; omega
    · omega
  rcases he with ⟨he1, he2, ⟨edx, edy⟩ | ⟨edx, edy⟩⟩ | ⟨he1, he2, edx, edy | edy⟩
  · rw [isEvenPt_iff_mod] at he1 he2
    rw [edx, show e.2.2 - e.1.2 = 0 by omega] at h1
    have hprod : (h.1.2 - e.1.2) * (h.2.2 - e.1.2) < 0 := by
      have ha : 2 * (h.1.2 - e.1.2) - 0 * (h.1.1 - e.1.1) = 2 * (h.1.2 - e.1.2) := by omega
      have hb : 2 * (h.2.2 - e.1.2) - 0 * (h.2.1 - e.1.1) = 2 * (h.2.2 - e.1.2) := by omega
      rw [ha, hb] at h1; linarith
    rcases hdy with hdy | hdy <;>
    · rcases lt_trichotomy h.1.2 e.1.2 with hc | hc | hc
      · have : e.1.2 < h.2.2 := by nlinarith
        omega
      · rw [hc] at hprod; linarith
      · have : h.2.2 < e.1.2 := by nlinarith
        omega
  · rw [isEvenPt_iff_mod] at he1 he2
    rw [show e.2.1 - e.1.1 = 0 by omega, edy] at h1
    have hprod : (h.1.1 - e.1.1) * (h.2.1 - e.1.1) < 0 := by
      have ha : 0 * (h.1.2 - e.1.2) - 2 * (h.1.1 - e.1.1) = -(2 * (h.1.1 - e.1.1)) := by omega
      have hb : 0 * (h.2.2 - e.1.2) - 2 * (h.2.1 - e.1.1) = -(2 * (h.2.1 - e.1.1)) := by omega
      rw [ha, hb] at h1; linarith
    rcases lt_trichotomy h.1.1 e.1.1 with hc | hc | hc
    · have : e.1.1 < h.2.1 := by nlinarith
      omega
    · rw [hc] at hprod; linarith
    · have : h.2.1 < e.1.1 := by nlinarith
      omega
  · rw [isEvenPt_iff_mod] at he1 he2
    rw [edx, edy] at h1
    rcases hdy with hdy | hdy
    · have ht : 2 * (h.1.2 - e.1.2) - 2 * (h.1.1 - e.1.1) =
          2 * (h.2.2 - e.1.2) - 2 * (h.2.1 - e.1.1) := by omega
      rw [ht] at h1; nlinarith
    · set u := (h.1.2 - e.1.2) - (h.1.1 - e.1.1)
      have hu_even : u % 2 = 0 := by omega
      have hprod : u * (u - 2) < 0 := by
        have ha : 2 * (h.1.2 - e.1.2) - 2 * (h.1.1 - e.1.1) = 2 * u := by omega
        have hb : 2 * (h.2.2 - e.1.2) - 2 * (h.2.1 - e.1.1) = 2 * (u - 2) := by omega
        rw [ha, hb] at h1; linarith
      have : 0 < u ∧ u < 2 := by constructor <;> nlinarith
      omega
  · rw [isEvenPt_iff_mod] at he1 he2
    rw [edx, edy] at h1
    rcases hdy with hdy | hdy
    · set u := (h.1.2 - e.1.2) + (h.1.1 - e.1.1)
      have hu_even : u % 2 = 0 := by omega
      have hprod : u * (u + 2) < 0 := by
        have ha : 2 * (h.1.2 - e.1.2) - -2 * (h.1.1 - e.1.1) = 2 * u := by omega
        have hb : 2 * (h.2.2 - e.1.2) - -2 * (h.2.1 - e.1.1) = 2 * (u + 2) := by omega
        rw [ha, hb] at h1; linarith
      have : -2 < u ∧ u < 0 := by constructor <;> nlinarith
      omega
    · have ht : 2 * (h.1.2 - e.1.2) - -2 * (h.1.1 - e.1.1) =
          2 * (h.2.2 - e.1.2) - -2 * (h.2.1 - e.1.1) := by omega
      rw [ht] at h1; nlinarith

lemma clashes_full_half_iff {e h : Segment} (he : IsFull e) (hh : IsHalf h) :
    clashes e h = true ↔ inInterior (oddEnd h) e = true := by
  have hne : e ≠ h := by
    intro hEq; subst hEq
    have := isFull_endpoints_even he
    rcases hh with ⟨_, _, ⟨_, ho⟩ | ⟨ho, _⟩⟩
    · exact not_even_and_odd _ this.2 ho
    · exact not_even_and_odd _ this.1 ho
  unfold clashes
  rw [beq_eq_false_iff_ne.2 hne,
      crosses_full_half_false he hh,
      inInterior_false_of_half hh,
      inInterior_false_of_half hh]
  rcases isHalf_endpoints_eq_pair hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, inInterior_false_of_even_full (isHalf_evenEnd_spec hh).2 he]
    simp
  · rw [h1, h2, inInterior_false_of_even_full (isHalf_evenEnd_spec hh).2 he]
    simp

lemma clashes_symm (e f : Segment) : clashes e f = clashes f e := by
  unfold clashes
  rw [crosses_symm]
  have hbeq : (e == f) = (f == e) := by
    by_cases h : e = f <;> simp [h, eq_comm]
  rw [hbeq]
  cases (f == e) <;> cases crosses f e <;>
    cases inInterior e.1 f <;> cases inInterior e.2 f <;>
    cases inInterior f.1 e <;> cases inInterior f.2 e <;> rfl

lemma clashes_half_half_false {h1 h2 : Segment} (hh1 : IsHalf h1) (hh2 : IsHalf h2)
    (hne : h1 ≠ h2) : clashes h1 h2 = false := by
  unfold clashes
  rw [beq_eq_false_iff_ne.2 hne,
      inInterior_false_of_half hh1, inInterior_false_of_half hh1,
      inInterior_false_of_half hh2, inInterior_false_of_half hh2]
  suffices hcr : crosses h1 h2 = false by simp [hcr]
  unfold crosses
  rw [decide_eq_false_iff_not]
  rintro ⟨hc1, _⟩
  unfold turn at hc1
  rcases hh1 with ⟨dx1, dy1 | dy1, p1⟩ <;> rcases hh2 with ⟨dx2, dy2 | dy2, p2⟩
  · rw [dx1, dy1] at hc1
    have ht : 1 * (h2.1.2 - h1.1.2) - 1 * (h2.1.1 - h1.1.1) =
        1 * (h2.2.2 - h1.1.2) - 1 * (h2.2.1 - h1.1.1) := by omega
    rw [ht] at hc1; nlinarith
  · rw [dx1, dy1] at hc1
    have hm1 : h1.1.1 % 2 = h1.1.2 % 2 := by
      rcases p1 with ⟨ha, _⟩ | ⟨⟨ha1, ha2⟩, _⟩
      · rw [isEvenPt_iff_mod] at ha; omega
      · omega
    have hm2 : h2.1.1 % 2 = h2.1.2 % 2 := by
      rcases p2 with ⟨ha, _⟩ | ⟨⟨ha1, ha2⟩, _⟩
      · rw [isEvenPt_iff_mod] at ha; omega
      · omega
    set u := (h2.1.2 - h1.1.2) - (h2.1.1 - h1.1.1)
    have hu_even : u % 2 = 0 := by omega
    have hprod : u * (u - 2) < 0 := by
      have ha : 1 * (h2.1.2 - h1.1.2) - 1 * (h2.1.1 - h1.1.1) = u := by omega
      have hb : 1 * (h2.2.2 - h1.1.2) - 1 * (h2.2.1 - h1.1.1) = u - 2 := by omega
      rw [ha, hb] at hc1; exact hc1
    have : 0 < u ∧ u < 2 := by constructor <;> nlinarith
    omega
  · rw [dx1, dy1] at hc1
    have hm1 : h1.1.1 % 2 = h1.1.2 % 2 := by
      rcases p1 with ⟨ha, _⟩ | ⟨⟨ha1, ha2⟩, _⟩
      · rw [isEvenPt_iff_mod] at ha; omega
      · omega
    have hm2 : h2.1.1 % 2 = h2.1.2 % 2 := by
      rcases p2 with ⟨ha, _⟩ | ⟨⟨ha1, ha2⟩, _⟩
      · rw [isEvenPt_iff_mod] at ha; omega
      · omega
    set u := (h2.1.2 - h1.1.2) + (h2.1.1 - h1.1.1)
    have hu_even : u % 2 = 0 := by omega
    have hprod : u * (u + 2) < 0 := by
      have ha : 1 * (h2.1.2 - h1.1.2) - -1 * (h2.1.1 - h1.1.1) = u := by omega
      have hb : 1 * (h2.2.2 - h1.1.2) - -1 * (h2.2.1 - h1.1.1) = u + 2 := by omega
      rw [ha, hb] at hc1; exact hc1
    have : -2 < u ∧ u < 0 := by constructor <;> nlinarith
    omega
  · rw [dx1, dy1] at hc1
    have ht : 1 * (h2.1.2 - h1.1.2) - -1 * (h2.1.1 - h1.1.1) =
        1 * (h2.2.2 - h1.1.2) - -1 * (h2.2.1 - h1.1.1) := by omega
    rw [ht] at hc1; nlinarith

lemma inInterior_odd_full_midpoint {p : Point} {e : Segment}
    (hp : IsOddPt p) (he : IsFull e) (hin : inInterior p e = true) :
    IsDiag e ∧ 2 * p.1 = e.1.1 + e.2.1 ∧ 2 * p.2 = e.1.2 + e.2.2 := by
  rcases hp with ⟨hp1, hp2⟩
  unfold inInterior at hin
  rw [decide_eq_true_eq] at hin
  rcases hin with ⟨hne1, hne2, hturn, hx1, hx2, hy1, hy2⟩
  unfold turn at hturn
  rcases he with ⟨he1, he2, ⟨hdx, hdy⟩ | ⟨hdx, hdy⟩⟩ | ⟨he1, he2, hdx, hdy | hdy⟩
  · rw [isEvenPt_iff_mod] at he1 he2; omega
  · rw [isEvenPt_iff_mod] at he1 he2; omega
  · rw [isEvenPt_iff_mod] at he1 he2
    rw [hdx, hdy] at hturn
    refine ⟨⟨(isEvenPt_iff_mod _).2 he1, (isEvenPt_iff_mod _).2 he2, hdx, Or.inl hdy⟩, ?_, ?_⟩
    · omega
    · omega
  · rw [isEvenPt_iff_mod] at he1 he2
    rw [hdx, hdy] at hturn
    refine ⟨⟨(isEvenPt_iff_mod _).2 he1, (isEvenPt_iff_mod _).2 he2, hdx, Or.inr hdy⟩, ?_, ?_⟩
    · omega
    · omega

lemma full_same_odd_interior_clashes {p : Point} {e f : Segment}
    (hp : IsOddPt p) (he : IsFull e) (hf : IsFull f)
    (hin1 : inInterior p e = true) (hin2 : inInterior p f = true) :
    clashes e f = true := by
  rcases inInterior_odd_full_midpoint hp he hin1 with ⟨hed, hx1, hy1⟩
  rcases inInterior_odd_full_midpoint hp hf hin2 with ⟨hfd, hx2, hy2⟩
  rw [clashes_full_full_iff he hf]
  by_cases heq : e = f
  · exact Or.inl heq
  · right
    unfold crosses
    rw [decide_eq_true_eq]
    unfold turn
    rcases hed with ⟨_, _, hed1, hed2 | hed2⟩ <;>
    rcases hfd with ⟨_, _, hfd1, hfd2 | hfd2⟩
    · exfalso; apply heq; rcases e with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩; rcases f with ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩
      simp at *; omega
    · constructor
      · rw [hed1, hed2]; nlinarith
      · rw [hfd1, hfd2]; nlinarith
    · constructor
      · rw [hed1, hed2]; nlinarith
      · rw [hfd1, hfd2]; nlinarith
    · exfalso; apply heq; rcases e with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩; rcases f with ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩
      simp at *; omega

lemma inInterior_midpoint_of_crosses {e f : Segment} (he : IsFull e) (hf : IsFull f)
    (hc : crosses e f = true) :
    inInterior ((e.1.1 + e.2.1) / 2, (e.1.2 + e.2.2) / 2) f = true := by
  rcases crosses_full_full_spec he hf hc with ⟨hed, hfd, hx1, hx2, ⟨hed2, hfd2, hy⟩ | ⟨hed2, hfd2, hy⟩⟩
  · unfold inInterior
    rw [decide_eq_true_eq]
    unfold turn
    rcases hed with ⟨he1, he2, hed1, _⟩
    rcases hfd with ⟨hf1, hf2, hfd1, _⟩
    rw [isEvenPt_iff_mod] at he1 he2 hf1 hf2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; simp [Prod.ext_iff] at h; omega
    · intro h; simp [Prod.ext_iff] at h; omega
    · dsimp only; rw [hfd1, hfd2]; omega
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
  · unfold inInterior
    rw [decide_eq_true_eq]
    unfold turn
    rcases hed with ⟨he1, he2, hed1, _⟩
    rcases hfd with ⟨hf1, hf2, hfd1, _⟩
    rw [isEvenPt_iff_mod] at he1 he2 hf1 hf2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; simp [Prod.ext_iff] at h; omega
    · intro h; simp [Prod.ext_iff] at h; omega
    · dsimp only; rw [hfd1, hfd2]; omega
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega

lemma shortFits_false_of_inInterior {start tip : Point} {f : Segment}
    (hin : inInterior start f = true) : shortFits start tip f = false := by
  unfold shortFits
  simp [hin]

/-! 2. Neighbors and proposals helpers -/

lemma mem_neighbors_iff (S : Finset Segment) (p q : Point) :
    q ∈ neighbors S p ↔ ∃ e ∈ S, (e.1 = p ∧ e.2 = q) ∨ (e.2 = p ∧ e.1 = q) := by
  unfold neighbors
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨heS, h1 | h2⟩, hq⟩
    · refine ⟨e, heS, Or.inl ⟨h1, ?_⟩⟩
      simpa [h1] using hq
    · by_cases h1 : e.1 = p
      · refine ⟨e, heS, Or.inl ⟨h1, ?_⟩⟩
        simpa [h1] using hq
      · refine ⟨e, heS, Or.inr ⟨h2, ?_⟩⟩
        simpa [h1] using hq
  · rintro ⟨e, heS, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨e, ⟨heS, Or.inl h1⟩, by simp [h1, h2]⟩
    · by_cases h1' : e.1 = p
      · exact ⟨e, ⟨heS, Or.inl h1'⟩, by rw [if_pos h1', h1, ← h1', h2]⟩
      · exact ⟨e, ⟨heS, Or.inr h1⟩, by rw [if_neg h1', h2]⟩

lemma neighbors_mono {S T : Finset Segment} (hST : S ⊆ T) (p : Point) :
    neighbors S p ⊆ neighbors T p := by
  intro q hq
  rw [mem_neighbors_iff] at hq ⊢
  rcases hq with ⟨e, heS, h⟩
  exact ⟨e, hST heS, h⟩

lemma mem_proposals_iff (S : Finset Segment) (p d : Point) :
    (p, d) ∈ proposals S ↔
      ∃ q, neighbors S p = {q} ∧
        d ∈ branchDirections (Int.sign (p.1 - q.1)) (Int.sign (p.2 - q.2)) := by
  unfold proposals
  simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p', ⟨e, heS, hp'⟩, hmem⟩
    split_ifs at hmem with hcard
    · simp only [Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq] at hmem
      rcases hmem with ⟨q, hq, d', hd', hp_eq, hd_eq⟩
      subst hp_eq
      subst hd_eq
      have hsing : neighbors S p' = {q} :=
        (Finset.card_eq_one.1 hcard).elim fun x hx => by
          rw [hx] at hq ⊢
          rw [Finset.mem_singleton.1 hq]
      exact ⟨q, hsing, hd'⟩
    · simp at hmem
  · rintro ⟨q, hsing, hd⟩
    have hq : q ∈ neighbors S p := by simp [hsing]
    rw [mem_neighbors_iff] at hq
    rcases hq with ⟨e, heS, ⟨h1, _⟩ | ⟨h2, _⟩⟩
    · refine ⟨p, ⟨e, heS, Or.inl h1.symm⟩, ?_⟩
      simp [hsing, hd]
    · refine ⟨p, ⟨e, heS, Or.inr h2.symm⟩, ?_⟩
      simp [hsing, hd]

/-! 3. Step parity and inductive equivalence of pattern true / pattern false -/

def StepOk (n : ℕ) (e : Segment) : Prop :=
  if n % 2 = 0 then IsOrtho e
  else if n % 4 = 1 then IsDiag e ∧ ((e.1.1 + e.1.2) / 2) % 2 = 0
  else IsDiag e ∧ ((e.1.1 + e.1.2) / 2) % 2 = 1

def ActiveEnd (n : ℕ) (p q : Point) : Prop :=
  if n % 4 = 1 then IsDiag (segment p q) ∧ ((p.1 + p.2) / 2) % 2 = 0
  else if n % 4 = 2 then IsOrtho (segment p q) ∧ ((p.1 + p.2) / 2) % 2 = 1
  else if n % 4 = 3 then IsDiag (segment p q) ∧ ((p.1 + p.2) / 2) % 2 = 1
  else IsOrtho (segment p q) ∧ ((p.1 + p.2) / 2) % 2 = 0

lemma stepOk_isFull {n : ℕ} {e : Segment} (h : StepOk n e) : IsFull e := by
  unfold StepOk at h
  split_ifs at h
  · exact Or.inl h
  · exact Or.inr h.1
  · exact Or.inr h.1

lemma stepOk_no_mutual_clash {n : ℕ} {e f : Segment}
    (he : StepOk n e) (hf : StepOk n f) (hne : e ≠ f) :
    clashes e f = false := by
  by_contra h
  have ht : clashes e f = true := by cases hc : clashes e f <;> simp_all
  rw [clashes_full_full_iff (stepOk_isFull he) (stepOk_isFull hf)] at ht
  rcases ht with rfl | hcr
  · exact hne rfl
  · rcases crosses_full_full_spec (stepOk_isFull he) (stepOk_isFull hf) hcr with
      ⟨hed, hfd, hx1, _, ⟨_, _, hy⟩ | ⟨_, _, hy⟩⟩
    · unfold StepOk at he hf
      split_ifs at he hf
      · rcases he with ⟨_, _, ⟨_, h⟩ | ⟨h, _⟩⟩ <;> rcases hed with ⟨_, _, _, _⟩ <;> omega
      · omega
      · omega
    · unfold StepOk at he hf
      split_ifs at he hf
      · rcases he with ⟨_, _, ⟨_, h⟩ | ⟨h, _⟩⟩ <;> rcases hed with ⟨_, _, _, _⟩ <;> omega
      · omega
      · omega

lemma branch_from_full {p q d : Point} (hfull : IsFull (segment p q))
    (hd : d ∈ branchDirections (Int.sign (p.1 - q.1)) (Int.sign (p.2 - q.2))) :
    ((IsDiag (segment p q) ∧ IsOrtho (fullSegment (p, d)) ∧ (d.1 = 0 ∨ d.2 = 0)) ∨
     (IsOrtho (segment p q) ∧ IsDiag (fullSegment (p, d)) ∧ d.1 ≠ 0 ∧ d.2 ≠ 0)) ∧
    ((d.1 = 0 ∧ (d.2 = 1 ∨ d.2 = -1)) ∨ (d.2 = 0 ∧ (d.1 = 1 ∨ d.1 = -1)) ∨
     ((d.1 = 1 ∨ d.1 = -1) ∧ (d.2 = 1 ∨ d.2 = -1))) := by
  have hpq := segment_mem_endpoints p q
  have hs2 : Int.sign 2 = 1 := rfl
  have hsm2 : Int.sign (-2) = -1 := rfl
  have hs0 : Int.sign 0 = 0 := rfl
  rcases hfull with ⟨h1, h2, hortho⟩ | ⟨h1, h2, hdx, hdy⟩
  · -- segment p q is ortho -> d is diagonal
    have hpe : IsEvenPt p := by rcases hpq with ⟨ha, _⟩ | ⟨_, hb⟩ <;> [rw [← ha]; rw [← hb]] <;> assumption
    have hqe : IsEvenPt q := by rcases hpq with ⟨_, hb⟩ | ⟨ha, _⟩ <;> [rw [← hb]; rw [← ha]] <;> assumption
    rw [isEvenPt_iff_mod] at hpe hqe
    have hdelta : ((p.1 - q.1 = 2 ∨ p.1 - q.1 = -2) ∧ p.2 - q.2 = 0) ∨
        (p.1 - q.1 = 0 ∧ (p.2 - q.2 = 2 ∨ p.2 - q.2 = -2)) := by
      rcases hpq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> (rw [ha, hb] at hortho; rcases hortho with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega)
    have hd_cases : (d.1 = 1 ∨ d.1 = -1) ∧ (d.2 = 1 ∨ d.2 = -1) := by
      rcases hdelta with ⟨hx | hx, hy⟩ | ⟨hx, hy | hy⟩ <;>
        simp [hx, hy, hs2, hsm2, hs0, branchDirections] at hd <;> rcases hd with rfl | rfl <;> omega
    have hdiag : IsDiag (fullSegment (p, d)) := by
      unfold fullSegment extend S_oeis_a194701.segment
      rcases hd_cases with ⟨hd1 | hd1, hd2 | hd2⟩ <;>
        simp only [hd1, hd2] <;> split_ifs <;>
        refine ⟨(isEvenPt_iff_mod _).2 ⟨by dsimp; omega, by dsimp; omega⟩,
                (isEvenPt_iff_mod _).2 ⟨by dsimp; omega, by dsimp; omega⟩, by dsimp; omega, ?_⟩ <;>
        (dsimp; omega)
    exact ⟨Or.inr ⟨⟨h1, h2, hortho⟩, hdiag, by omega, by omega⟩, Or.inr (Or.inr hd_cases)⟩
  · -- segment p q is diag -> d is ortho
    have hpe : IsEvenPt p := by rcases hpq with ⟨ha, _⟩ | ⟨_, hb⟩ <;> [rw [← ha]; rw [← hb]] <;> assumption
    rw [isEvenPt_iff_mod] at hpe
    have hdelta : (p.1 - q.1 = 2 ∨ p.1 - q.1 = -2) ∧ (p.2 - q.2 = 2 ∨ p.2 - q.2 = -2) := by
      rcases hpq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> (rw [ha, hb] at hdx hdy; rcases hdy with hdy | hdy <;> omega)
    have hd_cases : (d.1 = 0 ∧ (d.2 = 1 ∨ d.2 = -1)) ∨ (d.2 = 0 ∧ (d.1 = 1 ∨ d.1 = -1)) := by
      rcases hdelta with ⟨hx | hx, hy | hy⟩ <;>
        simp [hx, hy, hs2, hsm2, hs0, branchDirections] at hd <;> rcases hd with rfl | rfl <;> omega
    have hortho : IsOrtho (fullSegment (p, d)) := by
      unfold fullSegment extend S_oeis_a194701.segment
      rcases hd_cases with ⟨hd1, hd2 | hd2⟩ | ⟨hd2, hd1 | hd1⟩ <;>
        simp only [hd1, hd2] <;> split_ifs <;>
        refine ⟨(isEvenPt_iff_mod _).2 ⟨by dsimp; omega, by dsimp; omega⟩,
                (isEvenPt_iff_mod _).2 ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩ <;>
        (dsimp; omega)
    exact ⟨Or.inl ⟨⟨h1, h2, hdx, hdy⟩, hortho, by omega⟩,
           hd_cases.imp id (fun h => Or.inl h)⟩

lemma branch_activeEnd {n : ℕ} {p q d : Point} (hact : ActiveEnd n p q)
    (hd : d ∈ branchDirections (Int.sign (p.1 - q.1)) (Int.sign (p.2 - q.2))) :
    StepOk (n + 1) (fullSegment (p, d)) ∧
    ActiveEnd (n + 1) (extend p d 2) p := by
  have hfull : IsFull (segment p q) := by
    unfold ActiveEnd at hact; split_ifs at hact
    · exact Or.inr hact.1
    · exact Or.inl hact.1
    · exact Or.inr hact.1
    · exact Or.inl hact.1
  rcases branch_from_full hfull hd with ⟨hcase, hdir⟩
  have hpe : IsEvenPt p := by
    rcases segment_mem_endpoints p q with ⟨ha, _⟩ | ⟨_, hb⟩
    · rw [← ha]; exact (isFull_endpoints_even hfull).1
    · rw [← hb]; exact (isFull_endpoints_even hfull).2
  rw [isEvenPt_iff_mod] at hpe
  have hseg_eq : segment (extend p d 2) p = fullSegment (p, d) := by
    rw [segment_symm_eq]; rfl
  unfold ActiveEnd at hact ⊢
  unfold StepOk
  split_ifs at hact with h1 h2 h3
  · -- n % 4 = 1 -> (n+1) % 4 = 2
    have hne_o : ¬ IsOrtho (segment p q) := by
      intro ho; rcases ho with ⟨_, _, ⟨_, h⟩ | ⟨h, _⟩⟩ <;> rcases hact.1 with ⟨_, _, hdx, hdy | hdy⟩ <;> omega
    rcases hcase with ⟨_, hortho, hortho_d⟩ | ⟨ho, _⟩
    · have hmod1 : (n + 1) % 2 = 0 := by omega
      have hmod4 : (n + 1) % 4 = 2 := by omega
      have hpar : (((extend p d 2).1 + (extend p d 2).2) / 2) % 2 = 1 := by
        unfold extend; dsimp only
        rcases hdir with ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ | ⟨h | h, h' | h'⟩ <;> omega
      simp only [hmod1, hmod4, ite_true, show ¬ (2 : ℕ) = 1 by decide, ite_false, hseg_eq]
      exact ⟨hortho, hortho, hpar⟩
    · exact absurd ho hne_o
  · -- n % 4 = 2 -> (n+1) % 4 = 3
    have hne_d : ¬ IsDiag (segment p q) := by
      intro hd'; rcases hact.1 with ⟨_, _, ⟨_, h⟩ | ⟨h, _⟩⟩ <;> rcases hd' with ⟨_, _, hdx, hdy | hdy⟩ <;> omega
    rcases hcase with ⟨hd', _⟩ | ⟨_, hdiag, hd1, hd2⟩
    · exact absurd hd' hne_d
    · have hmod2 : (n + 1) % 2 ≠ 0 := by omega
      have hmod4 : (n + 1) % 4 = 3 := by omega
      have hd_c : (d.1 = 1 ∨ d.1 = -1) ∧ (d.2 = 1 ∨ d.2 = -1) := by
        rcases hdir with ⟨h, _⟩ | ⟨h, _⟩ | h <;> first | exact absurd h hd1 | exact absurd h hd2 | exact h
      have hpar_e : (((fullSegment (p, d)).1.1 + (fullSegment (p, d)).1.2) / 2) % 2 = 1 := by
        unfold fullSegment extend S_oeis_a194701.segment
        rcases hd_c with ⟨h | h, h' | h'⟩ <;> simp only [h, h'] <;> split_ifs <;> (dsimp; omega)
      have hpar_r : (((extend p d 2).1 + (extend p d 2).2) / 2) % 2 = 1 := by
        unfold extend; dsimp only; rcases hd_c with ⟨h | h, h' | h'⟩ <;> omega
      simp only [hmod2, hmod4, ite_false, ite_true, show ¬ (3 : ℕ) = 1 by decide,
                 show ¬ (3 : ℕ) = 2 by decide, hseg_eq]
      exact ⟨⟨hdiag, hpar_e⟩, ⟨hdiag, hpar_r⟩⟩
  · -- n % 4 = 3 -> (n+1) % 4 = 0
    have hne_o : ¬ IsOrtho (segment p q) := by
      intro ho; rcases ho with ⟨_, _, ⟨_, h⟩ | ⟨h, _⟩⟩ <;> rcases hact.1 with ⟨_, _, hdx, hdy | hdy⟩ <;> omega
    rcases hcase with ⟨_, hortho, hortho_d⟩ | ⟨ho, _⟩
    · have hmod2 : (n + 1) % 2 = 0 := by omega
      have hmod4 : (n + 1) % 4 = 0 := by omega
      have hpar : (((extend p d 2).1 + (extend p d 2).2) / 2) % 2 = 0 := by
        unfold extend; dsimp only; rcases hdir with ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ | ⟨h | h, h' | h'⟩ <;> omega
      simp only [hmod2, hmod4, ite_true, show ¬ (0 : ℕ) = 1 by decide,
                 show ¬ (0 : ℕ) = 2 by decide, show ¬ (0 : ℕ) = 3 by decide, ite_false, hseg_eq]
      exact ⟨hortho, hortho, hpar⟩
    · exact absurd ho hne_o
  · -- n % 4 = 0 -> (n+1) % 4 = 1
    have hne_d : ¬ IsDiag (segment p q) := by
      intro hd'; rcases hact.1 with ⟨_, _, ⟨_, h⟩ | ⟨h, _⟩⟩ <;> rcases hd' with ⟨_, _, hdx, hdy | hdy⟩ <;> omega
    rcases hcase with ⟨hd', _⟩ | ⟨_, hdiag, hd1, hd2⟩
    · exact absurd hd' hne_d
    · have hmod2 : (n + 1) % 2 ≠ 0 := by omega
      have hmod4 : (n + 1) % 4 = 1 := by omega
      have hd_c : (d.1 = 1 ∨ d.1 = -1) ∧ (d.2 = 1 ∨ d.2 = -1) := by
        rcases hdir with ⟨h, _⟩ | ⟨h, _⟩ | h <;> first | exact absurd h hd1 | exact absurd h hd2 | exact h
      have hpar_e : (((fullSegment (p, d)).1.1 + (fullSegment (p, d)).1.2) / 2) % 2 = 0 := by
        unfold fullSegment extend S_oeis_a194701.segment
        rcases hd_c with ⟨h | h, h' | h'⟩ <;> simp only [h, h'] <;> split_ifs <;> (dsimp; omega)
      have hpar_r : (((extend p d 2).1 + (extend p d 2).2) / 2) % 2 = 0 := by
        unfold extend; dsimp only; rcases hd_c with ⟨h | h, h' | h'⟩ <;> omega
      simp only [hmod2, hmod4, ite_false, ite_true, hseg_eq]
      exact ⟨⟨hdiag, hpar_e⟩, ⟨hdiag, hpar_r⟩⟩

lemma halfSegment_isHalf {p d : Point} (hp : IsEvenPt p)
    (hd : (d.1 = 1 ∨ d.1 = -1) ∧ (d.2 = 1 ∨ d.2 = -1)) :
    IsHalf (segment p (extend p d 1)) ∧
    oddEnd (segment p (extend p d 1)) = extend p d 1 ∧
    evenEnd (segment p (extend p d 1)) = p := by
  rw [isEvenPt_iff_mod] at hp
  rcases hd with ⟨h1 | h1, h2 | h2⟩
  · have hseg : segment p (extend p d 1) = (p, (p.1 + 1, p.2 + 1)) := by
      unfold extend S_oeis_a194701.segment; rw [h1, h2]; split_ifs <;> [ (ext <;> simp <;> omega); omega ]
    rw [hseg]
    refine ⟨⟨by dsimp; omega, by dsimp; omega,
             Or.inl ⟨(isEvenPt_iff_mod _).2 hp, ⟨by dsimp; omega, by dsimp; omega⟩⟩⟩, ?_, ?_⟩
    · unfold oddEnd extend; rw [h1, h2]; simp [hp.1]
    · unfold evenEnd; simp [hp.1]
  · have hseg : segment p (extend p d 1) = (p, (p.1 + 1, p.2 - 1)) := by
      unfold extend S_oeis_a194701.segment; rw [h1, h2]; split_ifs <;> [ (ext <;> simp <;> omega); omega ]
    rw [hseg]
    refine ⟨⟨by dsimp; omega, by dsimp; omega,
             Or.inl ⟨(isEvenPt_iff_mod _).2 hp, ⟨by dsimp; omega, by dsimp; omega⟩⟩⟩, ?_, ?_⟩
    · unfold oddEnd extend; rw [h1, h2]; simp [hp.1]; omega
    · unfold evenEnd; simp [hp.1]
  · have hseg : segment p (extend p d 1) = ((p.1 - 1, p.2 + 1), p) := by
      unfold extend S_oeis_a194701.segment; rw [h1, h2]; split_ifs <;> [ omega; (ext <;> simp <;> omega) ]
    rw [hseg]
    have hmod : (p.1 - 1) % 2 = 1 := by omega
    refine ⟨⟨by dsimp; omega, by dsimp; omega,
             Or.inr ⟨⟨hmod, by dsimp; omega⟩, (isEvenPt_iff_mod _).2 hp⟩⟩, ?_, ?_⟩
    · unfold oddEnd extend; rw [h1, h2]; simp [hmod]; omega
    · unfold evenEnd; simp [show (p.1 - 1) % 2 ≠ 0 by omega]
  · have hseg : segment p (extend p d 1) = ((p.1 - 1, p.2 - 1), p) := by
      unfold extend S_oeis_a194701.segment; rw [h1, h2]; split_ifs <;> [ omega; (ext <;> simp <;> omega) ]
    rw [hseg]
    have hmod : (p.1 - 1) % 2 = 1 := by omega
    refine ⟨⟨by dsimp; omega, by dsimp; omega,
             Or.inr ⟨⟨hmod, by dsimp; omega⟩, (isEvenPt_iff_mod _).2 hp⟩⟩, ?_, ?_⟩
    · unfold oddEnd extend; rw [h1, h2]; simp [hmod]; omega
    · unfold evenEnd; simp [show (p.1 - 1) % 2 ≠ 0 by omega]

structure Inv (n : ℕ) : Prop where
  sub : pattern false n ⊆ pattern true n
  full2 : ∀ e ∈ pattern false n, IsFull e
  half3 : ∀ h ∈ pattern true n, h ∉ pattern false n →
    IsHalf h ∧
    (∃ f ∈ pattern false n, inInterior (oddEnd h) f = true) ∧
    (neighbors (pattern false n) (evenEnd h)).Nonempty
  dead2 : ∀ p q, neighbors (pattern false n) p = {q} →
    ActiveEnd n p q ∨
    ∀ d ∈ branchDirections (Int.sign (p.1 - q.1)) (Int.sign (p.2 - q.2)),
      ∃ f ∈ pattern false n, clashes (fullSegment (p, d)) f = true
  diff_exp : ∀ p q, neighbors (pattern false n) p = {q} →
    neighbors (pattern true n) p ≠ {q} →
    ∀ d ∈ branchDirections (Int.sign (p.1 - q.1)) (Int.sign (p.2 - q.2)),
      ∃ f ∈ pattern false n, clashes (fullSegment (p, d)) f = true
  dead3 : ∀ p q, IsEvenPt p → neighbors (pattern true n) p = {q} →
    ActiveEnd n p q ∨
    ∀ d ∈ branchDirections (Int.sign (p.1 - q.1)) (Int.sign (p.2 - q.2)),
      (∃ f ∈ pattern false n, clashes (fullSegment (p, d)) f = true) ∧
      (d.1 ≠ 0 → d.2 ≠ 0 → ∃ f ∈ pattern true n, shortFits p (extend p d 1) f = false)

lemma inv_one : Inv 1 := by
  have h1 : pattern false 1 = {((0, 0), (2, 2))} := by decide
  have h1' : pattern true 1 = {((0, 0), (2, 2))} := by decide
  have hdiag0 : IsDiag ((0, 0), (2, 2)) :=
    ⟨⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩, ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩, rfl, Or.inl rfl⟩
  have hseg01 : segment (0, 0) (2, 2) = ((0, 0), (2, 2)) := by decide
  have hseg10 : segment (2, 2) (0, 0) = ((0, 0), (2, 2)) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, h1']
  · intro e he
    rw [h1, Finset.mem_singleton] at he; subst he
    exact Or.inr hdiag0
  · intro h h3 h2; rw [h1', ← h1] at h3; exact absurd h3 h2
  · intro p q hnq
    have hmem : q ∈ neighbors (pattern false 1) p := by simp [hnq]
    rw [mem_neighbors_iff] at hmem
    rcases hmem with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [h1, Finset.mem_singleton] at he; subst he
      left; unfold ActiveEnd; simp [hseg01]; exact hdiag0
    · rw [h1, Finset.mem_singleton] at he; subst he
      left; unfold ActiveEnd; simp [hseg10]; exact hdiag0
  · intro p q h2 h3; rw [h1', ← h1] at h3; exact absurd h2 h3
  · intro p q _ hnq
    rw [h1', ← h1] at hnq
    have hmem : q ∈ neighbors (pattern false 1) p := by simp [hnq]
    rw [mem_neighbors_iff] at hmem
    rcases hmem with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [h1, Finset.mem_singleton] at he; subst he
      left; unfold ActiveEnd; simp [hseg01]; exact hdiag0
    · rw [h1, Finset.mem_singleton] at he; subst he
      left; unfold ActiveEnd; simp [hseg10]; exact hdiag0

def freeOf (S : Finset Segment) : Finset Segment :=
  ((proposals S).image fullSegment).filter fun e => ∀ f ∈ S, clashes e f = false

lemma int_sign_le_one (z : ℤ) : Int.sign z ≤ 1 := by
  rcases z with (_ | n) | n <;> simp [Int.sign]

lemma segment_eq_self_of_isFull {f : Segment} (hf : IsFull f) : segment f.1 f.2 = f := by
  have hcan : f.1.1 < f.2.1 ∨ (f.1.1 = f.2.1 ∧ f.1.2 ≤ f.2.2) := by
    rcases hf with ⟨_, _, ⟨a, _⟩ | ⟨a, b⟩⟩ | ⟨_, _, a, _⟩ <;> omega
  unfold S_oeis_a194701.segment
  simp [hcan]

lemma free_set (S : Finset Segment) :
    ((proposals S).image fullSegment).filter (fun e => ∀ f ∈ S, clashes e f = false) =
    ((proposals S).image fullSegment).filter (fun e => ∀ f ∈ S, clashes e f = false) := rfl

set_option maxHeartbeats 800000 in
lemma step_analysis {n : ℕ} (hn : 1 ≤ n) (hi : Inv n) :
    let S₂ := pattern false n
    let S₃ := pattern true n
    let free₂ := ((proposals S₂).image fullSegment).filter fun e => ∀ f ∈ S₂, clashes e f = false
    let free₃ := ((proposals S₃).image fullSegment).filter fun e => ∀ f ∈ S₃, clashes e f = false
    let full₂ := withoutMutualClashes free₂
    let full₃ := withoutMutualClashes free₃
    free₃ = free₂ ∧
    full₂ = free₂ ∧
    full₃ = free₂ ∧
    (∀ e ∈ free₂, StepOk (n + 1) e) ∧
    ((n + 1) % 2 = 0 → added true S₃ = free₂) ∧
    Inv (n + 1) := by
  intro S₂ S₃ free₂ free₃ full₂ full₃
  -- Helper: any segment in free₂ satisfies StepOk (n + 1)
  have hfree2_ok : ∀ e ∈ free₂, StepOk (n + 1) e := by
    intro e he
    simp only [free₂, Finset.mem_filter, Finset.mem_image] at he
    rcases he with ⟨⟨⟨p, d⟩, hpd, rfl⟩, hno⟩
    rw [mem_proposals_iff] at hpd
    rcases hpd with ⟨q, hnq, hd⟩
    rcases hi.dead2 p q hnq with hact | hdead
    · exact (branch_activeEnd hact hd).1
    · rcases hdead d hd with ⟨f, hfS, hcl⟩
      have := hno f hfS
      rw [hcl] at this; exact Bool.noConfusion this
  -- Helper: no two distinct segments in free₂ clash
  have hfull2_eq : full₂ = free₂ := by
    apply Finset.filter_true_of_mem
    intro e he f hf hne
    exact stepOk_no_mutual_clash (hfree2_ok e he) (hfree2_ok f hf) hne.symm
  -- Helper: even endpoints in S₃ have neighbors S₂ = neighbors S₃ when card S₃ = 1
  have h_even_nbrs : ∀ p q, IsEvenPt p → neighbors S₃ p = {q} → neighbors S₂ p = {q} := by
    intro p q hp hnq3
    have hsub : neighbors S₂ p ⊆ neighbors S₃ p := neighbors_mono hi.sub p
    have hne : (neighbors S₂ p).Nonempty := by
      have hq : q ∈ neighbors S₃ p := by simp [hnq3]
      rw [mem_neighbors_iff] at hq
      rcases hq with ⟨e, he3, hpe⟩
      by_cases he2 : e ∈ S₂
      · refine ⟨q, ?_⟩
        rw [mem_neighbors_iff]; exact ⟨e, he2, hpe⟩
      · rcases hi.half3 e he3 he2 with ⟨hh, _, hne_ev⟩
        have hpe_ev : p = evenEnd e := by
          rcases isHalf_endpoints_eq_pair hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rcases hpe with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact h1
            · exfalso; rw [h2] at hp; exact not_even_and_odd _ hp (isHalf_oddEnd_spec hh).2
          · rcases hpe with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exfalso; rw [h1] at hp; exact not_even_and_odd _ hp (isHalf_oddEnd_spec hh).2
            · exact h2
        rwa [hpe_ev]
    rw [hnq3] at hsub
    exact Finset.eq_singleton_iff_nonempty_unique_mem.2
      ⟨hne, fun x hx => Finset.mem_singleton.1 (hsub hx)⟩
  -- Helper: odd endpoints in S₃ are inInterior of some f ∈ S₂
  have h_odd_in : ∀ p, ¬ IsEvenPt p → (neighbors S₃ p).Nonempty →
      ∃ f ∈ S₂, inInterior p f = true := by
    intro p hnot hne
    rcases hne with ⟨q, hq⟩
    rw [mem_neighbors_iff] at hq
    rcases hq with ⟨e, he3, hpe⟩
    by_cases he2 : e ∈ S₂
    · exfalso; apply hnot
      rcases hpe with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact (isFull_endpoints_even (hi.full2 e he2)).1
      · exact (isFull_endpoints_even (hi.full2 e he2)).2
    · rcases hi.half3 e he3 he2 with ⟨hh, ⟨f, hf2, hin⟩, _⟩
      have hpo : p = oddEnd e := by
        rcases isHalf_endpoints_eq_pair hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hpe with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exfalso; apply hnot; rw [h1]; exact (isHalf_evenEnd_spec hh).2
          · exact h2
        · rcases hpe with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact h1
          · exfalso; apply hnot; rw [h2]; exact (isHalf_evenEnd_spec hh).2
      rw [hpo]; exact ⟨f, hf2, hin⟩
  -- Prove free₃ = free₂
  have hfree3_eq : free₃ = free₂ := by
    ext e
    simp only [free₃, free₂, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨p, d⟩, hpd, rfl⟩, hno3⟩
      rw [mem_proposals_iff] at hpd
      rcases hpd with ⟨q, hnq3, hd⟩
      have hp_ev : IsEvenPt p := by
        by_contra hnot
        have hne : (neighbors S₃ p).Nonempty := ⟨q, by simp [hnq3]⟩
        rcases h_odd_in p hnot hne with ⟨f, hf2, hin⟩
        have hcl : clashes (fullSegment (p, d)) f = true := by
          unfold clashes
          rcases segment_mem_endpoints p (extend p d 2) with ⟨h1, _⟩ | ⟨_, h2⟩
          · unfold fullSegment; simp [h1, hin]
          · unfold fullSegment; simp [h2, hin]
        have := hno3 f (hi.sub hf2)
        rw [hcl] at this; exact Bool.noConfusion this
      have hnq2 := h_even_nbrs p q hp_ev hnq3
      refine ⟨⟨(p, d), (mem_proposals_iff S₂ p d).2 ⟨q, hnq2, hd⟩, rfl⟩, ?_⟩
      intro f hf2
      exact hno3 f (hi.sub hf2)
    · rintro ⟨⟨⟨p, d⟩, hpd, rfl⟩, hno2⟩
      have he_ok : StepOk (n + 1) (fullSegment (p, d)) := by
        apply hfree2_ok
        simp only [free₂, Finset.mem_filter, Finset.mem_image]
        exact ⟨⟨(p, d), hpd, rfl⟩, hno2⟩
      have he_full : IsFull (fullSegment (p, d)) := stepOk_isFull he_ok
      rw [mem_proposals_iff] at hpd
      rcases hpd with ⟨q, hnq2, hd⟩
      have hnq3 : neighbors S₃ p = {q} := by
        by_contra hne3
        rcases hi.diff_exp p q hnq2 hne3 d hd with ⟨f, hf2, hcl⟩
        have := hno2 f hf2
        rw [hcl] at this; exact Bool.noConfusion this
      refine ⟨⟨(p, d), (mem_proposals_iff S₃ p d).2 ⟨q, hnq3, hd⟩, rfl⟩, ?_⟩
      intro f hf3
      by_cases hf2 : f ∈ S₂
      · exact hno2 f hf2
      · rcases hi.half3 f hf3 hf2 with ⟨hh, ⟨g, hg2, hin_g⟩, _⟩
        by_contra hcl_ne
        have hcl : clashes (fullSegment (p, d)) f = true := by
          cases hc : clashes (fullSegment (p, d)) f <;> simp_all
        rw [clashes_full_half_iff he_full hh] at hcl
        have hcl_g := full_same_odd_interior_clashes (isHalf_oddEnd_spec hh).2
          he_full (hi.full2 g hg2) hcl hin_g
        have := hno2 g hg2
        rw [hcl_g] at this; exact Bool.noConfusion this
  have hfull3_eq : full₃ = free₂ := by
    simp only [full₃, hfree3_eq]; exact hfull2_eq
  -- Analyze half candidates in added true S₃
  let half_cands := ((proposals S₃).filter fun (p, d) =>
      let tip := extend p d 1
      d.1 ≠ 0 ∧ d.2 ≠ 0 ∧ fullSegment (p, d) ∉ full₃ ∧
        ∀ f ∈ S₃ ∪ full₃, shortFits p tip f = true).image fun (p, d) =>
          segment p (extend p d 1)
  have hhalf_isHalf : ∀ h ∈ half_cands, IsHalf h ∧
      (∃ f ∈ S₂, inInterior (oddEnd h) f = true) ∧
      (neighbors S₂ (evenEnd h)).Nonempty := by
    intro h hh_mem
    simp only [half_cands, Finset.mem_image, Finset.mem_filter] at hh_mem
    rcases hh_mem with ⟨⟨p, d⟩, ⟨hpd, hd1, hd2, hnotfull, hshort⟩, rfl⟩
    rw [mem_proposals_iff] at hpd
    rcases hpd with ⟨q, hnq3, hd⟩
    have hp_ev : IsEvenPt p := by
      by_contra hnot
      rcases h_odd_in p hnot ⟨q, by simp [hnq3]⟩ with ⟨f, hf2, hin⟩
      have := hshort f (Finset.mem_union_left _ (hi.sub hf2))
      rw [shortFits_false_of_inInterior hin] at this; exact Bool.noConfusion this
    have hnq2 := h_even_nbrs p q hp_ev hnq3
    have hseg_full : IsFull (segment p q) := by
      have hq : q ∈ neighbors S₂ p := by simp [hnq2]
      rw [mem_neighbors_iff] at hq
      rcases hq with ⟨e, he2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rw [segment_eq_self_of_isFull (hi.full2 e he2)]; exact hi.full2 e he2
      · rw [segment_symm_eq, segment_eq_self_of_isFull (hi.full2 e he2)]; exact hi.full2 e he2
    rcases branch_from_full hseg_full hd with ⟨hcase, hdir⟩
    have hd_pm : (d.1 = 1 ∨ d.1 = -1) ∧ (d.2 = 1 ∨ d.2 = -1) := by
      rcases hdir with ⟨h, _⟩ | ⟨h, _⟩ | h <;> first | exact absurd h hd1 | exact absurd h hd2 | exact h
    rcases halfSegment_isHalf hp_ev hd_pm with ⟨hh, hodd, heven⟩
    refine ⟨hh, ?_, ?_⟩
    · -- fullSegment (p, d) ∉ full₃ = free₂, so it clashes with some f ∈ S₂
      have hnotfree2 : fullSegment (p, d) ∉ free₂ := by rwa [← hfull3_eq]
      simp only [free₂, Finset.mem_filter, Finset.mem_image, not_and, not_forall] at hnotfree2
      rcases hnotfree2 ⟨(p, d), (mem_proposals_iff S₂ p d).2 ⟨q, hnq2, hd⟩, rfl⟩ with ⟨f, hf2, hcl_ne⟩
      have hcl : clashes (fullSegment (p, d)) f = true := by
        cases hc : clashes (fullSegment (p, d)) f <;> simp_all
      have hfull_pd : IsFull (fullSegment (p, d)) := by
        rcases hcase with ⟨_, ho, _⟩ | ⟨_, hdg, _⟩
        · exact Or.inl ho
        · exact Or.inr hdg
      rw [clashes_full_full_iff hfull_pd (hi.full2 f hf2)] at hcl
      rcases hcl with heqf | hcr
      · -- impossible: fullSegment (p, d) = f ∈ S₂ would mean q = extend p d 2, contradicting ortho vs diag
        exfalso
        have hdiag_f : IsDiag f := by
          rw [← heqf]
          rcases hcase with ⟨_, _, h0⟩ | ⟨_, hdg, _⟩
          · rcases h0 with h0 | h0 <;> [exact absurd h0 hd1; exact absurd h0 hd2]
          · exact hdg
        have hortho_pq : IsOrtho (segment p q) := by
          rcases hcase with ⟨_, _, h0⟩ | ⟨ho, _⟩
          · rcases h0 with h0 | h0 <;> [exact absurd h0 hd1; exact absurd h0 hd2]
          · exact ho
        have hq_mem : extend p d 2 ∈ neighbors S₂ p := by
          rw [mem_neighbors_iff]
          refine ⟨f, hf2, ?_⟩
          rw [← heqf]; unfold fullSegment
          rcases segment_mem_endpoints p (extend p d 2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h2, h1⟩
        rw [hnq2, Finset.mem_singleton] at hq_mem
        rw [← hq_mem] at hortho_pq
        have : segment p (extend p d 2) = f := heqf
        rw [this] at hortho_pq
        rcases hortho_pq with ⟨_, _, ⟨_, a⟩ | ⟨a, _⟩⟩ <;> rcases hdiag_f with ⟨_, _, b, c | c⟩ <;> omega
      · refine ⟨f, hf2, ?_⟩
        have hmid : oddEnd (segment p (extend p d 1)) =
            (((fullSegment (p, d)).1.1 + (fullSegment (p, d)).2.1) / 2,
             ((fullSegment (p, d)).1.2 + (fullSegment (p, d)).2.2) / 2) := by
          rw [hodd]
          unfold fullSegment extend
          rcases segment_mem_endpoints p (p.1 + 2 * d.1, p.2 + 2 * d.2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; ext <;> simp <;> omega
          · rw [h1, h2]; ext <;> simp <;> omega
        rw [hmid]
        exact inInterior_midpoint_of_crosses hfull_pd (hi.full2 f hf2) hcr
    · rw [heven]; exact ⟨q, by simp [hnq2]⟩
  -- No two distinct half candidates clash
  have hhalf_eq : withoutMutualClashes half_cands = half_cands := by
    apply Finset.filter_true_of_mem
    intro h1 hh1 h2 hh2 hne
    exact clashes_half_half_false (hhalf_isHalf h1 hh1).1 (hhalf_isHalf h2 hh2).1 hne.symm
  -- Rewrite pattern (n + 1)
  have hpat2 : pattern false (n + 1) = S₂ ∪ free₂ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change pattern false (m + 1) ∪ added false (pattern false (m + 1)) = pattern false (m + 1) ∪ free₂
    unfold added
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact congrArg (pattern false (m + 1) ∪ ·) hfull2_eq
  have hadded3 : added true S₃ = free₂ ∪ half_cands := by
    unfold added
    simp only [↓reduceIte]
    change full₃ ∪ withoutMutualClashes half_cands = free₂ ∪ half_cands
    rw [hfull3_eq, hhalf_eq]
  have hpat3 : pattern true (n + 1) = S₃ ∪ (free₂ ∪ half_cands) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change pattern true (m + 1) ∪ added true (pattern true (m + 1)) = pattern true (m + 1) ∪ (free₂ ∪ half_cands)
    exact congrArg (pattern true (m + 1) ∪ ·) hadded3
  -- When n + 1 is even, half_cands = ∅
  have hhalf_even_empty : (n + 1) % 2 = 0 → half_cands = ∅ := by
    intro heven
    rw [Finset.eq_empty_iff_forall_notMem]
    intro h hh_mem
    simp only [half_cands, Finset.mem_image, Finset.mem_filter] at hh_mem
    rcases hh_mem with ⟨⟨p, d⟩, ⟨hpd, hd1, hd2, _, hshort⟩, rfl⟩
    rw [mem_proposals_iff] at hpd
    rcases hpd with ⟨q, hnq3, hd⟩
    have hp_ev : IsEvenPt p := by
      by_contra hnot
      rcases h_odd_in p hnot ⟨q, by simp [hnq3]⟩ with ⟨f, hf2, hin⟩
      have := hshort f (Finset.mem_union_left _ (hi.sub hf2))
      rw [shortFits_false_of_inInterior hin] at this; exact Bool.noConfusion this
    have hnq2 := h_even_nbrs p q hp_ev hnq3
    have hseg_full : IsFull (segment p q) := by
      have hq : q ∈ neighbors S₂ p := by simp [hnq2]
      rw [mem_neighbors_iff] at hq
      rcases hq with ⟨e, he2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rw [segment_eq_self_of_isFull (hi.full2 e he2)]; exact hi.full2 e he2
      · rw [segment_symm_eq, segment_eq_self_of_isFull (hi.full2 e he2)]; exact hi.full2 e he2
    rcases branch_from_full hseg_full hd with ⟨hcase, _⟩
    have hortho_pq : IsOrtho (segment p q) := by
      rcases hcase with ⟨_, _, h0⟩ | ⟨ho, _⟩
      · rcases h0 with h0 | h0 <;> [exact absurd h0 hd1; exact absurd h0 hd2]
      · exact ho
    rcases hi.dead3 p q hp_ev hnq3 with hact | hdead3
    · -- ActiveEnd n p q requires IsDiag since n is odd, contradicting IsOrtho
      unfold ActiveEnd at hact
      have hn_odd : n % 4 = 1 ∨ n % 4 = 3 := by omega
      rcases hn_odd with hm | hm
      · simp only [hm, ite_true] at hact
        rcases hortho_pq with ⟨_, _, ⟨_, a⟩ | ⟨a, _⟩⟩ <;> rcases hact.1 with ⟨_, _, b, c | c⟩ <;> omega
      · simp only [hm, show ¬ (3 : ℕ) = 1 by decide, show ¬ (3 : ℕ) = 2 by decide,
                   ite_false, ite_true] at hact
        rcases hortho_pq with ⟨_, _, ⟨_, a⟩ | ⟨a, _⟩⟩ <;> rcases hact.1 with ⟨_, _, b, c | c⟩ <;> omega
    · rcases (hdead3 d hd).2 hd1 hd2 with ⟨f, hf3, hsf⟩
      have := hshort f (Finset.mem_union_left _ hf3)
      rw [hsf] at this; exact Bool.noConfusion this
  -- Now prove Inv (n + 1)
  have hinv_next : Inv (n + 1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- sub
      rw [hpat2, hpat3]
      intro e he
      rcases Finset.mem_union.1 he with he2 | hef
      · exact Finset.mem_union_left _ (hi.sub he2)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hef)
    · -- full2
      rw [hpat2]
      intro e he
      rcases Finset.mem_union.1 he with he2 | hef
      · exact hi.full2 e he2
      · exact stepOk_isFull (hfree2_ok e hef)
    · -- half3
      rw [hpat2, hpat3]
      intro h hh3 hh2
      simp only [Finset.mem_union, not_or] at hh3 hh2
      rcases hh3 with h_old3 | (h_f2 | h_hc)
      · rcases hi.half3 h h_old3 hh2.1 with ⟨hh, ⟨f, hf2, hin⟩, ⟨q, hq⟩⟩
        exact ⟨hh, ⟨f, Finset.mem_union_left _ hf2, hin⟩,
          ⟨q, neighbors_mono Finset.subset_union_left _ hq⟩⟩
      · exact absurd h_f2 hh2.2
      · rcases hhalf_isHalf h h_hc with ⟨hh, ⟨f, hf2, hin⟩, ⟨q, hq⟩⟩
        exact ⟨hh, ⟨f, Finset.mem_union_left _ hf2, hin⟩,
          ⟨q, neighbors_mono Finset.subset_union_left _ hq⟩⟩
    · -- dead2
      intro p q hnq
      rw [hpat2] at hnq
      have hq_mem : q ∈ neighbors (S₂ ∪ free₂) p := by simp [hnq]
      rw [mem_neighbors_iff] at hq_mem
      rcases hq_mem with ⟨e, he, hpe⟩
      rcases Finset.mem_union.1 he with heS | hef
      · -- p already had neighbor q in S₂; since neighbors (S₂ ∪ free₂) p = {q}, neighbors S₂ p = {q}
        have hnq_old : neighbors S₂ p = {q} := by
          have hsub : neighbors S₂ p ⊆ neighbors (S₂ ∪ free₂) p :=
            neighbors_mono Finset.subset_union_left p
          rw [hnq] at hsub
          refine Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨⟨q, ?_⟩, fun x hx =>
            Finset.mem_singleton.1 (hsub hx)⟩
          rw [mem_neighbors_iff]; exact ⟨e, heS, hpe⟩
        right
        intro d hd
        have hnotfree : fullSegment (p, d) ∉ free₂ := by
          intro hmem
          have hr_mem : extend p d 2 ∈ neighbors (S₂ ∪ free₂) p := by
            rw [mem_neighbors_iff]
            refine ⟨fullSegment (p, d), Finset.mem_union_right _ hmem, ?_⟩
            unfold fullSegment
            rcases segment_mem_endpoints p (extend p d 2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h2, h1⟩
          rw [hnq, Finset.mem_singleton] at hr_mem
          -- extend p d 2 = q means fullSegment (p, d) = segment p q = e ∈ S₂, contradicting clashes = false
          have heq_e : fullSegment (p, d) = e := by
            have hseg_e : segment p q = e := by
              have hfull_e := hi.full2 e heS
              have hcan : e.1.1 < e.2.1 ∨ (e.1.1 = e.2.1 ∧ e.1.2 ≤ e.2.2) := by
                rcases hfull_e with ⟨_, _, ⟨a, _⟩ | ⟨a, b⟩⟩ | ⟨_, _, a, _⟩ <;> omega
              rcases hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · unfold S_oeis_a194701.segment; simp [hcan]
              · rw [segment_symm_eq]; unfold S_oeis_a194701.segment; simp [hcan]
            unfold fullSegment; rw [hr_mem, hseg_e]
          simp only [free₂, Finset.mem_filter] at hmem
          have hcl := hmem.2 e heS
          rw [heq_e] at hcl
          unfold clashes at hcl; simp at hcl
        simp only [free₂, Finset.mem_filter, Finset.mem_image, not_and, not_forall] at hnotfree
        rcases hnotfree ⟨(p, d), (mem_proposals_iff S₂ p d).2 ⟨q, hnq_old, hd⟩, rfl⟩ with ⟨f, hfS, hcl_ne⟩
        refine ⟨f, by rw [hpat2]; exact Finset.mem_union_left _ hfS, ?_⟩
        cases hc : clashes (fullSegment (p, d)) f <;> simp_all
      · -- e ∈ free₂: e = fullSegment (p', d') for some (p', d') ∈ proposals S₂
        simp only [free₂, Finset.mem_filter, Finset.mem_image] at hef
        rcases hef with ⟨⟨⟨p', d'⟩, hpd', rfl⟩, hno⟩
        rw [mem_proposals_iff] at hpd'
        rcases hpd' with ⟨q', hnq', hd'⟩
        have hact' : ActiveEnd n p' q' := by
          rcases hi.dead2 p' q' hnq' with hact | hdead
          · exact hact
          · rcases hdead d' hd' with ⟨f, hfS, hcl⟩
            have := hno f hfS; rw [hcl] at this; exact Bool.noConfusion this
        -- p must be extend p' d' 2 (not p', because p' already has neighbor q' ≠ extend p' d' 2)
        have hp_eq : p = extend p' d' 2 ∧ q = p' := by
          have hpe_or : (p = p' ∧ q = extend p' d' 2) ∨ (p = extend p' d' 2 ∧ q = p') := by
            unfold fullSegment at hpe
            rcases segment_mem_endpoints p' (extend p' d' 2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rcases hpe with ⟨a, b⟩ | ⟨a, b⟩
              · left; exact ⟨a.symm.trans h1, b.symm.trans h2⟩
              · right; exact ⟨a.symm.trans h2, b.symm.trans h1⟩
            · rcases hpe with ⟨a, b⟩ | ⟨a, b⟩
              · right; exact ⟨a.symm.trans h1, b.symm.trans h2⟩
              · left; exact ⟨a.symm.trans h2, b.symm.trans h1⟩
          rcases hpe_or with ⟨rfl, rfl⟩ | hok
          · exfalso
            have hq'_in : q' ∈ neighbors (S₂ ∪ free₂) p :=
              neighbors_mono Finset.subset_union_left p (by simp [hnq'])
            rw [hnq, Finset.mem_singleton] at hq'_in
            -- q' = extend p d' 2 -> fullSegment (p, d') = segment p q' ∈ S₂, contradiction
            have hq'_mem : q' ∈ neighbors S₂ p := by simp [hnq']
            rw [mem_neighbors_iff] at hq'_mem
            rcases hq'_mem with ⟨f, hfS, hpf⟩
            have hseg_f : segment p q' = f := by
              have hcan : f.1.1 < f.2.1 ∨ (f.1.1 = f.2.1 ∧ f.1.2 ≤ f.2.2) := by
                rcases hi.full2 f hfS with ⟨_, _, ⟨a, _⟩ | ⟨a, b⟩⟩ | ⟨_, _, a, _⟩ <;> omega
              rcases hpf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · unfold S_oeis_a194701.segment; simp [hcan]
              · rw [segment_symm_eq]; unfold S_oeis_a194701.segment; simp [hcan]
            have heq_f : fullSegment (p, d') = f := by
              unfold fullSegment; rw [← hq'_in, hseg_f]
            have hcl := hno f hfS
            rw [heq_f] at hcl; unfold clashes at hcl; simp at hcl
          · exact hok
        left
        rw [hp_eq.1, hp_eq.2]
        exact (branch_activeEnd hact' hd').2
    · -- diff_exp
      intro p q hnq2 hne3 d hd
      rw [hpat2] at hnq2
      rw [hpat3] at hne3
      have hq_mem : q ∈ neighbors (S₂ ∪ free₂) p := by simp [hnq2]
      rw [mem_neighbors_iff] at hq_mem
      rcases hq_mem with ⟨e, he, hpe⟩
      rcases Finset.mem_union.1 he with heS | hef
      · -- p already had neighbor q in S₂, so no segment in free₂ is incident to p
        have hnq_old : neighbors S₂ p = {q} := by
          have hsub := neighbors_mono Finset.subset_union_left p (T := S₂ ∪ free₂)
          rw [hnq2] at hsub
          refine Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨⟨q, ?_⟩, fun x hx =>
            Finset.mem_singleton.1 (hsub hx)⟩
          rw [mem_neighbors_iff]; exact ⟨e, heS, hpe⟩
        have hnotfree : fullSegment (p, d) ∉ free₂ := by
          intro hmem
          have hr_mem : extend p d 2 ∈ neighbors (S₂ ∪ free₂) p := by
            rw [mem_neighbors_iff]
            refine ⟨fullSegment (p, d), Finset.mem_union_right _ hmem, ?_⟩
            unfold fullSegment
            rcases segment_mem_endpoints p (extend p d 2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h2, h1⟩
          rw [hnq2, Finset.mem_singleton] at hr_mem
          have hseg_e : segment p q = e := by
            have hcan : e.1.1 < e.2.1 ∨ (e.1.1 = e.2.1 ∧ e.1.2 ≤ e.2.2) := by
              rcases hi.full2 e heS with ⟨_, _, ⟨a, _⟩ | ⟨a, b⟩⟩ | ⟨_, _, a, _⟩ <;> omega
            rcases hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · unfold S_oeis_a194701.segment; simp [hcan]
            · rw [segment_symm_eq]; unfold S_oeis_a194701.segment; simp [hcan]
          have heq_e : fullSegment (p, d) = e := by unfold fullSegment; rw [hr_mem, hseg_e]
          simp only [free₂, Finset.mem_filter] at hmem
          have hcl := hmem.2 e heS; rw [heq_e] at hcl; unfold clashes at hcl; simp at hcl
        simp only [free₂, Finset.mem_filter, Finset.mem_image, not_and, not_forall] at hnotfree
        rcases hnotfree ⟨(p, d), (mem_proposals_iff S₂ p d).2 ⟨q, hnq_old, hd⟩, rfl⟩ with ⟨f, hfS, hcl_ne⟩
        refine ⟨f, by rw [hpat2]; exact Finset.mem_union_left _ hfS, ?_⟩
        cases hc : clashes (fullSegment (p, d)) f <;> simp_all
      · -- e ∈ free₂ -> p is a NEW endpoint (not in S₂), so p cannot be in S₃ or half_cands either!
        exfalso
        apply hne3
        have hp_ev : IsEvenPt p := by
          rcases hpe with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact (isFull_endpoints_even (stepOk_isFull (hfree2_ok e hef))).1
          · exact (isFull_endpoints_even (stepOk_isFull (hfree2_ok e hef))).2
        have hsub : neighbors (S₂ ∪ free₂) p ⊆ neighbors (S₃ ∪ (free₂ ∪ half_cands)) p := by
          apply neighbors_mono
          intro x hx
          rcases Finset.mem_union.1 hx with h1 | h2
          · exact Finset.mem_union_left _ (hi.sub h1)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ h2)
        -- If x ∈ neighbors (S₃ ∪ (free₂ ∪ half_cands)) p, then x = q
        apply Finset.Subset.antisymm
        · intro x hx
          rw [mem_neighbors_iff] at hx
          rcases hx with ⟨g, hg, hpg⟩
          have hg_in2 : g ∈ S₂ ∪ free₂ := by
            rcases Finset.mem_union.1 hg with hg3 | hg_add
            · by_cases hg2 : g ∈ S₂
              · exact Finset.mem_union_left _ hg2
              · exfalso
                -- g ∈ S₃ \ S₂ is half, so evenEnd g = p has a neighbor in S₂, contradicting p has only neighbor q via e ∈ free₂
                rcases hi.half3 g hg3 hg2 with ⟨hh, _, ⟨r, hr⟩⟩
                have hp_evg : p = evenEnd g := by
                  rcases isHalf_endpoints_eq_pair hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · rcases hpg with ⟨rfl, _⟩ | ⟨rfl, _⟩
                    · exact h1
                    · exfalso; rw [h2] at hp_ev; exact not_even_and_odd _ hp_ev (isHalf_oddEnd_spec hh).2
                  · rcases hpg with ⟨rfl, _⟩ | ⟨rfl, _⟩
                    · exfalso; rw [h1] at hp_ev; exact not_even_and_odd _ hp_ev (isHalf_oddEnd_spec hh).2
                    · exact h2
                rw [← hp_evg] at hr
                have hr_in : r ∈ neighbors (S₂ ∪ free₂) p :=
                  neighbors_mono Finset.subset_union_left p hr
                rw [hnq2, Finset.mem_singleton] at hr_in
                rw [hr_in] at hr
                rw [mem_neighbors_iff] at hr
                rcases hr with ⟨f, hf2, hpf⟩
                have he_eq_f : e = f := by
                  have hcan_e : e.1.1 < e.2.1 ∨ (e.1.1 = e.2.1 ∧ e.1.2 ≤ e.2.2) := by
                    rcases stepOk_isFull (hfree2_ok e hef) with ⟨_, _, ⟨a, _⟩ | ⟨a, b⟩⟩ | ⟨_, _, a, _⟩ <;> omega
                  have hcan_f : f.1.1 < f.2.1 ∨ (f.1.1 = f.2.1 ∧ f.1.2 ≤ f.2.2) := by
                    rcases hi.full2 f hf2 with ⟨_, _, ⟨a, _⟩ | ⟨a, b⟩⟩ | ⟨_, _, a, _⟩ <;> omega
                  have hse : segment p q = e := by
                    rcases hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · unfold S_oeis_a194701.segment; simp [hcan_e]
                    · rw [segment_symm_eq]; unfold S_oeis_a194701.segment; simp [hcan_e]
                  have hsf : segment p q = f := by
                    rcases hpf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · unfold S_oeis_a194701.segment; simp [hcan_f]
                    · rw [segment_symm_eq]; unfold S_oeis_a194701.segment; simp [hcan_f]
                  exact hse.symm.trans hsf
                simp only [free₂, Finset.mem_filter] at hef
                have hcl := hef.2 f hf2; rw [he_eq_f] at hcl; unfold clashes at hcl; simp at hcl
            · rcases Finset.mem_union.1 hg_add with hg_f2 | hg_hc
              · exact Finset.mem_union_right _ hg_f2
              · exfalso
                rcases hhalf_isHalf g hg_hc with ⟨hh, _, ⟨r, hr⟩⟩
                have hp_evg : p = evenEnd g := by
                  rcases isHalf_endpoints_eq_pair hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · rcases hpg with ⟨rfl, _⟩ | ⟨rfl, _⟩
                    · exact h1
                    · exfalso; rw [h2] at hp_ev; exact not_even_and_odd _ hp_ev (isHalf_oddEnd_spec hh).2
                  · rcases hpg with ⟨rfl, _⟩ | ⟨rfl, _⟩
                    · exfalso; rw [h1] at hp_ev; exact not_even_and_odd _ hp_ev (isHalf_oddEnd_spec hh).2
                    · exact h2
                rw [← hp_evg] at hr
                have hr_in : r ∈ neighbors (S₂ ∪ free₂) p :=
                  neighbors_mono Finset.subset_union_left p hr
                rw [hnq2, Finset.mem_singleton] at hr_in
                rw [hr_in] at hr
                rw [mem_neighbors_iff] at hr
                rcases hr with ⟨f, hf2, hpf⟩
                have he_eq_f : e = f := by
                  have hcan_e : e.1.1 < e.2.1 ∨ (e.1.1 = e.2.1 ∧ e.1.2 ≤ e.2.2) := by
                    rcases stepOk_isFull (hfree2_ok e hef) with ⟨_, _, ⟨a, _⟩ | ⟨a, b⟩⟩ | ⟨_, _, a, _⟩ <;> omega
                  have hcan_f : f.1.1 < f.2.1 ∨ (f.1.1 = f.2.1 ∧ f.1.2 ≤ f.2.2) := by
                    rcases hi.full2 f hf2 with ⟨_, _, ⟨a, _⟩ | ⟨a, b⟩⟩ | ⟨_, _, a, _⟩ <;> omega
                  have hse : segment p q = e := by
                    rcases hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · unfold S_oeis_a194701.segment; simp [hcan_e]
                    · rw [segment_symm_eq]; unfold S_oeis_a194701.segment; simp [hcan_e]
                  have hsf : segment p q = f := by
                    rcases hpf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · unfold S_oeis_a194701.segment; simp [hcan_f]
                    · rw [segment_symm_eq]; unfold S_oeis_a194701.segment; simp [hcan_f]
                  exact hse.symm.trans hsf
                simp only [free₂, Finset.mem_filter] at hef
                have hcl := hef.2 f hf2; rw [he_eq_f] at hcl; unfold clashes at hcl; simp at hcl
          have hx_in : x ∈ neighbors (S₂ ∪ free₂) p := by
            rw [mem_neighbors_iff]; exact ⟨g, hg_in2, hpg⟩
          rwa [hnq2] at hx_in
        · rwa [← hnq2]
    · -- dead3
      intro p q hp_ev hnq3
      rw [hpat3] at hnq3
      have hq_mem : q ∈ neighbors (S₃ ∪ (free₂ ∪ half_cands)) p := by simp [hnq3]
      rw [mem_neighbors_iff] at hq_mem
      rcases hq_mem with ⟨e, he, hpe⟩
      rcases Finset.mem_union.1 he with heS3 | he_add
      · -- p already had neighbor q in S₃
        have hnq3_old : neighbors S₃ p = {q} := by
          have hsub := neighbors_mono Finset.subset_union_left p (T := S₃ ∪ (free₂ ∪ half_cands))
          rw [hnq3] at hsub
          refine Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨⟨q, ?_⟩, fun x hx =>
            Finset.mem_singleton.1 (hsub hx)⟩
          rw [mem_neighbors_iff]; exact ⟨e, heS3, hpe⟩
        have hnq2_old := h_even_nbrs p q hp_ev hnq3_old
        right
        intro d hd
        have hnotfree2 : fullSegment (p, d) ∉ free₂ := by
          intro hmem
          have hr_mem : extend p d 2 ∈ neighbors (S₃ ∪ (free₂ ∪ half_cands)) p := by
            rw [mem_neighbors_iff]
            refine ⟨fullSegment (p, d), Finset.mem_union_right _ (Finset.mem_union_left _ hmem), ?_⟩
            unfold fullSegment
            rcases segment_mem_endpoints p (extend p d 2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h2, h1⟩
          rw [hnq3, Finset.mem_singleton] at hr_mem
          have hq_in2 : q ∈ neighbors S₂ p := by simp [hnq2_old]
          rw [mem_neighbors_iff] at hq_in2
          rcases hq_in2 with ⟨f, hf2, hpf⟩
          have hseg_f : segment p q = f := by
            have hcan : f.1.1 < f.2.1 ∨ (f.1.1 = f.2.1 ∧ f.1.2 ≤ f.2.2) := by
              rcases hi.full2 f hf2 with ⟨_, _, ⟨a, _⟩ | ⟨a, b⟩⟩ | ⟨_, _, a, _⟩ <;> omega
            rcases hpf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · unfold S_oeis_a194701.segment; simp [hcan]
            · rw [segment_symm_eq]; unfold S_oeis_a194701.segment; simp [hcan]
          have heq_f : fullSegment (p, d) = f := by unfold fullSegment; rw [hr_mem, hseg_f]
          simp only [free₂, Finset.mem_filter] at hmem
          have hcl := hmem.2 f hf2; rw [heq_f] at hcl; unfold clashes at hcl; simp at hcl
        constructor
        · simp only [free₂, Finset.mem_filter, Finset.mem_image, not_and, not_forall] at hnotfree2
          rcases hnotfree2 ⟨(p, d), (mem_proposals_iff S₂ p d).2 ⟨q, hnq2_old, hd⟩, rfl⟩ with ⟨f, hf2, hcl_ne⟩
          refine ⟨f, by rw [hpat2]; exact Finset.mem_union_left _ hf2, ?_⟩
          cases hc : clashes (fullSegment (p, d)) f <;> simp_all
        · intro hd1 hd2
          have hnot_hc : segment p (extend p d 1) ∉ half_cands := by
            intro hmem
            have hr_mem : extend p d 1 ∈ neighbors (S₃ ∪ (free₂ ∪ half_cands)) p := by
              rw [mem_neighbors_iff]
              refine ⟨segment p (extend p d 1), Finset.mem_union_right _ (Finset.mem_union_right _ hmem), ?_⟩
              rcases segment_mem_endpoints p (extend p d 1) with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨h1, h2⟩
              · exact Or.inr ⟨h2, h1⟩
            rw [hnq3, Finset.mem_singleton] at hr_mem
            -- extend p d 1 is odd, whereas q ∈ neighbors S₂ p is even!
            have hq_ev : IsEvenPt q := by
              have hq_in2 : q ∈ neighbors S₂ p := by simp [hnq2_old]
              rw [mem_neighbors_iff] at hq_in2
              rcases hq_in2 with ⟨f, hf2, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
              · exact (isFull_endpoints_even (hi.full2 f hf2)).2
              · exact (isFull_endpoints_even (hi.full2 f hf2)).1
            have htip_odd : IsOddPt (extend p d 1) := by
              have hq_in2 : q ∈ neighbors S₂ p := by simp [hnq2_old]
              rw [mem_neighbors_iff] at hq_in2
              rcases hq_in2 with ⟨f, hf2, hpf⟩
              have hfull_pq : IsFull (segment p q) := by
                rcases hpf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rw [segment_eq_self_of_isFull (hi.full2 f hf2)]; exact hi.full2 f hf2
                · rw [segment_symm_eq, segment_eq_self_of_isFull (hi.full2 f hf2)]; exact hi.full2 f hf2
              rcases branch_from_full hfull_pq hd with ⟨_, hdir⟩
              have hd_pm : (d.1 = 1 ∨ d.1 = -1) ∧ (d.2 = 1 ∨ d.2 = -1) := by
                rcases hdir with ⟨h, _⟩ | ⟨h, _⟩ | h <;> first | exact absurd h hd1 | exact absurd h hd2 | exact h
              rw [isEvenPt_iff_mod] at hp_ev
              unfold extend; exact ⟨by omega, by omega⟩
            rw [hr_mem] at htip_odd
            exact not_even_and_odd q hq_ev htip_odd
          -- Since segment p (extend p d 1) ∉ half_cands, some f ∈ S₃ ∪ full₃ has shortFits = false
          have hnot_filt : ¬ (∀ f ∈ S₃ ∪ full₃, shortFits p (extend p d 1) f = true) := by
            intro hall
            apply hnot_hc
            simp only [half_cands, Finset.mem_image, Finset.mem_filter]
            refine ⟨(p, d), ⟨(mem_proposals_iff S₃ p d).2 ⟨q, hnq3_old, hd⟩,
              hd1, hd2, by rw [hfull3_eq]; exact hnotfree2, hall⟩, rfl⟩
          push Not at hnot_filt
          rcases hnot_filt with ⟨f, hf, hsf⟩
          refine ⟨f, ?_, ?_⟩
          · rw [hpat3]
            rcases Finset.mem_union.1 hf with h1 | h2
            · exact Finset.mem_union_left _ h1
            · rw [hfull3_eq] at h2
              exact Finset.mem_union_right _ (Finset.mem_union_left _ h2)
          · cases hs : shortFits p (extend p d 1) f <;> simp_all
      · rcases Finset.mem_union.1 he_add with hef2 | he_hc
        · -- e ∈ free₂ -> p is a new active endpoint (same argument as dead2!)
          simp only [free₂, Finset.mem_filter, Finset.mem_image] at hef2
          rcases hef2 with ⟨⟨⟨p', d'⟩, hpd', rfl⟩, hno⟩
          rw [mem_proposals_iff] at hpd'
          rcases hpd' with ⟨q', hnq', hd'⟩
          have hact' : ActiveEnd n p' q' := by
            rcases hi.dead2 p' q' hnq' with hact | hdead
            · exact hact
            · rcases hdead d' hd' with ⟨f, hfS, hcl⟩
              have := hno f hfS; rw [hcl] at this; exact Bool.noConfusion this
          have hp_eq : p = extend p' d' 2 ∧ q = p' := by
            have hpe_or : (p = p' ∧ q = extend p' d' 2) ∨ (p = extend p' d' 2 ∧ q = p') := by
              unfold fullSegment at hpe
              rcases segment_mem_endpoints p' (extend p' d' 2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rcases hpe with ⟨a, b⟩ | ⟨a, b⟩
                · left; exact ⟨a.symm.trans h1, b.symm.trans h2⟩
                · right; exact ⟨a.symm.trans h2, b.symm.trans h1⟩
              · rcases hpe with ⟨a, b⟩ | ⟨a, b⟩
                · right; exact ⟨a.symm.trans h1, b.symm.trans h2⟩
                · left; exact ⟨a.symm.trans h2, b.symm.trans h1⟩
            rcases hpe_or with ⟨rfl, rfl⟩ | hok
            · exfalso
              have hq'_in : q' ∈ neighbors (S₃ ∪ (free₂ ∪ half_cands)) p :=
                neighbors_mono (Finset.Subset.trans hi.sub Finset.subset_union_left) p (by rw [hnq']; simp)
              rw [hnq3, Finset.mem_singleton] at hq'_in
              have hq'_mem : q' ∈ neighbors S₂ p := by simp [hnq']
              rw [mem_neighbors_iff] at hq'_mem
              rcases hq'_mem with ⟨f, hfS, hpf⟩
              have hseg_f : segment p q' = f := by
                have hcan : f.1.1 < f.2.1 ∨ (f.1.1 = f.2.1 ∧ f.1.2 ≤ f.2.2) := by
                  rcases hi.full2 f hfS with ⟨_, _, ⟨a, _⟩ | ⟨a, b⟩⟩ | ⟨_, _, a, _⟩ <;> omega
                rcases hpf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · unfold S_oeis_a194701.segment; simp [hcan]
                · rw [segment_symm_eq]; unfold S_oeis_a194701.segment; simp [hcan]
              have heq_f : fullSegment (p, d') = f := by unfold fullSegment; rw [← hq'_in, hseg_f]
              have hcl := hno f hfS; rw [heq_f] at hcl; unfold clashes at hcl; simp at hcl
            · exact hok
          left; rw [hp_eq.1, hp_eq.2]; exact (branch_activeEnd hact' hd').2
        · -- e ∈ half_cands: impossible since p is evenEnd e, which already has an even neighbor in S₂,
          -- whereas q is oddEnd e, contradicting neighbors = {q}!
          exfalso
          rcases hhalf_isHalf e he_hc with ⟨hh, _, ⟨r, hr⟩⟩
          have hp_evg : p = evenEnd e ∧ q = oddEnd e := by
            rcases isHalf_endpoints_eq_pair hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rcases hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨h1, h2⟩
              · exfalso; rw [h2] at hp_ev; exact not_even_and_odd _ hp_ev (isHalf_oddEnd_spec hh).2
            · rcases hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exfalso; rw [h1] at hp_ev; exact not_even_and_odd _ hp_ev (isHalf_oddEnd_spec hh).2
              · exact ⟨h2, h1⟩
          rw [← hp_evg.1] at hr
          have hr_in : r ∈ neighbors (S₃ ∪ (free₂ ∪ half_cands)) p :=
            neighbors_mono (Finset.Subset.trans hi.sub Finset.subset_union_left) p hr
          rw [hnq3, Finset.mem_singleton] at hr_in
          have hr_ev : IsEvenPt r := by
            rw [mem_neighbors_iff] at hr
            rcases hr with ⟨f, hf2, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
            · exact (isFull_endpoints_even (hi.full2 f hf2)).2
            · exact (isFull_endpoints_even (hi.full2 f hf2)).1
          rw [hr_in, hp_evg.2] at hr_ev
          exact not_even_and_odd _ hr_ev (isHalf_oddEnd_spec hh).2
  refine ⟨hfree3_eq, hfull2_eq, hfull3_eq, hfree2_ok, ?_, hinv_next⟩
  intro heven
  rw [hadded3, hhalf_even_empty heven, Finset.union_empty]

lemma inv_all (n : ℕ) (hn : 1 ≤ n) : Inv n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact inv_one
    | succ k => exact (step_analysis (by omega) (ih (by omega))).2.2.2.2.2

lemma free2_disjoint (n : ℕ) (hn : 1 ≤ n) :
    let S₂ := pattern false n
    let free₂ := ((proposals S₂).image fullSegment).filter fun e => ∀ f ∈ S₂, clashes e f = false
    Disjoint S₂ free₂ := by
  intro S₂ free₂
  rw [Finset.disjoint_left]
  intro e heS heF
  simp only [free₂, Finset.mem_filter] at heF
  have hcl := heF.2 e heS
  unfold clashes at hcl; simp at hcl

lemma free2_disjoint_S3 (n : ℕ) (hn : 1 ≤ n) :
    let S₂ := pattern false n
    let S₃ := pattern true n
    let free₂ := ((proposals S₂).image fullSegment).filter fun e => ∀ f ∈ S₂, clashes e f = false
    Disjoint S₃ free₂ := by
  intro S₂ S₃ free₂
  have hst := step_analysis hn (inv_all n hn)
  rw [Finset.disjoint_left]
  intro e heS3 heF2
  have heF3 : e ∈ ((proposals S₃).image fullSegment).filter fun e => ∀ f ∈ S₃, clashes e f = false := by
    rw [hst.1]; exact heF2
  simp only [Finset.mem_filter] at heF3
  have hcl := heF3.2 e heS3
  unfold clashes at hcl; simp at hcl

lemma count_false_succ (n : ℕ) (hn : 1 ≤ n) :
    count false (n + 1) =
      (((proposals (pattern false n)).image fullSegment).filter
        fun e => ∀ f ∈ pattern false n, clashes e f = false).card := by
  have hst := step_analysis hn (inv_all n hn)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  unfold count
  simp only [Nat.add_sub_cancel]
  change (pattern false (m + 2)).card - (pattern false (m + 1)).card = _
  have hpat : pattern false (m + 2) = pattern false (m + 1) ∪ freeOf (pattern false (m + 1)) := by
    change pattern false (m + 1) ∪ added false (pattern false (m + 1)) = _
    unfold added freeOf
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact congrArg (pattern false (m + 1) ∪ ·) hst.2.1
  rw [hpat]
  unfold freeOf
  rw [Finset.card_union_of_disjoint (free2_disjoint (m + 1) (by omega))]
  exact Nat.add_sub_cancel_left _ _

lemma count_true_even (k : ℕ) : count true (2 * k) = count false (2 * k) := by
  cases k with
  | zero => decide
  | succ m =>
    have hn : 1 ≤ 2 * m + 1 := by omega
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2]
    have hst := step_analysis hn (inv_all (2 * m + 1) hn)
    have hev : ((2 * m + 1) + 1) % 2 = 0 := by omega
    have hadd3 := hst.2.2.2.2.1 hev
    rw [count_false_succ (2 * m + 1) hn]
    unfold count
    simp only [Nat.add_sub_cancel]
    have hpat3 : pattern true ((2 * m + 1) + 1) = pattern true (2 * m + 1) ∪ freeOf (pattern false (2 * m + 1)) := by
      change pattern true (2 * m + 1) ∪ added true (pattern true (2 * m + 1)) = _
      unfold freeOf
      exact congrArg (pattern true (2 * m + 1) ∪ ·) hadd3
    rw [hpat3]
    unfold freeOf
    rw [Finset.card_union_of_disjoint (free2_disjoint_S3 (2 * m + 1) hn)]
    exact Nat.add_sub_cancel_left _ _

/-! 4. Rightmost frontier equals 1D Rule 90 -/

def stepFront (S : Finset ℤ) : Finset ℤ :=
  symmDiff (S.image (· - 2)) (S.image (· + 2))

def front : ℕ → Finset ℤ
  | 0 => {2}
  | k + 1 => stepFront (front k)

lemma mem_stepFront_iff (S : Finset ℤ) (x : ℤ) :
    x ∈ stepFront S ↔ Xor (x + 2 ∈ S) (x - 2 ∈ S) := by
  unfold stepFront
  rw [Finset.mem_symmDiff]
  have h1 : x ∈ S.image (· - 2) ↔ x + 2 ∈ S := by
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, h⟩; convert hy using 1; omega
    · intro h; exact ⟨x + 2, h, by omega⟩
  have h2 : x ∈ S.image (· + 2) ↔ x - 2 ∈ S := by
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, h⟩; convert hy using 1; omega
    · intro h; exact ⟨x - 2, h, by omega⟩
  rw [h1, h2]
  rfl

lemma xor_cancel (a b c : Prop) : Xor (Xor a b) (Xor b c) ↔ Xor a c := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [Xor, Xor, ha, hb, hc]

lemma mem_stepFront_iterate_pow_two (m : ℕ) (S : Finset ℤ) (x : ℤ) :
    x ∈ stepFront^[2 ^ m] S ↔ Xor (x + 2 ^ (m + 1) ∈ S) (x - 2 ^ (m + 1) ∈ S) := by
  induction m generalizing S x with
  | zero =>
    simpa using mem_stepFront_iff S x
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    rw [hpow, Function.iterate_add_apply, ih, ih, ih]
    have h1 : x + 2 ^ (m + 1) + 2 ^ (m + 1) = x + 2 ^ (m + 2) := by ring
    have h2 : x + 2 ^ (m + 1) - 2 ^ (m + 1) = x := by ring
    have h3 : x - 2 ^ (m + 1) + 2 ^ (m + 1) = x := by ring
    have h4 : x - 2 ^ (m + 1) - 2 ^ (m + 1) = x - 2 ^ (m + 2) := by ring
    rw [h1, h2, h3, h4]
    exact xor_cancel _ _ _

lemma stepFront_iterate_pow_two_eq (m : ℕ) (S : Finset ℤ) :
    stepFront^[2 ^ m] S = symmDiff (S.image (· - 2 ^ (m + 1))) (S.image (· + 2 ^ (m + 1))) := by
  ext x
  rw [mem_stepFront_iterate_pow_two, Finset.mem_symmDiff]
  have h1 : x ∈ S.image (· - 2 ^ (m + 1)) ↔ x + 2 ^ (m + 1) ∈ S := by
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, h⟩; convert hy using 1; omega
    · intro h; exact ⟨x + 2 ^ (m + 1), h, by omega⟩
  have h2 : x ∈ S.image (· + 2 ^ (m + 1)) ↔ x - 2 ^ (m + 1) ∈ S := by
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, h⟩; convert hy using 1; omega
    · intro h; exact ⟨x - 2 ^ (m + 1), h, by omega⟩
  rw [h1, h2]; rfl

lemma front_eq_iterate (k : ℕ) : front k = stepFront^[k] {2} := by
  induction k with
  | zero => rfl
  | succ k ih => rw [front, ih, Function.iterate_succ_apply']

lemma front_pow_two_sub_one (m : ℕ) :
    (front (2 ^ m - 1)).card = 2 ^ m ∧
    ∀ y ∈ front (2 ^ m - 1), 2 - 2 * ((2 ^ m : ℤ) - 1) ≤ y ∧ y ≤ 2 + 2 * ((2 ^ m : ℤ) - 1) := by
  induction m with
  | zero =>
    simp [front]
  | succ m ih =>
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hidx : 2 ^ (m + 1) - 1 = 2 ^ m + (2 ^ m - 1) := by
      have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega
    have hstep : front (2 ^ (m + 1) - 1) =
        symmDiff ((front (2 ^ m - 1)).image (· - 2 ^ (m + 1)))
                 ((front (2 ^ m - 1)).image (· + 2 ^ (m + 1))) := by
      rw [front_eq_iterate, hidx, Function.iterate_add_apply, ← front_eq_iterate,
          stepFront_iterate_pow_two_eq]
    have hdisj : Disjoint ((front (2 ^ m - 1)).image (· - 2 ^ (m + 1)))
                          ((front (2 ^ m - 1)).image (· + 2 ^ (m + 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨y1, hy1, rfl⟩
      rcases hx2 with ⟨y2, hy2, hEq⟩
      have hb1 := ih.2 y1 hy1
      have hb2 := ih.2 y2 hy2
      have hpow : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by ring
      omega
    have hinj1 : Function.Injective (fun y : ℤ => y - 2 ^ (m + 1)) := fun a b h => by linarith
    have hinj2 : Function.Injective (fun y : ℤ => y + 2 ^ (m + 1)) := fun a b h => by linarith
    have hsd : symmDiff ((front (2 ^ m - 1)).image (· - 2 ^ (m + 1)))
                        ((front (2 ^ m - 1)).image (· + 2 ^ (m + 1))) =
        (front (2 ^ m - 1)).image (· - 2 ^ (m + 1)) ∪
        (front (2 ^ m - 1)).image (· + 2 ^ (m + 1)) := by
      ext x
      rw [Finset.mem_symmDiff, Finset.mem_union]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl ⟨h, Finset.disjoint_left.1 hdisj h⟩
        · exact Or.inr ⟨h, Finset.disjoint_right.1 hdisj h⟩
    constructor
    · rw [hstep, hsd, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ hinj1,
          Finset.card_image_of_injective _ hinj2, ih.1]
      ring
    · intro y hy
      rw [hstep, Finset.mem_symmDiff] at hy
      have hpow : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by ring
      rcases hy with ⟨h1, _⟩ | ⟨h2, _⟩
      · simp only [Finset.mem_image] at h1
        rcases h1 with ⟨z, hz, rfl⟩
        have hb := ih.2 z hz
        omega
      · simp only [Finset.mem_image] at h2
        rcases h2 with ⟨z, hz, rfl⟩
        have hb := ih.2 z hz
        omega

lemma pattern_false_x_le (n : ℕ) (hn : 1 ≤ n) :
    ∀ e ∈ pattern false n, e.1.1 ≤ 2 * (n : ℤ) ∧ e.2.1 ≤ 2 * (n : ℤ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have h1 : pattern false 1 = {((0, 0), (2, 2))} := by decide
      intro e he; rw [h1, Finset.mem_singleton] at he; subst he; dsimp; omega
    | succ k =>
      have hst := step_analysis (by omega : 1 ≤ k + 1) (inv_all (k + 1) (by omega))
      have hpat : pattern false (k + 2) = pattern false (k + 1) ∪ freeOf (pattern false (k + 1)) := by
        change pattern false (k + 1) ∪ added false (pattern false (k + 1)) = _
        unfold added freeOf
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact congrArg (pattern false (k + 1) ∪ ·) hst.2.1
      intro e he
      rw [hpat] at he
      rcases Finset.mem_union.1 he with he_old | he_new
      · have hb := ih (by omega) e he_old
        omega
      · simp only [freeOf, Finset.mem_filter, Finset.mem_image] at he_new
        rcases he_new with ⟨⟨⟨p, d⟩, hpd, rfl⟩, _⟩
        rw [mem_proposals_iff] at hpd
        rcases hpd with ⟨q, hnq, hd⟩
        have hp_le : p.1 ≤ 2 * ((k + 1 : ℕ) : ℤ) := by
          have hq : q ∈ neighbors (pattern false (k + 1)) p := by simp [hnq]
          rw [mem_neighbors_iff] at hq
          rcases hq with ⟨f, hf, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
          · exact (ih (by omega) f hf).1
          · exact (ih (by omega) f hf).2
        have hd_le : d.1 ≤ 1 := by
          unfold branchDirections at hd
          split_ifs at hd <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          · rcases hd with rfl | rfl <;> simp
          · rcases hd with rfl | rfl <;> exact int_sign_le_one _
          · rcases hd with rfl | rfl
            · exact int_sign_le_one _
            · simp
        unfold fullSegment extend
        rcases segment_mem_endpoints p (p.1 + 2 * d.1, p.2 + 2 * d.2) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rw [h1, h2] <;> omega

set_option maxHeartbeats 800000 in
lemma frontier_inv (k : ℕ) :
    (∀ y : ℤ, (∃ e ∈ pattern false (2 * k + 2), e.1 = (4 * (k : ℤ) + 4, y) ∨ e.2 = (4 * (k : ℤ) + 4, y)) ↔
      y ∈ front k) ∧
    (∀ y ∈ front k, neighbors (pattern false (2 * k + 2)) (4 * (k : ℤ) + 4, y) = {(4 * (k : ℤ) + 2, y)}) := by
  induction k with
  | zero =>
    have h2 : pattern false 2 =
        {((0, 0), (2, 2)), ((-2, 0), (0, 0)), ((0, -2), (0, 0)),
         ((2, 2), (4, 2)), ((2, 2), (2, 4))} := by decide
    constructor
    · intro y
      simp only [front, Finset.mem_singleton, h2, Finset.mem_insert, Finset.mem_singleton,
                 Nat.cast_zero, mul_zero, zero_add]
      constructor
      · rintro ⟨e, rfl | rfl | rfl | rfl | rfl, h | h⟩ <;> simp [Prod.ext_iff] at h <;> omega
      · rintro rfl; exact ⟨((2, 2), (4, 2)), by simp, Or.inr rfl⟩
    · intro y hy
      simp only [front, Finset.mem_singleton] at hy; subst hy
      simp only [Nat.cast_zero, mul_zero, zero_add]
      rw [h2]; decide
  | succ k ih =>
    -- Step 1: 2k + 2 -> 2k + 3 (from x = 4k + 4 to x = 4k + 6)
    have hn1 : 1 ≤ 2 * k + 2 := by omega
    have hst1 := step_analysis hn1 (inv_all (2 * k + 2) hn1)
    let S₁ := pattern false (2 * k + 2)
    let free₁ := ((proposals S₁).image fullSegment).filter fun e => ∀ f ∈ S₁, clashes e f = false
    have hpat1 : pattern false (2 * k + 3) = S₁ ∪ free₁ := by
      change pattern false ((2 * k + 1) + 2) = _
      unfold pattern added
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact congrArg (S₁ ∪ ·) hst1.2.1
    have hbox1 : ∀ e ∈ S₁, e.1.1 ≤ 4 * (k : ℤ) + 4 ∧ e.2.1 ≤ 4 * (k : ℤ) + 4 := by
      intro e he; have := pattern_false_x_le (2 * k + 2) hn1 e he; omega
    -- Every y ∈ front k spawns ((4k+4, y), (4k+6, y+2)) and ((4k+4, y), (4k+6, y-2)) in free₁
    have hdiag_in : ∀ y ∈ front k, ∀ s : ℤ, (s = 1 ∨ s = -1) →
        ((4 * (k : ℤ) + 4, y), (4 * (k : ℤ) + 6, y + 2 * s)) ∈ free₁ := by
      intro y hy s hs
      have hseg_eq : fullSegment ((4 * (k : ℤ) + 4, y), (1, s)) =
          ((4 * (k : ℤ) + 4, y), (4 * (k : ℤ) + 6, y + 2 * s)) := by
        unfold fullSegment extend S_oeis_a194701.segment
        dsimp only
        split_ifs <;> [ (ext <;> simp <;> omega); omega ]
      rw [← hseg_eq]
      simp only [free₁, Finset.mem_filter, Finset.mem_image]
      refine ⟨⟨((4 * (k : ℤ) + 4, y), (1, s)), ?_, rfl⟩, ?_⟩
      · rw [mem_proposals_iff]
        refine ⟨(4 * (k : ℤ) + 2, y), ih.2 y hy, ?_⟩
        have hx : Int.sign ((4 * (k : ℤ) + 4) - (4 * (k : ℤ) + 2)) = 1 := by
          rw [show (4 * (k : ℤ) + 4) - (4 * (k : ℤ) + 2) = 2 by omega]; rfl
        have hy' : Int.sign (y - y) = 0 := by simp
        rw [hx, hy']
        unfold branchDirections
        rcases hs with rfl | rfl <;> simp
      · intro f hf
        rw [hseg_eq]
        have hfb := hbox1 f hf
        have hff := (inv_all (2 * k + 2) hn1).full2 f hf
        have he_full : IsFull ((4 * (k : ℤ) + 4, y), (4 * (k : ℤ) + 6, y + 2 * s)) := by
          have hy_ev : 2 ∣ y := by
            have hq : (4 * (k : ℤ) + 2, y) ∈ neighbors S₁ (4 * (k : ℤ) + 4, y) := by
              rw [show S₁ = pattern false (2 * k + 2) from rfl, ih.2 y hy]
              exact Finset.mem_singleton_self _
            rw [mem_neighbors_iff] at hq
            rcases hq with ⟨g, hg, ⟨h1, _⟩ | ⟨h2, _⟩⟩
            · have := (isFull_endpoints_even ((inv_all (2 * k + 2) hn1).full2 g hg)).1
              rw [h1] at this; exact this.2
            · have := (isFull_endpoints_even ((inv_all (2 * k + 2) hn1).full2 g hg)).2
              rw [h2] at this; exact this.2
          right
          refine ⟨⟨⟨2 * (k : ℤ) + 2, by ring⟩, hy_ev⟩, ⟨⟨2 * (k : ℤ) + 3, by ring⟩, ?_⟩, by dsimp; omega, ?_⟩
          · rcases hy_ev with ⟨c, rfl⟩; refine ⟨c + s, by ring⟩
          · rcases hs with rfl | rfl <;> (dsimp; omega)
        by_contra hcl_ne
        have hcl : clashes ((4 * (k : ℤ) + 4, y), (4 * (k : ℤ) + 6, y + 2 * s)) f = true := by
          cases hc : clashes ((4 * (k : ℤ) + 4, y), (4 * (k : ℤ) + 6, y + 2 * s)) f
          · exact absurd hc hcl_ne
          · rfl
        rw [clashes_full_full_iff he_full hff] at hcl
        rcases hcl with hEq | hcr
        · have : (4 * (k : ℤ) + 6) = f.2.1 := congrArg (fun e : Segment => e.2.1) hEq
          omega
        · have := (crosses_full_full_spec he_full hff hcr).2.2.2.1
          simp at this; omega
    -- Characterize neighbors of (4k+6, z) in pattern false (2k+3)
    have hnbrs_mid : ∀ z : ℤ, ∀ q : Point,
        q ∈ neighbors (pattern false (2 * k + 3)) (4 * (k : ℤ) + 6, z) ↔
          (z - 2 ∈ front k ∧ q = (4 * (k : ℤ) + 4, z - 2)) ∨
          (z + 2 ∈ front k ∧ q = (4 * (k : ℤ) + 4, z + 2)) := by
      intro z q
      rw [mem_neighbors_iff, hpat1]
      constructor
      · rintro ⟨e, he, hpe⟩
        rcases Finset.mem_union.1 he with he1 | hef1
        · exfalso; have := hbox1 e he1
          rcases hpe with ⟨h1, _⟩ | ⟨h2, _⟩ <;> [rw [h1] at this; rw [h2] at this] <;> simp at this <;> omega
        · simp only [free₁, Finset.mem_filter, Finset.mem_image] at hef1
          rcases hef1 with ⟨⟨⟨p, d⟩, hpd, rfl⟩, _⟩
          rw [mem_proposals_iff] at hpd
          rcases hpd with ⟨r, hnr, hd⟩
          have hp_le : p.1 ≤ 4 * (k : ℤ) + 4 := by
            have hr : r ∈ neighbors S₁ p := by simp [hnr]
            rw [mem_neighbors_iff] at hr
            rcases hr with ⟨g, hg, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
            · exact (hbox1 g hg).1
            · exact (hbox1 g hg).2
          have hd_le : d.1 ≤ 1 := by
            unfold branchDirections at hd
            split_ifs at hd <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hd
            · rcases hd with rfl | rfl <;> simp
            · rcases hd with rfl | rfl <;> exact int_sign_le_one _
            · rcases hd with rfl | rfl
              · exact int_sign_le_one _
              · simp
          have hp_ext : (p = (4 * (k : ℤ) + 6, z) ∧ extend p d 2 = q) ∨
              (extend p d 2 = (4 * (k : ℤ) + 6, z) ∧ p = q) := by
            unfold fullSegment at hpe
            rcases segment_mem_endpoints p (extend p d 2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rcases hpe with ⟨a, b⟩ | ⟨a, b⟩
              · left; exact ⟨h1.symm.trans a, h2.symm.trans b⟩
              · right; exact ⟨h2.symm.trans a, h1.symm.trans b⟩
            · rcases hpe with ⟨a, b⟩ | ⟨a, b⟩
              · right; exact ⟨h1.symm.trans a, h2.symm.trans b⟩
              · left; exact ⟨h2.symm.trans a, h1.symm.trans b⟩
          rcases hp_ext with ⟨hp_eq, _⟩ | ⟨hext, rfl⟩
          · exfalso; rw [hp_eq] at hp_le; simp at hp_le
          · unfold extend at hext
            have hp1 : p.1 = 4 * (k : ℤ) + 4 := by
              have := congrArg Prod.fst hext; simp at this; omega
            have hd1 : d.1 = 1 := by
              have := congrArg Prod.fst hext; simp at this; omega
            have hp2_mem : p.2 ∈ front k := by
              rw [← ih.1]
              have hr : r ∈ neighbors S₁ p := by simp [hnr]
              rw [mem_neighbors_iff] at hr
              rcases hr with ⟨g, hg, ⟨h1, _⟩ | ⟨h2, _⟩⟩
              · refine ⟨g, hg, Or.inl ?_⟩; rw [h1]; ext <;> simp [hp1]
              · refine ⟨g, hg, Or.inr ?_⟩; rw [h2]; ext <;> simp [hp1]
            have hp_eq : p = (4 * (k : ℤ) + 4, p.2) := by ext <;> simp [hp1]
            have hr_eq : r = (4 * (k : ℤ) + 2, p.2) := by
              have h1 := ih.2 p.2 hp2_mem
              rw [← hp_eq, hnr] at h1
              exact Finset.singleton_injective h1
            rw [hp_eq, hr_eq] at hd
            have hx : Int.sign ((4 * (k : ℤ) + 4) - (4 * (k : ℤ) + 2)) = 1 := by
              rw [show (4 * (k : ℤ) + 4) - (4 * (k : ℤ) + 2) = 2 by omega]; rfl
            have hy' : Int.sign (p.2 - p.2) = 0 := by simp
            rw [hx, hy'] at hd
            unfold branchDirections at hd
            simp only [show ¬ (1 : ℤ) = 0 by decide, ↓reduceIte,
                       Finset.mem_insert, Finset.mem_singleton] at hd
            have hext2 := congrArg Prod.snd hext; simp at hext2
            rcases hd with rfl | rfl
            · left; simp at hext2
              have : p.2 = z - 2 := by omega
              rw [this] at hp2_mem hp_eq; exact ⟨hp2_mem, hp_eq⟩
            · right; simp at hext2
              have : p.2 = z + 2 := by omega
              rw [this] at hp2_mem hp_eq; exact ⟨hp2_mem, hp_eq⟩
      · rintro (⟨hmem, rfl⟩ | ⟨hmem, rfl⟩)
        · refine ⟨((4 * (k : ℤ) + 4, z - 2), (4 * (k : ℤ) + 6, z)), Finset.mem_union_right _ ?_, Or.inr ⟨rfl, rfl⟩⟩
          convert hdiag_in (z - 2) hmem 1 (Or.inl rfl) using 2; ext <;> simp <;> omega
        · refine ⟨((4 * (k : ℤ) + 4, z + 2), (4 * (k : ℤ) + 6, z)), Finset.mem_union_right _ ?_, Or.inr ⟨rfl, rfl⟩⟩
          convert hdiag_in (z + 2) hmem (-1) (Or.inr rfl) using 2; ext <;> simp <;> omega
    -- Step 2: 2k + 3 -> 2k + 4 (from x = 4k + 6 to x = 4k + 8)
    have hn2 : 1 ≤ 2 * k + 3 := by omega
    have hst2 := step_analysis hn2 (inv_all (2 * k + 3) hn2)
    let S₂ := pattern false (2 * k + 3)
    let free₂ := ((proposals S₂).image fullSegment).filter fun e => ∀ f ∈ S₂, clashes e f = false
    have hpat2 : pattern false (2 * (k + 1) + 2) = S₂ ∪ free₂ := by
      change pattern false ((2 * k + 2) + 2) = _
      unfold pattern added
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact congrArg (S₂ ∪ ·) hst2.2.1
    have hbox2 : ∀ e ∈ S₂, e.1.1 ≤ 4 * (k : ℤ) + 6 ∧ e.2.1 ≤ 4 * (k : ℤ) + 6 := by
      intro e he; have := pattern_false_x_le (2 * k + 3) hn2 e he; omega
    -- Every z ∈ front (k + 1) has unique neighbor (4k+4, z ∓ 2) in S₂, so spawns ((4k+6, z), (4k+8, z))
    have hhoriz_in : ∀ z ∈ front (k + 1),
        ((4 * (k : ℤ) + 6, z), (4 * (k : ℤ) + 8, z)) ∈ free₂ := by
      intro z hz
      rw [front, mem_stepFront_iff] at hz
      have hseg_eq : fullSegment ((4 * (k : ℤ) + 6, z), (1, 0)) =
          ((4 * (k : ℤ) + 6, z), (4 * (k : ℤ) + 8, z)) := by
        unfold fullSegment extend S_oeis_a194701.segment
        dsimp only
        split_ifs <;> [ (ext <;> simp <;> omega); omega ]
      rw [← hseg_eq]
      simp only [free₂, Finset.mem_filter, Finset.mem_image]
      refine ⟨⟨((4 * (k : ℤ) + 6, z), (1, 0)), ?_, rfl⟩, ?_⟩
      · rw [mem_proposals_iff]
        rcases hz with ⟨hplus, hnotminus⟩ | ⟨hminus, hnotplus⟩
        · refine ⟨(4 * (k : ℤ) + 4, z + 2), ?_, ?_⟩
          · ext q; rw [hnbrs_mid z q, Finset.mem_singleton]
            simp [hplus, hnotminus]
          · have hx : Int.sign ((4 * (k : ℤ) + 6) - (4 * (k : ℤ) + 4)) = 1 := by
              rw [show (4 * (k : ℤ) + 6) - (4 * (k : ℤ) + 4) = 2 by omega]; rfl
            have hy : Int.sign (z - (z + 2)) = -1 := by
              rw [show z - (z + 2) = -2 by omega]; rfl
            rw [hx, hy]; unfold branchDirections; simp
        · refine ⟨(4 * (k : ℤ) + 4, z - 2), ?_, ?_⟩
          · ext q; rw [hnbrs_mid z q, Finset.mem_singleton]
            simp [hminus, hnotplus]
          · have hx : Int.sign ((4 * (k : ℤ) + 6) - (4 * (k : ℤ) + 4)) = 1 := by
              rw [show (4 * (k : ℤ) + 6) - (4 * (k : ℤ) + 4) = 2 by omega]; rfl
            have hy : Int.sign (z - (z - 2)) = 1 := by
              rw [show z - (z - 2) = 2 by omega]; rfl
            rw [hx, hy]; unfold branchDirections; simp
      · intro f hf
        rw [hseg_eq]
        have hfb := hbox2 f hf
        have hff := (inv_all (2 * k + 3) hn2).full2 f hf
        have hz_ev : 2 ∣ z := by
          have hne : (neighbors S₂ (4 * (k : ℤ) + 6, z)).Nonempty := by
            rcases hz with ⟨hplus, _⟩ | ⟨hminus, _⟩
            · exact ⟨(4 * (k : ℤ) + 4, z + 2), (hnbrs_mid z _).2 (Or.inr ⟨hplus, rfl⟩)⟩
            · exact ⟨(4 * (k : ℤ) + 4, z - 2), (hnbrs_mid z _).2 (Or.inl ⟨hminus, rfl⟩)⟩
          rcases hne with ⟨r, hr⟩
          rw [mem_neighbors_iff] at hr
          rcases hr with ⟨g, hg, ⟨h1, _⟩ | ⟨h2, _⟩⟩
          · have := (isFull_endpoints_even ((inv_all (2 * k + 3) hn2).full2 g hg)).1
            rw [h1] at this; exact this.2
          · have := (isFull_endpoints_even ((inv_all (2 * k + 3) hn2).full2 g hg)).2
            rw [h2] at this; exact this.2
        have he_full : IsFull ((4 * (k : ℤ) + 6, z), (4 * (k : ℤ) + 8, z)) :=
          Or.inl ⟨⟨⟨2 * (k : ℤ) + 3, by ring⟩, hz_ev⟩, ⟨⟨2 * (k : ℤ) + 4, by ring⟩, hz_ev⟩,
            Or.inl ⟨by dsimp; omega, rfl⟩⟩
        by_contra hcl_ne
        have hcl : clashes ((4 * (k : ℤ) + 6, z), (4 * (k : ℤ) + 8, z)) f = true := by
          cases hc : clashes ((4 * (k : ℤ) + 6, z), (4 * (k : ℤ) + 8, z)) f
          · exact absurd hc hcl_ne
          · rfl
        rw [clashes_full_full_iff he_full hff] at hcl
        rcases hcl with hEq | hcr
        · have : (4 * (k : ℤ) + 8) = f.2.1 := congrArg (fun e : Segment => e.2.1) hEq
          omega
        · have := (crosses_full_full_spec he_full hff hcr).2.2.2.1
          simp at this; omega
    -- Any segment in pattern false (2(k+1)+2) touching (4(k+1)+4, z) must be ((4k+6, z), (4k+8, z)) with z ∈ front (k+1)
    have htouch : ∀ z : ℤ, ∀ e ∈ pattern false (2 * (k + 1) + 2),
        (e.1 = (4 * ((k + 1 : ℕ) : ℤ) + 4, z) ∨ e.2 = (4 * ((k + 1 : ℕ) : ℤ) + 4, z)) →
        z ∈ front (k + 1) ∧ e = ((4 * (k : ℤ) + 6, z), (4 * (k : ℤ) + 8, z)) := by
      intro z e he hpe
      rw [hpat2] at he
      rcases Finset.mem_union.1 he with he2 | hef2
      · exfalso; have := hbox2 e he2
        rcases hpe with h1 | h2 <;> [rw [h1] at this; rw [h2] at this] <;> simp at this <;> omega
      · simp only [free₂, Finset.mem_filter, Finset.mem_image] at hef2
        rcases hef2 with ⟨⟨⟨p, d⟩, hpd, rfl⟩, _⟩
        rw [mem_proposals_iff] at hpd
        rcases hpd with ⟨r, hnr, hd⟩
        have hp_le : p.1 ≤ 4 * (k : ℤ) + 6 := by
          have hr : r ∈ neighbors S₂ p := by simp [hnr]
          rw [mem_neighbors_iff] at hr
          rcases hr with ⟨g, hg, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
          · exact (hbox2 g hg).1
          · exact (hbox2 g hg).2
        have hd_le : d.1 ≤ 1 := by
          unfold branchDirections at hd
          split_ifs at hd <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          · rcases hd with rfl | rfl <;> simp
          · rcases hd with rfl | rfl <;> exact int_sign_le_one _
          · rcases hd with rfl | rfl
            · exact int_sign_le_one _
            · simp
        have hext_eq : extend p d 2 = (4 * ((k + 1 : ℕ) : ℤ) + 4, z) := by
          unfold fullSegment at hpe
          rcases segment_mem_endpoints p (extend p d 2) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases hpe with ha | ha
          · exfalso; rw [h1] at ha; have := congrArg Prod.fst ha; simp at this; omega
          · rwa [h2] at ha
          · rwa [h1] at ha
          · exfalso; rw [h2] at ha; have := congrArg Prod.fst ha; simp at this; omega
        unfold extend at hext_eq
        have hp1 : p.1 = 4 * (k : ℤ) + 6 := by
          have := congrArg Prod.fst hext_eq; simp at this; omega
        have hd1 : d.1 = 1 := by
          have := congrArg Prod.fst hext_eq; simp at this; omega
        have hp_eq : p = (4 * (k : ℤ) + 6, p.2) := by ext <;> simp [hp1]
        -- Since neighbors S₂ (4k+6, p.2) = {r}, by hnbrs_mid, p.2 ∈ front (k+1) and r = (4k+4, p.2 ± 2)
        have hr_in : r ∈ neighbors S₂ (4 * (k : ℤ) + 6, p.2) := by rw [← hp_eq]; simp [hnr]
        have hr_cases := (hnbrs_mid p.2 r).1 hr_in
        have hp2_mem : p.2 ∈ front (k + 1) := by
          rw [front, mem_stepFront_iff]
          rcases hr_cases with ⟨hminus, rfl⟩ | ⟨hplus, rfl⟩
          · right
            refine ⟨hminus, fun hplus => ?_⟩
            have h2 : (4 * (k : ℤ) + 4, p.2 + 2) ∈ neighbors S₂ p := by
              rw [hp_eq]; exact (hnbrs_mid p.2 _).2 (Or.inr ⟨hplus, rfl⟩)
            rw [hnr, Finset.mem_singleton] at h2
            simp [Prod.ext_iff] at h2; omega
          · left
            refine ⟨hplus, fun hminus => ?_⟩
            have h2 : (4 * (k : ℤ) + 4, p.2 - 2) ∈ neighbors S₂ p := by
              rw [hp_eq]; exact (hnbrs_mid p.2 _).2 (Or.inl ⟨hminus, rfl⟩)
            rw [hnr, Finset.mem_singleton] at h2
            simp [Prod.ext_iff] at h2; omega
        have hd2 : d.2 = 0 := by
          rcases hr_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · rw [hp_eq] at hd
            have hx : Int.sign ((4 * (k : ℤ) + 6) - (4 * (k : ℤ) + 4)) = 1 := by
              rw [show (4 * (k : ℤ) + 6) - (4 * (k : ℤ) + 4) = 2 by omega]; rfl
            have hy : Int.sign (p.2 - (p.2 - 2)) = 1 := by
              rw [show p.2 - (p.2 - 2) = 2 by omega]; rfl
            rw [hx, hy] at hd; unfold branchDirections at hd
            simp only [show ¬ (1 : ℤ) = 0 by decide, ↓reduceIte,
                       Finset.mem_insert, Finset.mem_singleton] at hd
            rcases hd with rfl | rfl <;> [rfl; (simp at hd1)]
          · rw [hp_eq] at hd
            have hx : Int.sign ((4 * (k : ℤ) + 6) - (4 * (k : ℤ) + 4)) = 1 := by
              rw [show (4 * (k : ℤ) + 6) - (4 * (k : ℤ) + 4) = 2 by omega]; rfl
            have hy : Int.sign (p.2 - (p.2 + 2)) = -1 := by
              rw [show p.2 - (p.2 + 2) = -2 by omega]; rfl
            rw [hx, hy] at hd; unfold branchDirections at hd
            simp only [show ¬ (1 : ℤ) = 0 by decide, show ¬ (-1 : ℤ) = 0 by decide, ↓reduceIte,
                       Finset.mem_insert, Finset.mem_singleton] at hd
            rcases hd with rfl | rfl <;> [rfl; (simp at hd1)]
        have hp2_eq : p.2 = z := by
          have := congrArg Prod.snd hext_eq; simp [hd2] at this; exact this
        rw [hp2_eq] at hp2_mem hp_eq
        refine ⟨hp2_mem, ?_⟩
        have hd_eq : d = (1, 0) := by ext <;> simp [hd1, hd2]
        rw [hp_eq, hd_eq]
        unfold fullSegment extend S_oeis_a194701.segment
        dsimp only
        split_ifs <;> [ (ext <;> simp <;> omega); omega ]
    constructor
    · intro z
      constructor
      · rintro ⟨e, he, hpe⟩; exact (htouch z e he hpe).1
      · intro hz
        refine ⟨((4 * (k : ℤ) + 6, z), (4 * (k : ℤ) + 8, z)), ?_, Or.inr (by ext <;> simp <;> omega)⟩
        rw [hpat2]; exact Finset.mem_union_right _ (hhoriz_in z hz)
    · intro z hz
      ext q
      rw [mem_neighbors_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · have heq := (htouch z e he (Or.inl h1)).2
          rw [heq] at h1; simp [Prod.ext_iff] at h1; omega
        · have heq := (htouch z e he (Or.inr h1)).2
          rw [heq] at h2; simp at h2; rw [← h2]; ext <;> simp <;> omega
      · rintro rfl
        refine ⟨((4 * (k : ℤ) + 6, z), (4 * (k : ℤ) + 8, z)), ?_, Or.inr ⟨?_, ?_⟩⟩
        · rw [hpat2]; exact Finset.mem_union_right _ (hhoriz_in z hz)
        · ext <;> simp <;> omega
        · ext <;> simp <;> omega

lemma count_false_ge_front (k : ℕ) (hk : 1 ≤ k) :
    (front k).card ≤ count false (2 * k + 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hn : 1 ≤ 2 * m + 3 := by omega
  have h2 : 2 * (m + 1) + 2 = (2 * m + 3) + 1 := by omega
  rw [h2, count_false_succ (2 * m + 3) hn]
  let S₂ := pattern false (2 * m + 3)
  let free₂ := ((proposals S₂).image fullSegment).filter fun e => ∀ f ∈ S₂, clashes e f = false
  let g : ℤ → Segment := fun z => ((4 * (m : ℤ) + 6, z), (4 * (m : ℤ) + 8, z))
  have hinj : Function.Injective g := fun a b h => by
    have := congrArg (fun e : Segment => e.1.2) h; exact this
  have hsub : (front (m + 1)).image g ⊆ free₂ := by
    intro e he
    simp only [Finset.mem_image] at he
    rcases he with ⟨z, hz, rfl⟩
    have hfront := (frontier_inv (m + 1)).2 z hz
    have hq_mem : (4 * ((m + 1 : ℕ) : ℤ) + 2, z) ∈
        neighbors (pattern false (2 * (m + 1) + 2)) (4 * ((m + 1 : ℕ) : ℤ) + 4, z) := by
      rw [hfront]; exact Finset.mem_singleton_self _
    rw [mem_neighbors_iff] at hq_mem
    rcases hq_mem with ⟨e', he', hpe'⟩
    have hst := step_analysis hn (inv_all (2 * m + 3) hn)
    have hpat : pattern false (2 * (m + 1) + 2) = S₂ ∪ free₂ := by
      change pattern false ((2 * m + 2) + 2) = _
      unfold pattern added
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact congrArg (S₂ ∪ ·) hst.2.1
    rw [hpat] at he'
    rcases Finset.mem_union.1 he' with he2 | hef2
    · exfalso
      have hb := pattern_false_x_le (2 * m + 3) hn e' he2
      rcases hpe' with ⟨h1, _⟩ | ⟨h2, _⟩ <;> [rw [h1] at hb; rw [h2] at hb] <;> simp at hb <;> omega
    · have hcan : e'.1.1 < e'.2.1 ∨ (e'.1.1 = e'.2.1 ∧ e'.1.2 ≤ e'.2.2) := by
        rcases stepOk_isFull (hst.2.2.2.1 e' hef2) with ⟨_, _, ⟨a, _⟩ | ⟨a, b⟩⟩ | ⟨_, _, a, _⟩ <;> omega
      have he'_eq : e' = g z := by
        rcases hpe' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exfalso; rw [h1, h2] at hcan; dsimp only at hcan; omega
        · rcases e' with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
          simp [Prod.ext_iff] at h1 h2
          apply Prod.ext <;> apply Prod.ext <;> dsimp [g] <;> omega
      rwa [← he'_eq]
  calc (front (m + 1)).card
      = ((front (m + 1)).image g).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ free₂.card := Finset.card_le_card hsub

end OMA.P_oeis_a194701

theorem OMA.solution : type_of% @OMA.S_oeis_a194701.main := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  set m := max N 1
  have hm1 : 1 ≤ m := le_max_right N 1
  have hmN : N ≤ m := le_max_left N 1
  have hk1 : 1 ≤ 2 ^ m - 1 := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by ring
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm1
    omega
  set n := 2 * (2 ^ m - 1) + 2
  have hn_even : n = 2 * (2 ^ m) := by
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  refine ⟨count false n, ⟨⟨n, ?_⟩, ⟨n, rfl⟩⟩, ?_⟩
  · rw [hn_even, OMA.P_oeis_a194701.count_true_even]
  · have hge : (OMA.P_oeis_a194701.front (2 ^ m - 1)).card ≤ count false n :=
      OMA.P_oeis_a194701.count_false_ge_front (2 ^ m - 1) hk1
    have hcard := (OMA.P_oeis_a194701.front_pow_two_sub_one m).1
    have hlt : N < 2 ^ m := lt_of_le_of_lt hmN Nat.lt_two_pow_self
    omega

