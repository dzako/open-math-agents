import OMAStatements.S_mo_455840
import Mathlib

namespace SnRec

def f (a : Fin 4) : Fin 4 := OMA.S_mo_455840.sub a 0
def s (a : Fin 4) : Fin 4 := OMA.S_mo_455840.sub a 1

def L : List (List (Fin 4)) :=
  [[0,1,1,2,1], [0,1,1,2,2], [0,1,1,2,3], [0,1,2,3,0], [0,1,3,0,2], [0,2,3,0,1], [0,3,0,2,3],
   [1,1,2,1,2], [1,1,2,2,3], [1,1,2,3,0], [1,2,1,2,3], [1,2,2,3,0], [1,2,3,0,1], [1,2,3,0,2],
   [1,2,3,0,3], [1,3,0,2,3], [2,1,2,3,0], [2,2,3,0,1], [2,3,0,1,1], [2,3,0,1,2], [2,3,0,1,3],
   [2,3,0,2,3], [2,3,0,3,0], [3,0,1,1,2], [3,0,1,2,3], [3,0,1,3,0], [3,0,2,3,0], [3,0,3,0,2]]

theorem closure : ∀ a b c d e : Fin 4, [a,b,c,d,e] ∈ L →
    [f a, s a, f b, s b, f c] ∈ L ∧ [s a, f b, s b, f c, s c] ∈ L := by
  decide +kernel

def win0 : List (Fin 4) → List (Fin 4)
  | [a,b,c,d,_] => [f a, s a, f b, s b, f c, s c, f d, s d]
  | _ => []

def win1 : List (Fin 4) → List (Fin 4)
  | [a,b,c,d,e] => [s a, f b, s b, f c, s c, f d, s d, f e]
  | _ => []

theorem final : ∀ w1 ∈ L, ∀ w2 ∈ L,
    (win0 w1 = win0 w2 → w1.getD 0 0 = w2.getD 0 0) ∧
    (win1 w1 = win1 w2 → w1.getD 0 0 = w2.getD 0 0) ∧
    win0 w1 ≠ win1 w2 ∧ win1 w1 ≠ win0 w2 := by
  decide +kernel

end SnRec

theorem OMA.solution : type_of% @OMA.S_mo_455840.main := by
  intro u h0 h1
  have hf : ∀ n, u (2 * n) = SnRec.f (u n) := h0
  have hs : ∀ n, u (2 * n + 1) = SnRec.s (u n) := h1
  have inv : ∀ m, [u m, u (m+1), u (m+2), u (m+3), u (m+4)] ∈ SnRec.L := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m = 0
      · subst hm
        have e0 : u 0 = SnRec.f (u 0) := hf 0
        have e1 : u 1 = SnRec.s (u 0) := hs 0
        have e2 : u 2 = SnRec.f (u 1) := hf 1
        have e3 : u 3 = SnRec.s (u 1) := hs 1
        have e4 : u 4 = SnRec.f (u 2) := hf 2
        have key : ∀ x : Fin 4, x = SnRec.f x → x = 0 ∨ x = 1 := by decide
        show [u 0, u 1, u 2, u 3, u 4] ∈ SnRec.L
        rcases key _ e0 with h | h
        · rw [e4, e3, e2, e1, h]; decide
        · rw [e4, e3, e2, e1, h]; decide
      · obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' m
        · have hlt : k < m := by omega
          have := (SnRec.closure _ _ _ _ _ (ih k hlt)).1
          subst hk
          have p0 : u (2*k) = SnRec.f (u k) := hf k
          have p1 : u (2*k+1) = SnRec.s (u k) := hs k
          have p2 : u (2*k+2) = SnRec.f (u (k+1)) := by
            have := hf (k+1); rwa [show 2*(k+1) = 2*k+2 by ring] at this
          have p3 : u (2*k+3) = SnRec.s (u (k+1)) := by
            have := hs (k+1); rwa [show 2*(k+1)+1 = 2*k+3 by ring] at this
          have p4 : u (2*k+4) = SnRec.f (u (k+2)) := by
            have := hf (k+2); rwa [show 2*(k+2) = 2*k+4 by ring] at this
          rw [p0, p1, p2, p3, p4]; exact this
        · have hlt : k < m := by omega
          have := (SnRec.closure _ _ _ _ _ (ih k hlt)).2
          subst hk
          have p1 : u (2*k+1) = SnRec.s (u k) := hs k
          have p2 : u (2*k+1+1) = SnRec.f (u (k+1)) := by
            have := hf (k+1); rwa [show 2*(k+1) = 2*k+1+1 by ring] at this
          have p3 : u (2*k+1+2) = SnRec.s (u (k+1)) := by
            have := hs (k+1); rwa [show 2*(k+1)+1 = 2*k+1+2 by ring] at this
          have p4 : u (2*k+1+3) = SnRec.f (u (k+2)) := by
            have := hf (k+2); rwa [show 2*(k+2) = 2*k+1+3 by ring] at this
          have p5 : u (2*k+1+4) = SnRec.s (u (k+2)) := by
            have := hs (k+2); rwa [show 2*(k+2)+1 = 2*k+1+4 by ring] at this
          rw [p1, p2, p3, p4, p5]; exact this
  have W0 : ∀ a, [u (2*a), u (2*a+1), u (2*a+2), u (2*a+3), u (2*a+4), u (2*a+5), u (2*a+6),
      u (2*a+7)] = SnRec.win0 [u a, u (a+1), u (a+2), u (a+3), u (a+4)] := by
    intro a
    have p0 : u (2*a) = SnRec.f (u a) := hf a
    have p1 : u (2*a+1) = SnRec.s (u a) := hs a
    have p2 : u (2*a+2) = SnRec.f (u (a+1)) := by
      have := hf (a+1); rwa [show 2*(a+1) = 2*a+2 by ring] at this
    have p3 : u (2*a+3) = SnRec.s (u (a+1)) := by
      have := hs (a+1); rwa [show 2*(a+1)+1 = 2*a+3 by ring] at this
    have p4 : u (2*a+4) = SnRec.f (u (a+2)) := by
      have := hf (a+2); rwa [show 2*(a+2) = 2*a+4 by ring] at this
    have p5 : u (2*a+5) = SnRec.s (u (a+2)) := by
      have := hs (a+2); rwa [show 2*(a+2)+1 = 2*a+5 by ring] at this
    have p6 : u (2*a+6) = SnRec.f (u (a+3)) := by
      have := hf (a+3); rwa [show 2*(a+3) = 2*a+6 by ring] at this
    have p7 : u (2*a+7) = SnRec.s (u (a+3)) := by
      have := hs (a+3); rwa [show 2*(a+3)+1 = 2*a+7 by ring] at this
    rw [p0, p1, p2, p3, p4, p5, p6, p7]; rfl
  have W1 : ∀ a, [u (2*a+1), u (2*a+1+1), u (2*a+1+2), u (2*a+1+3), u (2*a+1+4), u (2*a+1+5),
      u (2*a+1+6), u (2*a+1+7)] = SnRec.win1 [u a, u (a+1), u (a+2), u (a+3), u (a+4)] := by
    intro a
    have p1 : u (2*a+1) = SnRec.s (u a) := hs a
    have p2 : u (2*a+1+1) = SnRec.f (u (a+1)) := by
      have := hf (a+1); rwa [show 2*(a+1) = 2*a+1+1 by ring] at this
    have p3 : u (2*a+1+2) = SnRec.s (u (a+1)) := by
      have := hs (a+1); rwa [show 2*(a+1)+1 = 2*a+1+2 by ring] at this
    have p4 : u (2*a+1+3) = SnRec.f (u (a+2)) := by
      have := hf (a+2); rwa [show 2*(a+2) = 2*a+1+3 by ring] at this
    have p5 : u (2*a+1+4) = SnRec.s (u (a+2)) := by
      have := hs (a+2); rwa [show 2*(a+2)+1 = 2*a+1+4 by ring] at this
    have p6 : u (2*a+1+5) = SnRec.f (u (a+3)) := by
      have := hf (a+3); rwa [show 2*(a+3) = 2*a+1+5 by ring] at this
    have p7 : u (2*a+1+6) = SnRec.s (u (a+3)) := by
      have := hs (a+3); rwa [show 2*(a+3)+1 = 2*a+1+6 by ring] at this
    have p8 : u (2*a+1+7) = SnRec.f (u (a+4)) := by
      have := hf (a+4); rwa [show 2*(a+4) = 2*a+1+7 by ring] at this
    rw [p1, p2, p3, p4, p5, p6, p7, p8]; rfl
  intro i j hm
  have hl : [u i, u (i+1), u (i+2), u (i+3), u (i+4), u (i+5), u (i+6), u (i+7)] =
      [u j, u (j+1), u (j+2), u (j+3), u (j+4), u (j+5), u (j+6), u (j+7)] := by
    have := hm 0 (by norm_num); have := hm 1 (by norm_num); have := hm 2 (by norm_num)
    have := hm 3 (by norm_num); have := hm 4 (by norm_num); have := hm 5 (by norm_num)
    have := hm 6 (by norm_num); have := hm 7 (by norm_num)
    simp_all
  obtain ⟨a, ha | ha⟩ := Nat.even_or_odd' i <;> obtain ⟨b, hb | hb⟩ := Nat.even_or_odd' j <;>
    subst ha <;> subst hb
  · rw [W0, W0] at hl
    have := (SnRec.final _ (inv a) _ (inv b)).1 hl
    refine ⟨by omega, ?_⟩
    rw [show 2*a/2 = a by omega, show 2*b/2 = b by omega]; exact this
  · rw [W0, W1] at hl
    exact absurd hl (SnRec.final _ (inv a) _ (inv b)).2.2.1
  · rw [W1, W0] at hl
    exact absurd hl (SnRec.final _ (inv a) _ (inv b)).2.2.2
  · rw [W1, W1] at hl
    have := (SnRec.final _ (inv a) _ (inv b)).2.1 hl
    refine ⟨by omega, ?_⟩
    rw [show (2*a+1)/2 = a by omega, show (2*b+1)/2 = b by omega]; exact this
