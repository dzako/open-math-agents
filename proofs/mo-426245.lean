import OMAStatements.S_mo_426245
import Mathlib

/-!
# Proof of mo-426245

Verifies the 16-element countermodel `(𝔽₂²) × (𝔽₂²)` for `S₁`, `S₂`, `I`, `E`,
and the failure of `(P)` at `(a, b, c, d, e)`. Because the second factor enters
linearly over `𝔽₂`, all equational identities reduce to `≤ 256` decidable checks
on the first factor `F = ZMod 2 × ZMod 2`.
-/

namespace OMA.P_mo_426245

open OMA.S_mo_426245

private def eps (u v w : F) : F :=
  if u = v ∧ v = w then η else 0

private lemma o_eq (p q r : A) :
    o p q r = (p.1 + q.1 + r.1, p.2 + q.2 + r.2 + eps p.1 q.1 r.1) := rfl

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x
  · rfl
  · rfl

private lemma f_self_zero (x : F) : x + x = 0 := by
  rcases x with ⟨x1, x2⟩
  ext
  · exact zmod2_add_self x1
  · exact zmod2_add_self x2

private lemma f_add_assoc_comm (x y z : F) : x + y + z = x + z + y := by
  rcases x with ⟨_, _⟩; rcases y with ⟨_, _⟩; rcases z with ⟨_, _⟩
  ext <;> ring

private lemma eps_symm1 : ∀ u v w : F, eps u v w = eps u w v := by decide

private lemma eps_symm2 : ∀ u v w : F, eps u v w = eps v w u := by decide

private lemma eps_invol : ∀ u v w : F, eps (u + v + w) v w = eps u v w := by decide

private lemma eps_E :
    ∀ u v w t : F,
      eps u v t + eps (u + v + w) (u + v + t) v =
        eps u w t + eps (u + v + w) (u + w + t) w := by
  decide +kernel

private lemma fst_S1 (u v w : F) : u + v + w = u + w + v :=
  f_add_assoc_comm u v w

private lemma fst_S2 (u v w : F) : u + v + w = v + w + u := by
  rcases u with ⟨_, _⟩; rcases v with ⟨_, _⟩; rcases w with ⟨_, _⟩
  ext <;> ring

private lemma fst_invol (u v w : F) : u + v + w + v + w = u := by
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩; rcases w with ⟨w1, w2⟩
  ext
  · change u1 + v1 + w1 + v1 + w1 = u1
    calc u1 + v1 + w1 + v1 + w1
        = u1 + (v1 + v1) + (w1 + w1) := by ring
      _ = u1 := by simp [zmod2_add_self]
  · change u2 + v2 + w2 + v2 + w2 = u2
    calc u2 + v2 + w2 + v2 + w2
        = u2 + (v2 + v2) + (w2 + w2) := by ring
      _ = u2 := by simp [zmod2_add_self]

private lemma fst_E (u v w t : F) :
    (u + v + w) + (u + v + t) + v = (u + v + w) + (u + w + t) + w := by
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩; rcases w with ⟨w1, w2⟩; rcases t with ⟨t1, t2⟩
  ext
  · change (u1 + v1 + w1) + (u1 + v1 + t1) + v1 = (u1 + v1 + w1) + (u1 + w1 + t1) + w1
    calc (u1 + v1 + w1) + (u1 + v1 + t1) + v1
        = (u1 + u1) + (v1 + v1) + v1 + w1 + t1 := by ring
      _ = v1 + w1 + t1 := by simp [zmod2_add_self]
      _ = (u1 + u1) + v1 + (w1 + w1) + w1 + t1 := by simp [zmod2_add_self]
      _ = (u1 + v1 + w1) + (u1 + w1 + t1) + w1 := by ring
  · change (u2 + v2 + w2) + (u2 + v2 + t2) + v2 = (u2 + v2 + w2) + (u2 + w2 + t2) + w2
    calc (u2 + v2 + w2) + (u2 + v2 + t2) + v2
        = (u2 + u2) + (v2 + v2) + v2 + w2 + t2 := by ring
      _ = v2 + w2 + t2 := by simp [zmod2_add_self]
      _ = (u2 + u2) + v2 + (w2 + w2) + w2 + t2 := by simp [zmod2_add_self]
      _ = (u2 + v2 + w2) + (u2 + w2 + t2) + w2 := by ring

theorem main_proof :
    (∀ x y z : A, o x y z = o x z y) ∧ (∀ x y z : A, o x y z = o y z x) ∧
      (∀ x y z : A, o (o x y z) y z = x) ∧
      (∀ x y z w : A, o (o x y z) (o x y w) y = o (o x y z) (o x z w) z) ∧
      (let d' := o a b d
       let e' := o a b e
       let c' := o e e' c
       let c'' := o d d' c'
       let h := o a c c''
       Distinct3 a b d ∧ Distinct3 a b e ∧ Distinct3 e e' c ∧ Distinct3 d d' c' ∧
         Distinct3 a c c'' ∧ Distinct3 a b h ∧ o a b h ≠ a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    simp only [o_eq]
    ext1
    · exact fst_S1 x.1 y.1 z.1
    · rw [f_add_assoc_comm x.2 y.2 z.2, eps_symm1 x.1 y.1 z.1]
  · intro x y z
    simp only [o_eq]
    ext1
    · exact fst_S2 x.1 y.1 z.1
    · rw [fst_S2 x.2 y.2 z.2, eps_symm2 x.1 y.1 z.1]
  · intro x y z
    simp only [o_eq]
    ext1
    · exact fst_invol x.1 y.1 z.1
    · dsimp only
      rw [eps_invol x.1 y.1 z.1]
      have hperm :
          (x.2 + y.2 + z.2 + eps x.1 y.1 z.1) + y.2 + z.2 + eps x.1 y.1 z.1 =
            (x.2 + y.2 + z.2 + y.2 + z.2) + (eps x.1 y.1 z.1 + eps x.1 y.1 z.1) := by
        rcases x.2 with ⟨_, _⟩; rcases y.2 with ⟨_, _⟩; rcases z.2 with ⟨_, _⟩
        rcases eps x.1 y.1 z.1 with ⟨_, _⟩
        ext <;> ring
      rw [hperm, f_self_zero, add_zero, fst_invol]
  · intro x y z w
    simp only [o_eq]
    ext1
    · exact fst_E x.1 y.1 z.1 w.1
    · dsimp only
      have hlhs :
          (x.2 + y.2 + z.2 + eps x.1 y.1 z.1) + (x.2 + y.2 + w.2 + eps x.1 y.1 w.1) + y.2 +
              eps (x.1 + y.1 + z.1) (x.1 + y.1 + w.1) y.1 =
            ((x.2 + y.2 + z.2) + (x.2 + y.2 + w.2) + y.2) + eps x.1 y.1 z.1 +
              (eps x.1 y.1 w.1 + eps (x.1 + y.1 + z.1) (x.1 + y.1 + w.1) y.1) := by
        rcases x.2 with ⟨_, _⟩; rcases y.2 with ⟨_, _⟩; rcases z.2 with ⟨_, _⟩; rcases w.2 with ⟨_, _⟩
        rcases eps x.1 y.1 z.1 with ⟨_, _⟩; rcases eps x.1 y.1 w.1 with ⟨_, _⟩
        rcases eps (x.1 + y.1 + z.1) (x.1 + y.1 + w.1) y.1 with ⟨_, _⟩
        ext <;> ring
      have hrhs :
          (x.2 + y.2 + z.2 + eps x.1 y.1 z.1) + (x.2 + z.2 + w.2 + eps x.1 z.1 w.1) + z.2 +
              eps (x.1 + y.1 + z.1) (x.1 + z.1 + w.1) z.1 =
            ((x.2 + y.2 + z.2) + (x.2 + z.2 + w.2) + z.2) + eps x.1 y.1 z.1 +
              (eps x.1 z.1 w.1 + eps (x.1 + y.1 + z.1) (x.1 + z.1 + w.1) z.1) := by
        rcases x.2 with ⟨_, _⟩; rcases y.2 with ⟨_, _⟩; rcases z.2 with ⟨_, _⟩; rcases w.2 with ⟨_, _⟩
        rcases eps x.1 y.1 z.1 with ⟨_, _⟩; rcases eps x.1 z.1 w.1 with ⟨_, _⟩
        rcases eps (x.1 + y.1 + z.1) (x.1 + z.1 + w.1) z.1 with ⟨_, _⟩
        ext <;> ring
      rw [hlhs, hrhs, fst_E x.2 y.2 z.2 w.2, eps_E x.1 y.1 z.1 w.1]
  · simp [Distinct3, o, a, b, c, d, e, η, Prod.ext_iff]
    decide

end OMA.P_mo_426245

theorem OMA.solution : type_of% @OMA.S_mo_426245.main := OMA.P_mo_426245.main_proof
