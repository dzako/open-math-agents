import OMAStatements.S_mo_432486
import Mathlib

/-!
# Proof for MathOverflow 432486: Unpacking commutative rings from exponentiation

Proves `OMA.S_mo_432486.main` constructively by taking the unpacking set `E` with
`ExpOnly` LHS `.var 0`:
1. Identity and right-cancellation axioms `(.var 0, .add .zero (.var 0))` and
   `(.var 0, .add (.add (.var 0) (.neg (.var 1))) (.var 1))`.
2. For every `RingLaw s t`, the shifted equation
   `(.var 0, .add (.add (.var 0) (shiftTerm s)) (.neg (shiftTerm t)))`.

Soundness follows by plugging `v 0 = op.zero` and `v (k + 1) = w k` and cancelling.
Completeness uses `ringOperations α` for any `CommRing α`: we prove `ExpModel (ringOperations α)`
by checking that every `ExpOnly` identity true in `(ℕ; ^)` preserves the leftmost variable
(comparing odd vs. even values at `v k = if k = leftmost a then 3 else 2`).
-/

namespace OMA.P_mo_432486

open OMA.S_mo_432486

def shiftTerm : Term → Term
  | .var i => .var (i + 1)
  | .pow a b => .pow (shiftTerm a) (shiftTerm b)
  | .add a b => .add (shiftTerm a) (shiftTerm b)
  | .mul a b => .mul (shiftTerm a) (shiftTerm b)
  | .neg a => .neg (shiftTerm a)
  | .zero => .zero
  | .one => .one

lemma eval_shiftTerm {α : Type} (op : Operations α) (v : ℕ → α) (t : Term) :
    evaluate op v (shiftTerm t) = evaluate op (fun k => v (k + 1)) t := by
  induction t with
  | var i => rfl
  | pow a b iha ihb => simp [shiftTerm, evaluate, iha, ihb]
  | add a b iha ihb => simp [shiftTerm, evaluate, iha, ihb]
  | mul a b iha ihb => simp [shiftTerm, evaluate, iha, ihb]
  | neg a iha => simp [shiftTerm, evaluate, iha]
  | zero => rfl
  | one => rfl

def leftmost : Term → ℕ
  | .var i => i
  | .pow a _ => leftmost a
  | .add a _ => leftmost a
  | .mul a _ => leftmost a
  | .neg a => leftmost a
  | .zero => 0
  | .one => 0

lemma eval_ringOps_exp {α : Type} [CommRing α] (v : ℕ → α) {t : Term} (ht : ExpOnly t) :
    evaluate (ringOperations α) v t = v (leftmost t) := by
  induction ht with
  | var i => rfl
  | pow ha _ iha _ =>
    dsimp only [evaluate, ringOperations, leftmost]
    exact iha

lemma nat_eval_pos {t : Term} (ht : ExpOnly t) (v : ℕ → ℕ) (hv : ∀ k, 1 ≤ v k) :
    1 ≤ evaluate naturalOperations v t := by
  induction ht with
  | var i => exact hv i
  | pow _ _ iha _ =>
    exact Nat.one_le_pow _ _ iha

lemma nat_eval_parity {t : Term} (ht : ExpOnly t) (i₀ : ℕ) :
    let v : ℕ → ℕ := fun k => if k = i₀ then 3 else 2
    evaluate naturalOperations v t % 2 = if leftmost t = i₀ then 1 else 0 := by
  intro v
  induction ht with
  | var i =>
    dsimp [evaluate, leftmost, v]
    by_cases hi : i = i₀ <;> simp [hi]
  | @pow a b ha hb iha _ =>
    have hpos : 1 ≤ evaluate naturalOperations v b :=
      nat_eval_pos hb v (fun k => by dsimp [v]; by_cases hk : k = i₀ <;> simp [hk])
    have hpow :
        (evaluate naturalOperations v a ^ evaluate naturalOperations v b) % 2 =
          evaluate naturalOperations v a % 2 := by
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos) with ⟨m, hm'⟩
      rw [hm', Nat.pow_mod]
      have ha0 : evaluate naturalOperations v a % 2 = 0 ∨
          evaluate naturalOperations v a % 2 = 1 := by omega
      rcases ha0 with h0 | h1
      · rw [h0, zero_pow (Nat.succ_ne_zero m), Nat.zero_mod]
      · rw [h1, one_pow, Nat.mod_eq_of_lt (by decide)]
    change (evaluate naturalOperations v a ^ evaluate naturalOperations v b) % 2 =
      if leftmost a = i₀ then 1 else 0
    rw [hpow]
    exact iha

lemma leftmost_eq_of_sat {a b : Term} (ha : ExpOnly a) (hb : ExpOnly b)
    (hsat : Satisfies naturalOperations a b) : leftmost a = leftmost b := by
  let v : ℕ → ℕ := fun k => if k = leftmost a then 3 else 2
  have heq := congrArg (fun n => n % 2) (hsat v)
  rw [nat_eval_parity ha (leftmost a), nat_eval_parity hb (leftmost a)] at heq
  simp only [↓reduceIte] at heq
  by_contra hne
  have : (if leftmost b = leftmost a then 1 else 0) = 0 := by simp [Ne.symm hne]
  rw [this] at heq
  exact Nat.one_ne_zero heq

lemma expModel_ringOps (α : Type) [CommRing α] : ExpModel (ringOperations α) := by
  intro a b ha hb hsat v
  rw [eval_ringOps_exp v ha, eval_ringOps_exp v hb, leftmost_eq_of_sat ha hb hsat]

def unpackingE : Set (Term × Term) :=
  {(.var 0, .add .zero (.var 0)),
    (.var 0, .add (.add (.var 0) (.neg (.var 1))) (.var 1))} ∪
  {p | ∃ s t, RingOnly s ∧ RingOnly t ∧ RingLaw s t ∧
    p = (.var 0, .add (.add (.var 0) (shiftTerm s)) (.neg (shiftTerm t)))}

end OMA.P_mo_432486

/-- Constructs an explicit unpacking `E` recovering `RingLaw` from `ExpModel`. -/
theorem OMA.solution : type_of% @OMA.S_mo_432486.main := by
  refine ⟨OMA.P_mo_432486.unpackingE, ?_, ?_⟩
  · rintro e ((rfl | rfl) | ⟨s, t, _, _, _, rfl⟩)
    · exact OMA.S_mo_432486.ExpOnly.var 0
    · exact OMA.S_mo_432486.ExpOnly.var 0
    · exact OMA.S_mo_432486.ExpOnly.var 0
  · intro s t hs ht
    constructor
    · intro hring α op _ hE w
      have h0add : ∀ a : α, op.add op.zero a = a := fun a => by
        have h := hE (.var 0, .add .zero (.var 0)) (Or.inl (Or.inl rfl)) (fun _ => a)
        simpa [OMA.S_mo_432486.evaluate] using h.symm
      have hcancel : ∀ a b : α, op.add (op.add a (op.neg b)) b = a := fun a b => by
        have h := hE (.var 0, .add (.add (.var 0) (.neg (.var 1))) (.var 1))
          (Or.inl (Or.inr rfl)) (fun k => if k = 0 then a else b)
        simpa [OMA.S_mo_432486.evaluate] using h.symm
      have hlaw : OMA.S_mo_432486.Satisfies op (.var 0)
          (.add (.add (.var 0) (OMA.P_mo_432486.shiftTerm s))
            (.neg (OMA.P_mo_432486.shiftTerm t))) :=
        hE _ (Or.inr ⟨s, t, hs, ht, hring, rfl⟩)
      let v : ℕ → α := fun k => match k with | 0 => op.zero | k + 1 => w k
      have hv := hlaw v
      simp only [OMA.S_mo_432486.evaluate, OMA.P_mo_432486.eval_shiftTerm, v] at hv
      have hv' : op.zero = op.add (OMA.S_mo_432486.evaluate op w s)
          (op.neg (OMA.S_mo_432486.evaluate op w t)) := by
        simpa [h0add] using hv
      have hstep := congrArg (fun z => op.add z (OMA.S_mo_432486.evaluate op w t)) hv'
      rw [h0add, hcancel] at hstep
      exact hstep.symm
    · intro hentail α _
      refine hentail α (OMA.S_mo_432486.ringOperations α) (OMA.P_mo_432486.expModel_ringOps α) ?_
      rintro e ((rfl | rfl) | ⟨s', t', _, _, hlaw', rfl⟩)
      · intro v
        exact (zero_add (v 0)).symm
      · intro v
        exact (neg_add_cancel_right (v 0) (v 1)).symm
      · intro v
        have hst := hlaw' α (fun k => v (k + 1))
        dsimp only [OMA.S_mo_432486.evaluate]
        rw [OMA.P_mo_432486.eval_shiftTerm, OMA.P_mo_432486.eval_shiftTerm, hst]
        exact (add_neg_cancel_right (v 0) _).symm
