import OMAStatements.S_mo_278259

open OMA.S_mo_278259

namespace OMA.P_mo_278259

def tbl (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => fun n => if n = 0 then f 0 else 0
  | i + 1 => fun n => if n = i + 1 then f (i + 1) else tbl f i n

theorem tbl_primrec (f : ℕ → ℕ) (i : ℕ) : Primrec (tbl f i) := by
  induction i with
  | zero =>
    exact Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const _)
      (Primrec.const _)
  | succ k ih =>
    exact Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const (k + 1))) (Primrec.const _) ih

theorem tbl_eq (f : ℕ → ℕ) (i : ℕ) : ∀ n, n ≤ i → tbl f i n = f n := by
  induction i with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this
    simp [tbl]
  | succ k ih =>
    intro n hn
    by_cases h : n = k + 1
    · subst h
      simp [tbl]
    · simp only [tbl, h, if_false]
      exact ih n (by omega)

theorem tbl_code (f : ℕ → ℕ) (i : ℕ) :
    ∃ c : Nat.Partrec.Code, Nat.Partrec.Code.eval c = fun n => Part.some (tbl f i n) := by
  apply Nat.Partrec.Code.exists_code.1
  exact Partrec.nat_iff.1 (tbl_primrec f i).to_comp.partrec

end OMA.P_mo_278259

theorem OMA.solution : type_of% @OMA.S_mo_278259.main := by
  intro U hU f
  choose e he using OMA.P_mo_278259.tbl_code f
  refine ⟨e, fun n => ?_⟩
  apply Filter.mem_of_superset (hU {i | n ≤ i} (by
    have : ({i : ℕ | n ≤ i})ᶜ = {i | i < n} := by ext i; simp
    rw [this]
    exact Set.finite_lt_nat n))
  intro i hi
  show Nat.Partrec.Code.eval (e i) n = Part.some (f n)
  rw [he i]
  exact congrArg Part.some (OMA.P_mo_278259.tbl_eq f i n hi)
