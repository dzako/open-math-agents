import OMAStatements.S_arxiv_2411_16307
import Mathlib

namespace Arxiv241116307Aux

open OMA.S_arxiv_2411_16307

abbrev Tr := Fin 19 × Fin 19 × Fin 19

def memB (T : List Tr) (x : Tr) : Bool := T.any (fun t => decide (t = x))

theorem memB_iff (T : List Tr) (x : Tr) : memB T x = true ↔ x ∈ T := by
  simp [memB]

instance decTriple (T : List Tr) (a b c : Fin 19) : Decidable (IsTriple T a b c) :=
  decidable_of_iff (memB T (a, b, c) || memB T (a, c, b) || memB T (b, a, c) ||
      memB T (b, c, a) || memB T (c, a, b) || memB T (c, b, a) = true)
    (by simp only [Bool.or_eq_true, memB_iff, IsTriple, decide_eq_true_eq]; tauto)

def other (t : Tr) (a b : Fin 19) : Fin 19 :=
  if t.1 ≠ a ∧ t.1 ≠ b then t.1 else if t.2.1 ≠ a ∧ t.2.1 ≠ b then t.2.1 else t.2.2

def third (T : List Tr) (a b : Fin 19) : Fin 19 :=
  match T.find? (fun t => decide ((t.1 = a ∨ t.2.1 = a ∨ t.2.2 = a) ∧
      (t.1 = b ∨ t.2.1 = b ∨ t.2.2 = b))) with
  | some t => other t a b
  | none => 0

theorem distinct (T : List Tr) (hd : ∀ t ∈ T, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    {a b c : Fin 19} (h : IsTriple T a b c) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  unfold IsTriple at h
  rcases h with h | h | h | h | h | h <;> obtain ⟨h1, h2, h3⟩ := hd _ h <;>
    simp only at h1 h2 h3 <;>
    refine ⟨?_, ?_, ?_⟩ <;> first | assumption | exact Ne.symm (by assumption)

theorem rot {T : List Tr} {a b c : Fin 19} (h : IsTriple T a b c) : IsTriple T c a b := by
  unfold IsTriple at h ⊢; tauto

theorem swap12 {T : List Tr} {a b c : Fin 19} (h : IsTriple T a b c) : IsTriple T b a c := by
  unfold IsTriple at h ⊢; tauto

def UniqOK (T : List Tr) : Prop :=
  ∀ t ∈ T, third T t.1 t.2.1 = t.2.2 ∧ third T t.1 t.2.2 = t.2.1 ∧
    third T t.2.1 t.1 = t.2.2 ∧ third T t.2.1 t.2.2 = t.1 ∧
    third T t.2.2 t.1 = t.2.1 ∧ third T t.2.2 t.2.1 = t.1

instance (T : List Tr) : Decidable (UniqOK T) := by unfold UniqOK; exact List.decidableBAll _ _

theorem uniq (T : List Tr) (hu : UniqOK T) {a b c : Fin 19} (h : IsTriple T a b c) :
    c = third T a b := by
  unfold IsTriple at h
  rcases h with h | h | h | h | h | h
  · exact (hu _ h).1.symm
  · exact (hu _ h).2.1.symm
  · exact (hu _ h).2.2.1.symm
  · exact (hu _ h).2.2.2.2.1.symm
  · exact (hu _ h).2.2.2.1.symm
  · exact (hu _ h).2.2.2.2.2.symm

theorem generic (T : List Tr) (hd : ∀ t ∈ T, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    (hu : UniqOK T) (hlen : T.length = 57)
    (hex : ∀ a b : Fin 19, a ≠ b → IsTriple T a b (third T a b))
    (hv0 : ∀ a c : Fin 19, a ≠ 0 → c ≠ 0 → a ≠ c →
      IsTriple T (third T a c) (third T 0 a) (third T 0 c))
    (hvx : ∀ x : Fin 19, x ≠ 0 → ∃ a c : Fin 19, a ≠ x ∧ c ≠ x ∧ a ≠ c ∧
      ¬ IsTriple T (third T a c) (third T x a) (third T x c)) :
    IsSTS T ∧ T.length = 57 ∧ ∀ x : Fin 19, IsVeblenPoint T x ↔ x = 0 := by
  refine ⟨⟨hd, fun a b hab => ⟨third T a b, hex a b hab, fun c hc => uniq T hu hc⟩⟩, hlen, ?_⟩
  intro x
  constructor
  · intro hV
    by_contra hx
    obtain ⟨a, c, ha, hc, hac, hn⟩ := hvx x hx
    apply hn
    apply hV a (third T x a) c (third T x c) (third T a c)
    · exact hex x a (Ne.symm ha)
    · exact hex x c (Ne.symm hc)
    · exact rot (hex a c hac)
  · rintro rfl a b c d t h1 h2 h3
    have e1 := uniq T hu h1
    have e2 := uniq T hu h2
    have h3' : IsTriple T a c t := rot (rot h3)
    have e3 := uniq T hu h3'
    obtain ⟨d1, -, -⟩ := distinct T hd h1
    obtain ⟨d2, -, -⟩ := distinct T hd h2
    obtain ⟨d3, -, -⟩ := distinct T hd h3'
    subst e1 e2 e3
    exact hv0 a c (Ne.symm d1) (Ne.symm d2) d3

end Arxiv241116307Aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
open Arxiv241116307Aux OMA.S_arxiv_2411_16307 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2411_16307.main := by
  intro T hT
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl
  · exact generic S0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact generic S1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact generic S2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
