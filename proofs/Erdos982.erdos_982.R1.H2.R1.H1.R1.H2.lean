import OMAReductions.R_Erdos982_erdos_982_R1_H2_R1_H1_R1

-- Step Erdos982.erdos_982.R1.H2.R1.H1.R1.H2
-- Credit: @sprajs

/-! Erdős #982, convex 12-gons: the 26 cases of the enclosing-circle split in which some cap contains at
least five vertices (Moser's cap lemma, here by unit propagation).
Each case is `gen 12 5` plus the unit clauses of its caps. `supports` lists the clauses of `gen 12 5` that are used
(as shapes, so the 567747 clauses are never built), `cert` is an LRAT refutation found by CaDiCaL and trimmed by
lrat-trim, replayed by the list checker `refute` of the root reduction with kernel reduction. -/

open private E982C.genA E982C.Atom E982C.enc E982C.Shape E982C.Shape.eqv E982C.Shape.ord E982C.Shape.trans
  E982C.Shape.classes E982C.Shape.side E982C.Shape.acute E982C.Shape.four E982C.block E982C.block_sound E982C.core
  E982C.refute E982C.refute_sound from OMAReductions.R_Erdos982_erdos_982_R1
open private OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.caseCnf OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.capLits from
  OMAReductions.R_Erdos982_erdos_982_R1_H2_R1_H1_R1

open Std.Sat

namespace E982Cap

private abbrev caseCnf := OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.caseCnf
private abbrev capLits := OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.capLits
private abbrev W := E982C.Shape 12 × ℕ
private abbrev P2 := Fin 12 × Fin 12
private def qe (p q r : P2) : W := (E982C.Shape.eqv p q r, 0)
private def o0 (p q : P2) : W := (E982C.Shape.ord p q, 0)
private def o1 (p q : P2) : W := (E982C.Shape.ord p q, 1)
private def tr (p q r : P2) : W := (E982C.Shape.trans p q r, 0)
private def cl (v : Fin 12) (s : List (Fin 12)) : W := (E982C.Shape.classes v s, 0)
private def sd (u w z y : Fin 12) : W := (E982C.Shape.side u w z y, 0)
private def a0 (v : Fin 12) (s : P2) : W := (E982C.Shape.acute v s, 0)
private def a1 (v : Fin 12) (s : P2) : W := (E982C.Shape.acute v s, 1)
private def fr (s : List (Fin 12)) : W := (E982C.Shape.four s, 0)

/-- A replayed refutation of the used clauses of `gen 12 5` and the cap units refutes the case. -/
private theorem case_unsat (b c : Fin 12) (ws : List (E982C.Shape 12 × ℕ)) (cert : List (List (ℕ × Bool) × List ℕ))
    (h : E982C.refute ((E982C.core 5 ws).clauses.toList ++
      (capLits 0 b ++ capLits b c ++ capLits c 0).map (fun l => [(E982C.enc l.1, l.2)])) cert = true) :
    (caseCnf b c).Unsat := by
  intro a
  cases he : (caseCnf b c).eval a with
  | false => rfl
  | true =>
    exfalso
    unfold caseCnf OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.caseCnf at he
    rw [CNF.eval_relabel] at he
    simp only [CNF.eval, List.all_toArray, List.all_append, Bool.and_eq_true, List.all_eq_true] at he
    obtain ⟨hgen, hunit⟩ := he
    have hcore : (E982C.core 5 ws).eval a = true := by
      rw [E982C.core, CNF.eval_relabel]
      simp only [CNF.eval, List.all_toArray, List.all_eq_true, List.mem_filterMap]
      intro cl ⟨⟨w, j⟩, _, hj⟩
      exact hgen cl (by simpa using E982C.block_sound 5 w (List.mem_of_getElem? hj))
    have hw := E982C.refute_sound a cert ((E982C.core 5 ws).clauses.toList ++
      (capLits 0 b ++ capLits b c ++ capLits c 0).map (fun l => [(E982C.enc l.1, l.2)])) (fun cl hcl => by
      rcases List.mem_append.mp hcl with hcl | hcl
      · have := Array.all_eq_true_iff_forall_mem.mp hcore cl (by simpa using hcl)
        simpa [CNF.Clause.eval, List.any_eq_true] using this
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hcl
        have := hunit [l] (List.mem_map.mpr ⟨l, hl, rfl⟩)
        exact ⟨_, List.mem_singleton.mpr rfl, by simpa [CNF.Clause.eval] using this⟩)
    rw [hw] at h
    cases h

private def ws_1_1 : List (E982C.Shape 12 × ℕ) := [o0 (1,2) (0,1),
o0 (1,2) (1,3),
o0 (1,2) (1,4),
o0 (1,2) (1,5),
o0 (1,2) (1,6),
o0 (1,3) (0,1),
o0 (1,3) (1,4),
o0 (1,3) (1,5),
o0 (1,3) (1,6),
o0 (1,4) (0,1),
o0 (1,4) (1,5),
o0 (1,4) (1,6),
o0 (1,5) (0,1),
o0 (1,5) (1,6),
o0 (1,6) (0,1),
cl 1 [0,2,3,4,5,6]]
private def cert_1_1 : List (List (ℕ × Bool) × List ℕ) := [([(158,false)],[16,0]),
([(2031,false)],[19,2]),
([(2032,false)],[22,4]),
([(2033,false)],[25,6]),
([(2034,false)],[28,8]),
([(159,false)],[41,10]),
([(2176,false)],[44,12]),
([(2177,false)],[47,14]),
([(2178,false)],[50,16]),
([(160,false)],[81,18]),
([(2321,false)],[84,20]),
([(2322,false)],[87,22]),
([(161,false)],[132,24]),
([(2466,false)],[135,26]),
([(162,false)],[190,28]),
([],[14,9,5,2,0,13,12,11,10,8,7,6,4,3,1,30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem unsat_1_1 : (caseCnf 1 1).Unsat :=
  case_unsat 1 1 ws_1_1 cert_1_1 (by decide +kernel)

private def ws_2_2 : List (E982C.Shape 12 × ℕ) := [o0 (2,3) (0,2),
o0 (2,3) (2,4),
o0 (2,3) (2,5),
o0 (2,3) (2,6),
o0 (2,3) (2,7),
o0 (2,4) (0,2),
o0 (2,4) (2,5),
o0 (2,4) (2,6),
o0 (2,4) (2,7),
o0 (2,5) (0,2),
o0 (2,5) (2,6),
o0 (2,5) (2,7),
o0 (2,6) (0,2),
o0 (2,6) (2,7),
o0 (2,7) (0,2),
cl 2 [0,3,4,5,6,7]]
private def cert_2_2 : List (List (ℕ × Bool) × List ℕ) := [([(315,false)],[18,0]),
([(3916,false)],[21,2]),
([(3917,false)],[24,4]),
([(3918,false)],[27,6]),
([(3919,false)],[30,8]),
([(316,false)],[41,10]),
([(4061,false)],[44,12]),
([(4062,false)],[47,14]),
([(4063,false)],[50,16]),
([(317,false)],[77,18]),
([(4206,false)],[80,20]),
([(4207,false)],[83,22]),
([(318,false)],[122,24]),
([(4351,false)],[125,26]),
([(319,false)],[172,28]),
([],[14,9,5,2,0,13,12,11,10,8,7,6,4,3,1,30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem unsat_2_2 : (caseCnf 2 2).Unsat :=
  case_unsat 2 2 ws_2_2 cert_2_2 (by decide +kernel)

private def ws_3_3 : List (E982C.Shape 12 × ℕ) := [o0 (3,4) (0,3),
o0 (3,4) (3,5),
o0 (3,4) (3,6),
o0 (3,4) (3,7),
o0 (3,4) (3,8),
o0 (3,5) (0,3),
o0 (3,5) (3,6),
o0 (3,5) (3,7),
o0 (3,5) (3,8),
o0 (3,6) (0,3),
o0 (3,6) (3,7),
o0 (3,6) (3,8),
o0 (3,7) (0,3),
o0 (3,7) (3,8),
o0 (3,8) (0,3),
cl 3 [0,4,5,6,7,8]]
private def cert_3_3 : List (List (ℕ × Bool) × List ℕ) := [([(472,false)],[24,0]),
([(5801,false)],[27,2]),
([(5802,false)],[30,4]),
([(5803,false)],[33,6]),
([(5804,false)],[36,8]),
([(473,false)],[45,10]),
([(5946,false)],[48,12]),
([(5947,false)],[51,14]),
([(5948,false)],[54,16]),
([(474,false)],[77,18]),
([(6091,false)],[80,20]),
([(6092,false)],[83,22]),
([(475,false)],[116,24]),
([(6236,false)],[119,26]),
([(476,false)],[158,28]),
([],[14,9,5,2,0,13,12,11,10,8,7,6,4,3,1,30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem unsat_3_3 : (caseCnf 3 3).Unsat :=
  case_unsat 3 3 ws_3_3 cert_3_3 (by decide +kernel)

private def ws_4_4 : List (E982C.Shape 12 × ℕ) := [o0 (4,5) (0,4),
o0 (4,5) (4,6),
o0 (4,5) (4,7),
o0 (4,5) (4,8),
o0 (4,5) (4,9),
o0 (4,6) (0,4),
o0 (4,6) (4,7),
o0 (4,6) (4,8),
o0 (4,6) (4,9),
o0 (4,7) (0,4),
o0 (4,7) (4,8),
o0 (4,7) (4,9),
o0 (4,8) (0,4),
o0 (4,8) (4,9),
o0 (4,9) (0,4),
cl 4 [0,5,6,7,8,9]]
private def cert_4_4 : List (List (ℕ × Bool) × List ℕ) := [([(629,false)],[36,0]),
([(7686,false)],[39,2]),
([(7687,false)],[42,4]),
([(7688,false)],[45,6]),
([(7689,false)],[48,8]),
([(630,false)],[55,10]),
([(7831,false)],[58,12]),
([(7832,false)],[61,14]),
([(7833,false)],[64,16]),
([(631,false)],[83,18]),
([(7976,false)],[86,20]),
([(7977,false)],[89,22]),
([(632,false)],[116,24]),
([(8121,false)],[119,26]),
([(633,false)],[150,28]),
([],[14,9,5,2,0,13,12,11,10,8,7,6,4,3,1,30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem unsat_4_4 : (caseCnf 4 4).Unsat :=
  case_unsat 4 4 ws_4_4 cert_4_4 (by decide +kernel)

private def ws_5_5 : List (E982C.Shape 12 × ℕ) := [o0 (5,6) (0,5),
o0 (5,6) (5,7),
o0 (5,6) (5,8),
o0 (5,6) (5,9),
o0 (5,6) (5,10),
o0 (5,7) (0,5),
o0 (5,7) (5,8),
o0 (5,7) (5,9),
o0 (5,7) (5,10),
o0 (5,8) (0,5),
o0 (5,8) (5,9),
o0 (5,8) (5,10),
o0 (5,9) (0,5),
o0 (5,9) (5,10),
o0 (5,10) (0,5),
cl 5 [0,6,7,8,9,10]]
private def cert_5_5 : List (List (ℕ × Bool) × List ℕ) := [([(786,false)],[56,0]),
([(9571,false)],[59,2]),
([(9572,false)],[62,4]),
([(9573,false)],[65,6]),
([(9574,false)],[68,8]),
([(787,false)],[73,10]),
([(9716,false)],[76,12]),
([(9717,false)],[79,14]),
([(9718,false)],[82,16]),
([(788,false)],[97,18]),
([(9861,false)],[100,20]),
([(9862,false)],[103,22]),
([(789,false)],[124,24]),
([(10006,false)],[127,26]),
([(790,false)],[150,28]),
([],[14,9,5,2,0,13,12,11,10,8,7,6,4,3,1,30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem unsat_5_5 : (caseCnf 5 5).Unsat :=
  case_unsat 5 5 ws_5_5 cert_5_5 (by decide +kernel)

private def ws_6_6 : List (E982C.Shape 12 × ℕ) := [o0 (0,1) (0,2),
o0 (0,1) (0,3),
o0 (0,1) (0,4),
o0 (0,1) (0,5),
o0 (0,1) (0,6),
o0 (0,2) (0,3),
o0 (0,2) (0,4),
o0 (0,2) (0,5),
o0 (0,2) (0,6),
o0 (0,3) (0,4),
o0 (0,3) (0,5),
o0 (0,3) (0,6),
o0 (0,4) (0,5),
o0 (0,4) (0,6),
o0 (0,5) (0,6),
cl 0 [1,2,3,4,5,6]]
private def cert_6_6 : List (List (ℕ × Bool) × List ℕ) := [([(146,false)],[16,0]),
([(147,false)],[19,2]),
([(148,false)],[22,4]),
([(149,false)],[25,6]),
([(150,false)],[28,8]),
([(291,false)],[31,10]),
([(292,false)],[34,12]),
([(293,false)],[37,14]),
([(294,false)],[40,16]),
([(436,false)],[51,18]),
([(437,false)],[54,20]),
([(438,false)],[57,22]),
([(581,false)],[72,24]),
([(582,false)],[75,26]),
([(726,false)],[90,28]),
([],[14,13,12,11,10,9,8,7,6,5,4,3,2,1,0,30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem unsat_6_6 : (caseCnf 6 6).Unsat :=
  case_unsat 6 6 ws_6_6 cert_6_6 (by decide +kernel)

private def ws_7_7 : List (E982C.Shape 12 × ℕ) := [o0 (0,1) (0,2),
o0 (0,1) (0,3),
o0 (0,1) (0,4),
o0 (0,1) (0,5),
o0 (0,1) (0,6),
o0 (0,2) (0,3),
o0 (0,2) (0,4),
o0 (0,2) (0,5),
o0 (0,2) (0,6),
o0 (0,3) (0,4),
o0 (0,3) (0,5),
o0 (0,3) (0,6),
o0 (0,4) (0,5),
o0 (0,4) (0,6),
o0 (0,5) (0,6),
cl 0 [1,2,3,4,5,6]]
private def cert_7_7 : List (List (ℕ × Bool) × List ℕ) := [([(146,false)],[16,0]),
([(147,false)],[19,2]),
([(148,false)],[22,4]),
([(149,false)],[25,6]),
([(150,false)],[28,8]),
([(291,false)],[33,10]),
([(292,false)],[36,12]),
([(293,false)],[39,14]),
([(294,false)],[42,16]),
([(436,false)],[57,18]),
([(437,false)],[60,20]),
([(438,false)],[63,22]),
([(581,false)],[84,24]),
([(582,false)],[87,26]),
([(726,false)],[110,28]),
([],[14,13,12,11,10,9,8,7,6,5,4,3,2,1,0,30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem unsat_7_7 : (caseCnf 7 7).Unsat :=
  case_unsat 7 7 ws_7_7 cert_7_7 (by decide +kernel)

private def ws_8_8 : List (E982C.Shape 12 × ℕ) := [o0 (0,1) (0,2),
o0 (0,1) (0,3),
o0 (0,1) (0,4),
o0 (0,1) (0,5),
o0 (0,1) (0,6),
o0 (0,2) (0,3),
o0 (0,2) (0,4),
o0 (0,2) (0,5),
o0 (0,2) (0,6),
o0 (0,3) (0,4),
o0 (0,3) (0,5),
o0 (0,3) (0,6),
o0 (0,4) (0,5),
o0 (0,4) (0,6),
o0 (0,5) (0,6),
cl 0 [1,2,3,4,5,6]]
private def cert_8_8 : List (List (ℕ × Bool) × List ℕ) := [([(146,false)],[16,0]),
([(147,false)],[19,2]),
([(148,false)],[22,4]),
([(149,false)],[25,6]),
([(150,false)],[28,8]),
([(291,false)],[35,10]),
([(292,false)],[38,12]),
([(293,false)],[41,14]),
([(294,false)],[44,16]),
([(436,false)],[63,18]),
([(437,false)],[66,20]),
([(438,false)],[69,22]),
([(581,false)],[96,24]),
([(582,false)],[99,26]),
([(726,false)],[130,28]),
([],[14,13,12,11,10,9,8,7,6,5,4,3,2,1,0,30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem unsat_8_8 : (caseCnf 8 8).Unsat :=
  case_unsat 8 8 ws_8_8 cert_8_8 (by decide +kernel)

private def ws_9_9 : List (E982C.Shape 12 × ℕ) := [o0 (0,1) (0,2),
o0 (0,1) (0,3),
o0 (0,1) (0,4),
o0 (0,1) (0,5),
o0 (0,1) (0,6),
o0 (0,2) (0,3),
o0 (0,2) (0,4),
o0 (0,2) (0,5),
o0 (0,2) (0,6),
o0 (0,3) (0,4),
o0 (0,3) (0,5),
o0 (0,3) (0,6),
o0 (0,4) (0,5),
o0 (0,4) (0,6),
o0 (0,5) (0,6),
cl 0 [1,2,3,4,5,6]]
private def cert_9_9 : List (List (ℕ × Bool) × List ℕ) := [([(146,false)],[16,0]),
([(147,false)],[19,2]),
([(148,false)],[22,4]),
([(149,false)],[25,6]),
([(150,false)],[28,8]),
([(291,false)],[37,10]),
([(292,false)],[40,12]),
([(293,false)],[43,14]),
([(294,false)],[46,16]),
([(436,false)],[69,18]),
([(437,false)],[72,20]),
([(438,false)],[75,22]),
([(581,false)],[108,24]),
([(582,false)],[111,26]),
([(726,false)],[150,28]),
([],[14,13,12,11,10,9,8,7,6,5,4,3,2,1,0,30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem unsat_9_9 : (caseCnf 9 9).Unsat :=
  case_unsat 9 9 ws_9_9 cert_9_9 (by decide +kernel)

private def ws_10_10 : List (E982C.Shape 12 × ℕ) := [o0 (0,1) (0,2),
o0 (0,1) (0,3),
o0 (0,1) (0,4),
o0 (0,1) (0,5),
o0 (0,1) (0,6),
o0 (0,2) (0,3),
o0 (0,2) (0,4),
o0 (0,2) (0,5),
o0 (0,2) (0,6),
o0 (0,3) (0,4),
o0 (0,3) (0,5),
o0 (0,3) (0,6),
o0 (0,4) (0,5),
o0 (0,4) (0,6),
o0 (0,5) (0,6),
cl 0 [1,2,3,4,5,6]]
private def cert_10_10 : List (List (ℕ × Bool) × List ℕ) := [([(146,false)],[16,0]),
([(147,false)],[19,2]),
([(148,false)],[22,4]),
([(149,false)],[25,6]),
([(150,false)],[28,8]),
([(291,false)],[39,10]),
([(292,false)],[42,12]),
([(293,false)],[45,14]),
([(294,false)],[48,16]),
([(436,false)],[75,18]),
([(437,false)],[78,20]),
([(438,false)],[81,22]),
([(581,false)],[120,24]),
([(582,false)],[123,26]),
([(726,false)],[170,28]),
([],[14,13,12,11,10,9,8,7,6,5,4,3,2,1,0,30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem unsat_10_10 : (caseCnf 10 10).Unsat :=
  case_unsat 10 10 ws_10_10 cert_10_10 (by decide +kernel)

private def ws_11_11 : List (E982C.Shape 12 × ℕ) := [o0 (0,1) (0,2),
o0 (0,1) (0,3),
o0 (0,1) (0,4),
o0 (0,1) (0,5),
o0 (0,1) (0,6),
o0 (0,2) (0,3),
o0 (0,2) (0,4),
o0 (0,2) (0,5),
o0 (0,2) (0,6),
o0 (0,3) (0,4),
o0 (0,3) (0,5),
o0 (0,3) (0,6),
o0 (0,4) (0,5),
o0 (0,4) (0,6),
o0 (0,5) (0,6),
cl 0 [1,2,3,4,5,6]]
private def cert_11_11 : List (List (ℕ × Bool) × List ℕ) := [([(146,false)],[16,0]),
([(147,false)],[19,2]),
([(148,false)],[22,4]),
([(149,false)],[25,6]),
([(150,false)],[28,8]),
([(291,false)],[41,10]),
([(292,false)],[44,12]),
([(293,false)],[47,14]),
([(294,false)],[50,16]),
([(436,false)],[81,18]),
([(437,false)],[84,20]),
([(438,false)],[87,22]),
([(581,false)],[132,24]),
([(582,false)],[135,26]),
([(726,false)],[190,28]),
([],[14,13,12,11,10,9,8,7,6,5,4,3,2,1,0,30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem unsat_11_11 : (caseCnf 11 11).Unsat :=
  case_unsat 11 11 ws_11_11 cert_11_11 (by decide +kernel)

private def ws_1_2 : List (E982C.Shape 12 × ℕ) := [o0 (2,3) (0,2),
o0 (2,3) (2,4),
o0 (2,3) (2,5),
o0 (2,3) (2,6),
o0 (2,3) (2,7),
o0 (2,4) (0,2),
o0 (2,4) (2,5),
o0 (2,4) (2,6),
o0 (2,4) (2,7),
o0 (2,5) (0,2),
o0 (2,5) (2,6),
o0 (2,5) (2,7),
o0 (2,6) (0,2),
o0 (2,6) (2,7),
o0 (2,7) (0,2),
cl 2 [0,3,4,5,6,7]]
private def cert_1_2 : List (List (ℕ × Bool) × List ℕ) := [([(315,false)],[16,0]),
([(3916,false)],[19,2]),
([(3917,false)],[22,4]),
([(3918,false)],[25,6]),
([(3919,false)],[28,8]),
([(316,false)],[39,10]),
([(4061,false)],[42,12]),
([(4062,false)],[45,14]),
([(4063,false)],[48,16]),
([(317,false)],[75,18]),
([(4206,false)],[78,20]),
([(4207,false)],[81,22]),
([(318,false)],[120,24]),
([(4351,false)],[123,26]),
([(319,false)],[170,28]),
([],[14,9,5,2,0,13,12,11,10,8,7,6,4,3,1,30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem unsat_1_2 : (caseCnf 1 2).Unsat :=
  case_unsat 1 2 ws_1_2 cert_1_2 (by decide +kernel)

private def ws_1_3 : List (E982C.Shape 12 × ℕ) := [o0 (3,4) (0,3),
o0 (3,4) (3,5),
o0 (3,4) (3,6),
o0 (3,4) (3,7),
o0 (3,4) (3,8),
o0 (3,5) (0,3),
o0 (3,5) (3,6),
o0 (3,5) (3,7),
o0 (3,5) (3,8),
o0 (3,6) (0,3),
o0 (3,6) (3,7),
o0 (3,6) (3,8),
o0 (3,7) (0,3),
o0 (3,7) (3,8),
o0 (3,8) (0,3),
cl 3 [0,4,5,6,7,8]]
private def cert_1_3 : List (List (ℕ × Bool) × List ℕ) := [([(472,false)],[18,0]),
([(5801,false)],[21,2]),
([(5802,false)],[24,4]),
([(5803,false)],[27,6]),
([(5804,false)],[30,8]),
([(473,false)],[39,10]),
([(5946,false)],[42,12]),
([(5947,false)],[45,14]),
([(5948,false)],[48,16]),
([(474,false)],[71,18]),
([(6091,false)],[74,20]),
([(6092,false)],[77,22]),
([(475,false)],[110,24]),
([(6236,false)],[113,26]),
([(476,false)],[152,28]),
([],[14,9,5,2,0,13,12,11,10,8,7,6,4,3,1,30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem unsat_1_3 : (caseCnf 1 3).Unsat :=
  case_unsat 1 3 ws_1_3 cert_1_3 (by decide +kernel)

private def ws_1_4 : List (E982C.Shape 12 × ℕ) := [o0 (4,5) (0,4),
o0 (4,5) (4,6),
o0 (4,5) (4,7),
o0 (4,5) (4,8),
o0 (4,5) (4,9),
o0 (4,6) (0,4),
o0 (4,6) (4,7),
o0 (4,6) (4,8),
o0 (4,6) (4,9),
o0 (4,7) (0,4),
o0 (4,7) (4,8),
o0 (4,7) (4,9),
o0 (4,8) (0,4),
o0 (4,8) (4,9),
o0 (4,9) (0,4),
cl 4 [0,5,6,7,8,9]]
private def cert_1_4 : List (List (ℕ × Bool) × List ℕ) := [([(629,false)],[24,0]),
([(7686,false)],[27,2]),
([(7687,false)],[30,4]),
([(7688,false)],[33,6]),
([(7689,false)],[36,8]),
([(630,false)],[43,10]),
([(7831,false)],[46,12]),
([(7832,false)],[49,14]),
([(7833,false)],[52,16]),
([(631,false)],[71,18]),
([(7976,false)],[74,20]),
([(7977,false)],[77,22]),
([(632,false)],[104,24]),
([(8121,false)],[107,26]),
([(633,false)],[138,28]),
([],[14,9,5,2,0,13,12,11,10,8,7,6,4,3,1,30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem unsat_1_4 : (caseCnf 1 4).Unsat :=
  case_unsat 1 4 ws_1_4 cert_1_4 (by decide +kernel)

private def ws_1_5 : List (E982C.Shape 12 × ℕ) := [o0 (5,6) (0,5),
o0 (5,6) (5,7),
o0 (5,6) (5,8),
o0 (5,6) (5,9),
o0 (5,6) (5,10),
o0 (5,7) (0,5),
o0 (5,7) (5,8),
o0 (5,7) (5,9),
o0 (5,7) (5,10),
o0 (5,8) (0,5),
o0 (5,8) (5,9),
o0 (5,8) (5,10),
o0 (5,9) (0,5),
o0 (5,9) (5,10),
o0 (5,10) (0,5),
cl 5 [0,6,7,8,9,10]]
private def cert_1_5 : List (List (ℕ × Bool) × List ℕ) := [([(786,false)],[36,0]),
([(9571,false)],[39,2]),
([(9572,false)],[42,4]),
([(9573,false)],[45,6]),
([(9574,false)],[48,8]),
([(787,false)],[53,10]),
([(9716,false)],[56,12]),
([(9717,false)],[59,14]),
([(9718,false)],[62,16]),
([(788,false)],[77,18]),
([(9861,false)],[80,20]),
([(9862,false)],[83,22]),
([(789,false)],[104,24]),
([(10006,false)],[107,26]),
([(790,false)],[130,28]),
([],[14,9,5,2,0,13,12,11,10,8,7,6,4,3,1,30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem unsat_1_5 : (caseCnf 1 5).Unsat :=
  case_unsat 1 5 ws_1_5 cert_1_5 (by decide +kernel)

private def ws_1_6 : List (E982C.Shape 12 × ℕ) := [o0 (6,7) (0,6),
o0 (6,7) (6,8),
o0 (6,7) (6,9),
o0 (6,7) (6,10),
o0 (6,7) (6,11),
o0 (6,8) (0,6),
o0 (6,8) (6,9),
o0 (6,8) (6,10),
o0 (6,8) (6,11),
o0 (6,9) (0,6),
o0 (6,9) (6,10),
o0 (6,9) (6,11),
o0 (6,10) (0,6),
o0 (6,10) (6,11),
o0 (6,11) (0,6),
cl 6 [0,7,8,9,10,11]]
private def cert_1_6 : List (List (ℕ × Bool) × List ℕ) := [([(943,false)],[56,0]),
([(11456,false)],[59,2]),
([(11457,false)],[62,4]),
([(11458,false)],[65,6]),
([(11459,false)],[68,8]),
([(944,false)],[71,10]),
([(11601,false)],[74,12]),
([(11602,false)],[77,14]),
([(11603,false)],[80,16]),
([(945,false)],[91,18]),
([(11746,false)],[94,20]),
([(11747,false)],[97,22]),
([(946,false)],[112,24]),
([(11891,false)],[115,26]),
([(947,false)],[130,28]),
([],[14,9,5,2,0,13,12,11,10,8,7,6,4,3,1,30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem unsat_1_6 : (caseCnf 1 6).Unsat :=
  case_unsat 1 6 ws_1_6 cert_1_6 (by decide +kernel)

private def ws_1_7 : List (E982C.Shape 12 × ℕ) := [o0 (1,2) (1,3),
o0 (1,2) (1,4),
o0 (1,2) (1,5),
o0 (1,2) (1,6),
o0 (1,2) (1,7),
o0 (1,3) (1,4),
o0 (1,3) (1,5),
o0 (1,3) (1,6),
o0 (1,3) (1,7),
o0 (1,4) (1,5),
o0 (1,4) (1,6),
o0 (1,4) (1,7),
o0 (1,5) (1,6),
o0 (1,5) (1,7),
o0 (1,6) (1,7),
cl 1 [2,3,4,5,6,7]]
private def cert_1_7 : List (List (ℕ × Bool) × List ℕ) := [([(2031,false)],[16,0]),
([(2032,false)],[19,2]),
([(2033,false)],[22,4]),
([(2034,false)],[25,6]),
([(2035,false)],[28,8]),
([(2176,false)],[31,10]),
([(2177,false)],[34,12]),
([(2178,false)],[37,14]),
([(2179,false)],[40,16]),
([(2321,false)],[51,18]),
([(2322,false)],[54,20]),
([(2323,false)],[57,22]),
([(2466,false)],[72,24]),
([(2467,false)],[75,26]),
([(2611,false)],[90,28]),
([],[14,13,12,11,10,9,8,7,6,5,4,3,2,1,0,30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem unsat_1_7 : (caseCnf 1 7).Unsat :=
  case_unsat 1 7 ws_1_7 cert_1_7 (by decide +kernel)

private def ws_1_8 : List (E982C.Shape 12 × ℕ) := [o0 (1,2) (1,3),
o0 (1,2) (1,4),
o0 (1,2) (1,5),
o0 (1,2) (1,6),
o0 (1,2) (1,7),
o0 (1,3) (1,4),
o0 (1,3) (1,5),
o0 (1,3) (1,6),
o0 (1,3) (1,7),
o0 (1,4) (1,5),
o0 (1,4) (1,6),
o0 (1,4) (1,7),
o0 (1,5) (1,6),
o0 (1,5) (1,7),
o0 (1,6) (1,7),
cl 1 [2,3,4,5,6,7]]
private def cert_1_8 : List (List (ℕ × Bool) × List ℕ) := [([(2031,false)],[16,0]),
([(2032,false)],[19,2]),
([(2033,false)],[22,4]),
([(2034,false)],[25,6]),
([(2035,false)],[28,8]),
([(2176,false)],[33,10]),
([(2177,false)],[36,12]),
([(2178,false)],[39,14]),
([(2179,false)],[42,16]),
([(2321,false)],[57,18]),
([(2322,false)],[60,20]),
([(2323,false)],[63,22]),
([(2466,false)],[84,24]),
([(2467,false)],[87,26]),
([(2611,false)],[110,28]),
([],[14,13,12,11,10,9,8,7,6,5,4,3,2,1,0,30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem unsat_1_8 : (caseCnf 1 8).Unsat :=
  case_unsat 1 8 ws_1_8 cert_1_8 (by decide +kernel)

private def ws_1_9 : List (E982C.Shape 12 × ℕ) := [o0 (1,2) (1,3),
o0 (1,2) (1,4),
o0 (1,2) (1,5),
o0 (1,2) (1,6),
o0 (1,2) (1,7),
o0 (1,3) (1,4),
o0 (1,3) (1,5),
o0 (1,3) (1,6),
o0 (1,3) (1,7),
o0 (1,4) (1,5),
o0 (1,4) (1,6),
o0 (1,4) (1,7),
o0 (1,5) (1,6),
o0 (1,5) (1,7),
o0 (1,6) (1,7),
cl 1 [2,3,4,5,6,7]]
private def cert_1_9 : List (List (ℕ × Bool) × List ℕ) := [([(2031,false)],[16,0]),
([(2032,false)],[19,2]),
([(2033,false)],[22,4]),
([(2034,false)],[25,6]),
([(2035,false)],[28,8]),
([(2176,false)],[35,10]),
([(2177,false)],[38,12]),
([(2178,false)],[41,14]),
([(2179,false)],[44,16]),
([(2321,false)],[63,18]),
([(2322,false)],[66,20]),
([(2323,false)],[69,22]),
([(2466,false)],[96,24]),
([(2467,false)],[99,26]),
([(2611,false)],[130,28]),
([],[14,13,12,11,10,9,8,7,6,5,4,3,2,1,0,30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem unsat_1_9 : (caseCnf 1 9).Unsat :=
  case_unsat 1 9 ws_1_9 cert_1_9 (by decide +kernel)

private def ws_1_10 : List (E982C.Shape 12 × ℕ) := [o0 (1,2) (1,3),
o0 (1,2) (1,4),
o0 (1,2) (1,5),
o0 (1,2) (1,6),
o0 (1,2) (1,7),
o0 (1,3) (1,4),
o0 (1,3) (1,5),
o0 (1,3) (1,6),
o0 (1,3) (1,7),
o0 (1,4) (1,5),
o0 (1,4) (1,6),
o0 (1,4) (1,7),
o0 (1,5) (1,6),
o0 (1,5) (1,7),
o0 (1,6) (1,7),
cl 1 [2,3,4,5,6,7]]
private def cert_1_10 : List (List (ℕ × Bool) × List ℕ) := [([(2031,false)],[16,0]),
([(2032,false)],[19,2]),
([(2033,false)],[22,4]),
([(2034,false)],[25,6]),
([(2035,false)],[28,8]),
([(2176,false)],[37,10]),
([(2177,false)],[40,12]),
([(2178,false)],[43,14]),
([(2179,false)],[46,16]),
([(2321,false)],[69,18]),
([(2322,false)],[72,20]),
([(2323,false)],[75,22]),
([(2466,false)],[108,24]),
([(2467,false)],[111,26]),
([(2611,false)],[150,28]),
([],[14,13,12,11,10,9,8,7,6,5,4,3,2,1,0,30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem unsat_1_10 : (caseCnf 1 10).Unsat :=
  case_unsat 1 10 ws_1_10 cert_1_10 (by decide +kernel)

private def ws_2_4 : List (E982C.Shape 12 × ℕ) := [o0 (4,5) (0,4),
o0 (4,5) (4,6),
o0 (4,5) (4,7),
o0 (4,5) (4,8),
o0 (4,5) (4,9),
o0 (4,6) (0,4),
o0 (4,6) (4,7),
o0 (4,6) (4,8),
o0 (4,6) (4,9),
o0 (4,7) (0,4),
o0 (4,7) (4,8),
o0 (4,7) (4,9),
o0 (4,8) (0,4),
o0 (4,8) (4,9),
o0 (4,9) (0,4),
cl 4 [0,5,6,7,8,9]]
private def cert_2_4 : List (List (ℕ × Bool) × List ℕ) := [([(629,false)],[20,0]),
([(7686,false)],[23,2]),
([(7687,false)],[26,4]),
([(7688,false)],[29,6]),
([(7689,false)],[32,8]),
([(630,false)],[39,10]),
([(7831,false)],[42,12]),
([(7832,false)],[45,14]),
([(7833,false)],[48,16]),
([(631,false)],[67,18]),
([(7976,false)],[70,20]),
([(7977,false)],[73,22]),
([(632,false)],[100,24]),
([(8121,false)],[103,26]),
([(633,false)],[134,28]),
([],[14,9,5,2,0,13,12,11,10,8,7,6,4,3,1,30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem unsat_2_4 : (caseCnf 2 4).Unsat :=
  case_unsat 2 4 ws_2_4 cert_2_4 (by decide +kernel)

private def ws_2_5 : List (E982C.Shape 12 × ℕ) := [o0 (5,6) (0,5),
o0 (5,6) (5,7),
o0 (5,6) (5,8),
o0 (5,6) (5,9),
o0 (5,6) (5,10),
o0 (5,7) (0,5),
o0 (5,7) (5,8),
o0 (5,7) (5,9),
o0 (5,7) (5,10),
o0 (5,8) (0,5),
o0 (5,8) (5,9),
o0 (5,8) (5,10),
o0 (5,9) (0,5),
o0 (5,9) (5,10),
o0 (5,10) (0,5),
cl 5 [0,6,7,8,9,10]]
private def cert_2_5 : List (List (ℕ × Bool) × List ℕ) := [([(786,false)],[26,0]),
([(9571,false)],[29,2]),
([(9572,false)],[32,4]),
([(9573,false)],[35,6]),
([(9574,false)],[38,8]),
([(787,false)],[43,10]),
([(9716,false)],[46,12]),
([(9717,false)],[49,14]),
([(9718,false)],[52,16]),
([(788,false)],[67,18]),
([(9861,false)],[70,20]),
([(9862,false)],[73,22]),
([(789,false)],[94,24]),
([(10006,false)],[97,26]),
([(790,false)],[120,28]),
([],[14,9,5,2,0,13,12,11,10,8,7,6,4,3,1,30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem unsat_2_5 : (caseCnf 2 5).Unsat :=
  case_unsat 2 5 ws_2_5 cert_2_5 (by decide +kernel)

private def ws_2_6 : List (E982C.Shape 12 × ℕ) := [o0 (6,7) (0,6),
o0 (6,7) (6,8),
o0 (6,7) (6,9),
o0 (6,7) (6,10),
o0 (6,7) (6,11),
o0 (6,8) (0,6),
o0 (6,8) (6,9),
o0 (6,8) (6,10),
o0 (6,8) (6,11),
o0 (6,9) (0,6),
o0 (6,9) (6,10),
o0 (6,9) (6,11),
o0 (6,10) (0,6),
o0 (6,10) (6,11),
o0 (6,11) (0,6),
cl 6 [0,7,8,9,10,11]]
private def cert_2_6 : List (List (ℕ × Bool) × List ℕ) := [([(943,false)],[38,0]),
([(11456,false)],[41,2]),
([(11457,false)],[44,4]),
([(11458,false)],[47,6]),
([(11459,false)],[50,8]),
([(944,false)],[53,10]),
([(11601,false)],[56,12]),
([(11602,false)],[59,14]),
([(11603,false)],[62,16]),
([(945,false)],[73,18]),
([(11746,false)],[76,20]),
([(11747,false)],[79,22]),
([(946,false)],[94,24]),
([(11891,false)],[97,26]),
([(947,false)],[112,28]),
([],[14,9,5,2,0,13,12,11,10,8,7,6,4,3,1,30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem unsat_2_6 : (caseCnf 2 6).Unsat :=
  case_unsat 2 6 ws_2_6 cert_2_6 (by decide +kernel)

private def ws_2_8 : List (E982C.Shape 12 × ℕ) := [o0 (2,3) (2,4),
o0 (2,3) (2,5),
o0 (2,3) (2,6),
o0 (2,3) (2,7),
o0 (2,3) (2,8),
o0 (2,4) (2,5),
o0 (2,4) (2,6),
o0 (2,4) (2,7),
o0 (2,4) (2,8),
o0 (2,5) (2,6),
o0 (2,5) (2,7),
o0 (2,5) (2,8),
o0 (2,6) (2,7),
o0 (2,6) (2,8),
o0 (2,7) (2,8),
cl 2 [3,4,5,6,7,8]]
private def cert_2_8 : List (List (ℕ × Bool) × List ℕ) := [([(3916,false)],[18,0]),
([(3917,false)],[21,2]),
([(3918,false)],[24,4]),
([(3919,false)],[27,6]),
([(3920,false)],[30,8]),
([(4061,false)],[33,10]),
([(4062,false)],[36,12]),
([(4063,false)],[39,14]),
([(4064,false)],[42,16]),
([(4206,false)],[53,18]),
([(4207,false)],[56,20]),
([(4208,false)],[59,22]),
([(4351,false)],[74,24]),
([(4352,false)],[77,26]),
([(4496,false)],[92,28]),
([],[14,13,12,11,10,9,8,7,6,5,4,3,2,1,0,30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem unsat_2_8 : (caseCnf 2 8).Unsat :=
  case_unsat 2 8 ws_2_8 cert_2_8 (by decide +kernel)

private def ws_2_9 : List (E982C.Shape 12 × ℕ) := [o0 (2,3) (2,4),
o0 (2,3) (2,5),
o0 (2,3) (2,6),
o0 (2,3) (2,7),
o0 (2,3) (2,8),
o0 (2,4) (2,5),
o0 (2,4) (2,6),
o0 (2,4) (2,7),
o0 (2,4) (2,8),
o0 (2,5) (2,6),
o0 (2,5) (2,7),
o0 (2,5) (2,8),
o0 (2,6) (2,7),
o0 (2,6) (2,8),
o0 (2,7) (2,8),
cl 2 [3,4,5,6,7,8]]
private def cert_2_9 : List (List (ℕ × Bool) × List ℕ) := [([(3916,false)],[18,0]),
([(3917,false)],[21,2]),
([(3918,false)],[24,4]),
([(3919,false)],[27,6]),
([(3920,false)],[30,8]),
([(4061,false)],[35,10]),
([(4062,false)],[38,12]),
([(4063,false)],[41,14]),
([(4064,false)],[44,16]),
([(4206,false)],[59,18]),
([(4207,false)],[62,20]),
([(4208,false)],[65,22]),
([(4351,false)],[86,24]),
([(4352,false)],[89,26]),
([(4496,false)],[112,28]),
([],[14,13,12,11,10,9,8,7,6,5,4,3,2,1,0,30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem unsat_2_9 : (caseCnf 2 9).Unsat :=
  case_unsat 2 9 ws_2_9 cert_2_9 (by decide +kernel)

private def ws_3_6 : List (E982C.Shape 12 × ℕ) := [o0 (6,7) (0,6),
o0 (6,7) (6,8),
o0 (6,7) (6,9),
o0 (6,7) (6,10),
o0 (6,7) (6,11),
o0 (6,8) (0,6),
o0 (6,8) (6,9),
o0 (6,8) (6,10),
o0 (6,8) (6,11),
o0 (6,9) (0,6),
o0 (6,9) (6,10),
o0 (6,9) (6,11),
o0 (6,10) (0,6),
o0 (6,10) (6,11),
o0 (6,11) (0,6),
cl 6 [0,7,8,9,10,11]]
private def cert_3_6 : List (List (ℕ × Bool) × List ℕ) := [([(943,false)],[32,0]),
([(11456,false)],[35,2]),
([(11457,false)],[38,4]),
([(11458,false)],[41,6]),
([(11459,false)],[44,8]),
([(944,false)],[47,10]),
([(11601,false)],[50,12]),
([(11602,false)],[53,14]),
([(11603,false)],[56,16]),
([(945,false)],[67,18]),
([(11746,false)],[70,20]),
([(11747,false)],[73,22]),
([(946,false)],[88,24]),
([(11891,false)],[91,26]),
([(947,false)],[106,28]),
([],[14,9,5,2,0,13,12,11,10,8,7,6,4,3,1,30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem unsat_3_6 : (caseCnf 3 6).Unsat :=
  case_unsat 3 6 ws_3_6 cert_3_6 (by decide +kernel)

end E982Cap

theorem OMA.solution : OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.H2 := by
  intro bc hbc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hbc
  rcases hbc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E982Cap.unsat_1_1
  · exact E982Cap.unsat_2_2
  · exact E982Cap.unsat_3_3
  · exact E982Cap.unsat_4_4
  · exact E982Cap.unsat_5_5
  · exact E982Cap.unsat_6_6
  · exact E982Cap.unsat_7_7
  · exact E982Cap.unsat_8_8
  · exact E982Cap.unsat_9_9
  · exact E982Cap.unsat_10_10
  · exact E982Cap.unsat_11_11
  · exact E982Cap.unsat_1_2
  · exact E982Cap.unsat_1_3
  · exact E982Cap.unsat_1_4
  · exact E982Cap.unsat_1_5
  · exact E982Cap.unsat_1_6
  · exact E982Cap.unsat_1_7
  · exact E982Cap.unsat_1_8
  · exact E982Cap.unsat_1_9
  · exact E982Cap.unsat_1_10
  · exact E982Cap.unsat_2_4
  · exact E982Cap.unsat_2_5
  · exact E982Cap.unsat_2_6
  · exact E982Cap.unsat_2_8
  · exact E982Cap.unsat_2_9
  · exact E982Cap.unsat_3_6
