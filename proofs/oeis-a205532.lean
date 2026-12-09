import OMAStatements.S_oeis_a205532
import Mathlib

namespace OMA.Aux5532

open Polynomial OMA.S_oeis_a205532

lemma frob {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (y : ZMod p)
    (hy : (y ^ 2 - 4) ^ (p / 2) = -1) :
    ((X + 2 : (ZMod p)[X]) ^ (p + 1)) %ₘ (X ^ 2 - C y * X + 1) = C (5 + 2 * y) := by
  have hmon : (X ^ 2 - C y * X + 1 : (ZMod p)[X]).Monic := by monicity!
  have hdeg : (X ^ 2 - C y * X + 1 : (ZMod p)[X]).degree = 2 := by compute_degree!
  have hodd : p = 2 * (p / 2) + 1 := by
    have := (hp.out.odd_of_ne_two hp2)
    rcases this with ⟨k, hk⟩
    omega
  set f : (ZMod p)[X] := X ^ 2 - C y * X + 1 with hf
  have hα : (AdjoinRoot.root f) ^ 2 - AdjoinRoot.of f y * AdjoinRoot.root f + 1 = 0 := by
    have := AdjoinRoot.mk_self (f := f)
    simpa [hf, map_add, map_sub, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] using this
  set α := AdjoinRoot.root f with hαdef
  set c := AdjoinRoot.of f y with hc
  have e1 : expand (ZMod p) p (2 : (ZMod p)[X]) = 2 := map_ofNat _ 2
  have e2 : AdjoinRoot.mk f (2 : (ZMod p)[X]) = 2 := map_ofNat _ 2
  have e3 : AdjoinRoot.of f (4 : ZMod p) = 4 := map_ofNat _ 4
  have e4 : AdjoinRoot.of f (5 : ZMod p) = 5 := map_ofNat _ 5
  have e5 : AdjoinRoot.of f (2 : ZMod p) = 2 := map_ofNat _ 2
  have hXp : AdjoinRoot.mk f ((X + 2) ^ p) = α ^ p + 2 := by
    rw [← ZMod.expand_card, map_add, expand_X, e1, map_add, map_pow, AdjoinRoot.mk_X, e2]
  have hβp : AdjoinRoot.mk f ((2 * X - C y) ^ p) = 2 * α ^ p - c := by
    rw [← ZMod.expand_card, map_sub, map_mul, e1, expand_X, expand_C, map_sub, map_mul, e2,
      map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
  have hβ2 : (2 * α - c) ^ 2 = AdjoinRoot.of f (y ^ 2 - 4) := by
    rw [map_sub, map_pow, e3]
    linear_combination 4 * hα
  have hβ : (2 * α - c) ^ p = -(2 * α - c) := by
    rw [congrArg (fun n => (2 * α - c) ^ n) hodd, pow_succ, pow_mul, hβ2, ← map_pow, hy]
    simp
  have hβ' : (2 * α - c) ^ p = 2 * α ^ p - c := by
    rw [← hβp, map_pow, map_sub, map_mul, e2, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
  have hp0 : ((p : ℕ) : AdjoinRoot f) = 0 := by
    rw [← map_natCast (AdjoinRoot.of f) p, ZMod.natCast_self, map_zero]
  have hp0' : (2 * ((p / 2 : ℕ) : AdjoinRoot f) + 1 : AdjoinRoot f) = 0 := by
    have := congrArg (Nat.cast : ℕ → AdjoinRoot f) hodd
    push_cast at this
    rw [← this]
    exact hp0
  have hαp : α ^ p = c - α := by
    have e : (2 : AdjoinRoot f) * (α ^ p - (c - α)) = 0 := by
      linear_combination hβ'.symm.trans hβ
    linear_combination (((p / 2 : ℕ) : AdjoinRoot f) + 1) * e - (α ^ p - (c - α)) * hp0'
  have key : AdjoinRoot.mk f ((X + 2) ^ (p + 1)) = AdjoinRoot.mk f (C (5 + 2 * y)) := by
    rw [pow_succ, map_mul, hXp, hαp, map_add, AdjoinRoot.mk_X, e2, AdjoinRoot.mk_C, map_add,
      map_mul, e4, e5]
    linear_combination (-1 : AdjoinRoot f) * hα
  rw [AdjoinRoot.mk_eq_mk] at key
  rw [modByMonic_eq_of_dvd_sub hmon key, (modByMonic_eq_self_iff hmon).mpr]
  rw [hdeg]
  exact lt_of_le_of_lt degree_C_le (by norm_num)

end OMA.Aux5532

namespace OMA.Aux5532

open Polynomial OMA.S_oeis_a205532

lemma kron_odd {p : ℕ} (hp2 : p ≠ 2) (D : ℤ) : kron D p = jacobiSym D p := by
  simp [kron, hp2]

lemma test_iff {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (y : ℕ) :
    test p y ↔ jacobiSym ((y : ℤ) ^ 2 - 4) p = -1 := by
  constructor
  · intro h
    have := h.1
    rwa [kron_odd hp2] at this
  · intro h
    have hl : legendreSym p ((y : ℤ) ^ 2 - 4) = -1 := by
      rw [jacobiSym.legendreSym.to_jacobiSym]
      exact h
    have he := legendreSym.eq_pow p ((y : ℤ) ^ 2 - 4)
    rw [hl] at he
    push_cast at he
    refine ⟨by rw [kron_odd hp2]; exact h, frob hp2 _ he.symm, ?_⟩
    have h2 := frob hp2 (-(y : ZMod p)) (by rw [neg_sq]; exact he.symm)
    rw [show (X ^ 2 + C (y : ZMod p) * X + 1 : (ZMod p)[X]) =
      X ^ 2 - C (-(y : ZMod p)) * X + 1 by rw [C_neg]; ring, h2]
    congr 1
    ring

lemma jac_iff {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (D : ℤ) (N : ℕ)
    (hDN : (D : ZMod p) = (N : ZMod p)) : jacobiSym D p = -1 ↔ N ^ (p / 2) % p = p - 1 := by
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  have he := legendreSym.eq_pow p D
  rw [hDN] at he
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have hm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp1, ZMod.natCast_self]
    simp
  have hlt : p - 1 < p := by omega
  constructor
  · intro h
    rw [h] at he
    have : ((N ^ (p / 2) : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
      push_cast
      rw [hm1, ← he]
      simp
    rw [ZMod.natCast_eq_natCast_iff'] at this
    rw [this, Nat.mod_eq_of_lt hlt]
  · intro h
    have hc : ((N ^ (p / 2) : ℕ) : ZMod p) = -1 := by
      rw [← ZMod.natCast_mod, h, hm1]
    push_cast at hc
    rw [hc] at he
    have h3 : Fact (2 < p) := ⟨by have := hp.out.two_le; omega⟩
    by_cases h0 : (D : ZMod p) = 0
    · have hz := (legendreSym.eq_zero_iff p D).mpr h0
      rw [hz] at he
      simp at he
    · rcases legendreSym.eq_one_or_neg_one p h0 with h1 | h1
      · rw [h1] at he
        exact absurd he.symm (by simpa using ZMod.neg_one_ne_one (n := p))
      · exact h1

lemma nf_spec {P : ℕ → Prop} (inst : DecidablePred P) (h : ∃ n, P n) :
    P (@Nat.find P inst h) := @Nat.find_spec P inst h

lemma nf_min' {P : ℕ → Prop} (inst : DecidablePred P) (h : ∃ n, P n) {m : ℕ} (hm : P m) :
    @Nat.find P inst h ≤ m := @Nat.find_min' P inst h m hm

lemma nf_eq_iff {P : ℕ → Prop} (inst : DecidablePred P) (h : ∃ n, P n) {m : ℕ} :
    @Nat.find P inst h = m ↔ P m ∧ ∀ n < m, ¬ P n := by
  let _ := inst
  exact Nat.find_eq_iff h

lemma a_le_self (n : ℕ) : a205535 n ≤ n := by
  unfold a205535
  split_ifs with h
  · exact_mod_cast (nf_spec _ h).1
  · omega

lemma a_le (n v : ℕ) (hv : v ≤ n) (ht : test n v) : 0 ≤ a205535 n ∧ a205535 n ≤ v := by
  unfold a205535
  rw [dif_pos (show ∃ y, y ≤ n ∧ test n y from ⟨v, hv, ht⟩)]
  exact ⟨by positivity, by exact_mod_cast nf_min' _ _ (show v ≤ n ∧ test n v from ⟨hv, ht⟩)⟩

lemma a_eq (n v : ℕ) (hv : v ≤ n) (ht : test n v) (hmin : ∀ y < v, ¬ test n y) :
    a205535 n = v := by
  unfold a205535
  rw [dif_pos (show ∃ y, y ≤ n ∧ test n y from ⟨v, hv, ht⟩)]
  congr 1
  rw [nf_eq_iff]
  exact ⟨⟨hv, ht⟩, fun y hy h => hmin y hy h.2⟩

def LS (p : ℕ) : Set ℕ :=
  {k : ℕ | 1 ≤ k ∧ (jacobiSym (k : ℤ) p = -1 ∨ jacobiSym (-(k : ℤ)) p = -1)}

lemma L_def (p : ℕ) : leastNonres p = sInf (LS p) := rfl

lemma L_le (p k : ℕ) (hk : 1 ≤ k)
    (h : jacobiSym (k : ℤ) p = -1 ∨ jacobiSym (-(k : ℤ)) p = -1) : leastNonres p ≤ k := by
  rw [L_def]
  exact Nat.sInf_le (show k ∈ LS p from ⟨hk, h⟩)

lemma L_eq (p v : ℕ) (hv : 1 ≤ v) (h : jacobiSym (v : ℤ) p = -1 ∨ jacobiSym (-(v : ℤ)) p = -1)
    (hmin : ∀ k, 1 ≤ k → k < v → ¬ (jacobiSym (k : ℤ) p = -1 ∨ jacobiSym (-(k : ℤ)) p = -1)) :
    leastNonres p = v := by
  rw [L_def]
  apply le_antisymm (Nat.sInf_le (show v ∈ LS p from ⟨hv, h⟩))
  apply le_csInf ⟨v, (show v ∈ LS p from ⟨hv, h⟩)⟩
  rintro k ⟨hk1, hk⟩
  by_contra hlt
  push Not at hlt
  exact hmin k hk1 hlt hk

lemma L_spec (p : ℕ) (h : ∃ k : ℕ, 1 ≤ k ∧ jacobiSym (k : ℤ) p = -1) :
    1 ≤ leastNonres p ∧
    (jacobiSym (leastNonres p : ℤ) p = -1 ∨ jacobiSym (-(leastNonres p : ℤ)) p = -1) ∧
    ∀ k, 1 ≤ k → k < leastNonres p →
      ¬ (jacobiSym (k : ℤ) p = -1 ∨ jacobiSym (-(k : ℤ)) p = -1) := by
  obtain ⟨k, hk1, hk⟩ := h
  have hne : (LS p).Nonempty := ⟨k, (show k ∈ LS p from ⟨hk1, Or.inl hk⟩)⟩
  have hmem := Nat.sInf_mem hne
  rw [L_def]
  refine ⟨hmem.1, hmem.2, fun j hj1 hjlt hj => ?_⟩
  exact Nat.notMem_of_lt_sInf hjlt (show j ∈ LS p from ⟨hj1, hj⟩)

def nrA (q y : ℕ) : Bool := (y * y + 4 * q - 4) ^ (q / 2) % q == q - 1
def nrL (q k : ℕ) : Bool := k ^ (q / 2) % q == q - 1 || (k * (q - 1)) ^ (q / 2) % q == q - 1

lemma nrA_iff {q : ℕ} [hq : Fact q.Prime] (hq2 : q ≠ 2) (y : ℕ) :
    jacobiSym ((y : ℤ) ^ 2 - 4) q = -1 ↔ nrA q y = true := by
  rw [jac_iff hq2 _ (y * y + 4 * q - 4)]
  · simp [nrA]
  · have := hq.out.one_lt
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [ZMod.natCast_self]
    ring

lemma nrL_iff {q : ℕ} [hq : Fact q.Prime] (hq2 : q ≠ 2) (k : ℕ) :
    (jacobiSym (k : ℤ) q = -1 ∨ jacobiSym (-(k : ℤ)) q = -1) ↔ nrL q k = true := by
  have := hq.out.one_lt
  rw [jac_iff hq2 _ k (by simp), jac_iff hq2 _ (k * (q - 1))]
  · simp [nrL]
  · rw [Nat.cast_mul, Nat.cast_sub (by omega), ZMod.natCast_self]
    push_cast
    ring

end OMA.Aux5532

namespace OMA.Aux5532

open Polynomial OMA.S_oeis_a205532

def sf (q : ℕ) : Bool := (List.range 32).any (fun m => 2 ≤ m && m < q && q % m == 0)
def BA (q : ℕ) : ℕ := if q < 13 then 1 else if q < 61 then 3 else if q < 109 then 5 else 6
def BL (q : ℕ) : ℕ :=
  if q < 5 then 1 else if q < 17 then 2 else if q < 73 then 3 else if q < 241 then 5 else 7
def chkA : Bool := (List.range 1009).all (fun q => q < 3 || q % 2 == 0 || sf q ||
  (List.range (BA q + 1)).any (fun y => nrA q y))
def chkL : Bool := (List.range 1009).all (fun q => q < 3 || q % 2 == 0 || sf q ||
  (List.range (BL q)).any (fun k => nrL q (k + 1)))
def exA (p v : ℕ) : Bool := nrA p v && (List.range v).all (fun y => !nrA p y)
def exL (p v : ℕ) : Bool := nrL p v && (List.range (v - 1)).all (fun k => !nrL p (k + 1))

theorem chkA_true : chkA = true := by decide +kernel
theorem chkL_true : chkL = true := by decide +kernel

lemma sf_false {q : ℕ} (hq : q.Prime) : sf q = false := by
  cases h : sf q
  · rfl
  · exfalso
    unfold sf at h
    rw [List.any_eq_true] at h
    obtain ⟨m, _, hm⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
    obtain ⟨⟨h2, hmq⟩, hmod⟩ := hm
    rcases hq.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

lemma odd_prime_facts {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : 3 ≤ q ∧ q % 2 = 1 := by
  have := hq.two_le
  have ho := hq.odd_of_ne_two hq2
  rcases ho with ⟨k, hk⟩
  omega

lemma chkA_spec {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hlt : q < 1009) :
    ∃ y, y ≤ BA q ∧ nrA q y = true := by
  have h := chkA_true
  unfold chkA at h
  rw [List.all_eq_true] at h
  have h' := h q (List.mem_range.mpr hlt)
  obtain ⟨h3, hodd⟩ := odd_prime_facts hq hq2
  simp only [sf_false hq, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.any_eq_true, List.mem_range] at h'
  rcases h' with (h1 | h1) | ⟨y, hy, hy'⟩
  · omega
  · omega
  · exact ⟨y, by omega, hy'⟩

lemma chkL_spec {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hlt : q < 1009) :
    ∃ k, k < BL q ∧ nrL q (k + 1) = true := by
  have h := chkL_true
  unfold chkL at h
  rw [List.all_eq_true] at h
  have h' := h q (List.mem_range.mpr hlt)
  obtain ⟨h3, hodd⟩ := odd_prime_facts hq hq2
  simp only [sf_false hq, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.any_eq_true, List.mem_range] at h'
  rcases h' with (h1 | h1) | ⟨y, hy, hy'⟩
  · omega
  · omega
  · exact ⟨y, hy, hy'⟩

lemma exA_spec {p v : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hv : v ≤ p) (h : exA p v = true) :
    a205535 p = v := by
  unfold exA at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  obtain ⟨h1, h2⟩ := h
  apply a_eq p v hv ((test_iff hp2 v).mpr ((nrA_iff hp2 v).mpr h1))
  intro y hy ht
  have := h2 y hy
  rw [test_iff hp2, nrA_iff hp2] at ht
  rw [this] at ht
  exact absurd ht (by decide)

lemma exL_spec {p v : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hv : 1 ≤ v) (h : exL p v = true) :
    leastNonres p = v := by
  unfold exL at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  obtain ⟨h1, h2⟩ := h
  apply L_eq p v hv ((nrL_iff hp2 v).mpr h1)
  intro k hk1 hkv hk
  have := h2 (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at this
  rw [nrL_iff hp2, this] at hk
  exact absurd hk (by decide)

lemma aBound {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hlt : q < 1009) :
    0 ≤ a205535 q ∧ a205535 q ≤ BA q := by
  obtain ⟨y, hy, hny⟩ := chkA_spec hq hq2 hlt
  have := Fact.mk hq
  have ht := (test_iff hq2 y).mpr ((nrA_iff hq2 y).mpr hny)
  have h3 := (odd_prime_facts hq hq2).1
  have hyq : y ≤ q := by
    unfold BA at hy
    split_ifs at hy <;> omega
  obtain ⟨h0, h1⟩ := a_le q y hyq ht
  exact ⟨h0, h1.trans (by exact_mod_cast hy)⟩

lemma LBound {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hlt : q < 1009) :
    leastNonres q ≤ BL q := by
  obtain ⟨k, hk, hnk⟩ := chkL_spec hq hq2 hlt
  have := Fact.mk hq
  exact (L_le q (k + 1) (by omega) ((nrL_iff hq2 (k + 1)).mpr hnk)).trans (by omega)

lemma ex13 : exA 13 3 = true := by decide +kernel
lemma ex61 : exA 61 5 = true := by decide +kernel
lemma ex109 : exA 109 6 = true := by decide +kernel
lemma ex1009 : exA 1009 9 = true := by decide +kernel
lemma exl3 : exL 3 1 = true := by decide +kernel
lemma exl5 : exL 5 2 = true := by decide +kernel
lemma exl17 : exL 17 3 = true := by decide +kernel
lemma exl73 : exL 73 5 = true := by decide +kernel
lemma exl241 : exL 241 7 = true := by decide +kernel
lemma exl1009 : exL 1009 11 = true := by decide +kernel

lemma a13 : a205535 13 = 3 := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  exact exA_spec (by norm_num) (by norm_num) ex13
lemma a61 : a205535 61 = 5 := by
  have : Fact (Nat.Prime 61) := ⟨by norm_num⟩
  exact exA_spec (by norm_num) (by norm_num) ex61
lemma a109 : a205535 109 = 6 := by
  have : Fact (Nat.Prime 109) := ⟨by norm_num⟩
  exact exA_spec (by norm_num) (by norm_num) ex109
lemma a1009 : a205535 1009 = 9 := by
  have : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
  exact exA_spec (by norm_num) (by norm_num) ex1009
lemma l3 : leastNonres 3 = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact exL_spec (by norm_num) (by norm_num) exl3
lemma l5 : leastNonres 5 = 2 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact exL_spec (by norm_num) (by norm_num) exl5
lemma l17 : leastNonres 17 = 3 := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  exact exL_spec (by norm_num) (by norm_num) exl17
lemma l73 : leastNonres 73 = 5 := by
  have : Fact (Nat.Prime 73) := ⟨by norm_num⟩
  exact exL_spec (by norm_num) (by norm_num) exl73
lemma l241 : leastNonres 241 = 7 := by
  have : Fact (Nat.Prime 241) := ⟨by norm_num⟩
  exact exL_spec (by norm_num) (by norm_num) exl241
lemma l1009 : leastNonres 1009 = 11 := by
  have : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
  exact exL_spec (by norm_num) (by norm_num) exl1009

lemma two_eq_zero_poly : (2 : (ZMod 2)[X]) = 0 := by
  rw [show (2 : (ZMod 2)[X]) = C 2 from (map_ofNat C 2).symm,
    show (2 : ZMod 2) = 0 from rfl, map_zero]

lemma a2 : a205535 2 = 1 := by
  have hmon : (X ^ 2 - C ((1 : ℕ) : ZMod 2) * X + 1 : (ZMod 2)[X]).Monic := by monicity!
  have hmon2 : (X ^ 2 + C ((1 : ℕ) : ZMod 2) * X + 1 : (ZMod 2)[X]).Monic := by monicity!
  have hd1 : (X ^ 2 - C ((1 : ℕ) : ZMod 2) * X + 1 : (ZMod 2)[X]).degree = 2 := by
    compute_degree!
  have hd2 : (X ^ 2 + C ((1 : ℕ) : ZMod 2) * X + 1 : (ZMod 2)[X]).degree = 2 := by
    compute_degree!
  apply a_eq 2 1 (by norm_num)
  · refine ⟨by decide +kernel, ?_, ?_⟩
    · rw [show (5 + 2 * ((1 : ℕ) : ZMod 2)) = 1 from rfl, map_one]
      have hdv : (X ^ 2 - C ((1 : ℕ) : ZMod 2) * X + 1 : (ZMod 2)[X]) ∣
          (X + 2) ^ (2 + 1) - 1 := by
        refine Dvd.intro (X + 1) ?_
        simp only [Nat.cast_one, map_one]
        linear_combination (-(3 * X ^ 2 + 6 * X + 3) : (ZMod 2)[X]) * two_eq_zero_poly
      rw [modByMonic_eq_of_dvd_sub hmon hdv, (modByMonic_eq_self_iff hmon).mpr]
      rw [hd1, degree_one]
      norm_num
    · rw [show (5 - 2 * ((1 : ℕ) : ZMod 2)) = 1 from rfl, map_one]
      have hdv : (X ^ 2 + C ((1 : ℕ) : ZMod 2) * X + 1 : (ZMod 2)[X]) ∣
          (X + 2) ^ (2 + 1) - 1 := by
        refine Dvd.intro (X + 1) ?_
        simp only [Nat.cast_one, map_one]
        linear_combination (-(2 * X ^ 2 + 5 * X + 3) : (ZMod 2)[X]) * two_eq_zero_poly
      rw [modByMonic_eq_of_dvd_sub hmon2 hdv, (modByMonic_eq_self_iff hmon2).mpr]
      rw [hd2, degree_one]
      norm_num
  · intro y hy ht
    have : y = 0 := by omega
    subst this
    exact absurd ht.1 (by decide +kernel)

end OMA.Aux5532

namespace OMA.Aux5532

open OMA.S_oeis_a205532

lemma J_pm {q : ℕ} [hq : Fact q.Prime] (a : ℤ) (ha : (a : ZMod q) ≠ 0) :
    jacobiSym a q = 1 ∨ jacobiSym a q = -1 := by
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  exact legendreSym.eq_one_or_neg_one q ha

lemma Jm1_pm {q : ℕ} [hq : Fact q.Prime] : jacobiSym (-1) q = 1 ∨ jacobiSym (-1) q = -1 :=
  J_pm (-1) (by push_cast; exact neg_ne_zero.mpr one_ne_zero)

lemma J_nat_pm {q : ℕ} [hq : Fact q.Prime] (k : ℕ) (hk1 : 1 ≤ k) (hkq : k < q) :
    jacobiSym (k : ℤ) q = 1 ∨ jacobiSym (k : ℤ) q = -1 := by
  apply J_pm
  push_cast
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd (by omega) h
  omega

structure Good (q n : ℕ) : Prop where
  one : jacobiSym (-1) q = 1
  n1 : 1 ≤ n
  nq : n < q
  jn : jacobiSym (n : ℤ) q = -1
  min : ∀ k, 1 ≤ k → k < n → jacobiSym (k : ℤ) q ≠ -1

lemma good_res {q n : ℕ} [hq : Fact q.Prime] (hg : Good q n) (m : ℤ) (hm0 : m ≠ 0)
    (hlo : -(n : ℤ) < m) (hhi : m < n) : jacobiSym m q = 1 := by
  have hpos : ∀ k : ℕ, 1 ≤ k → k < n → jacobiSym (k : ℤ) q = 1 := by
    intro k hk1 hkn
    rcases J_nat_pm (q := q) k hk1 (by have := hg.nq; omega) with h | h
    · exact h
    · exact absurd h (hg.min k hk1 hkn)
  rcases lt_or_gt_of_ne hm0 with hneg | hpos'
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = -m := ⟨(-m).toNat, Int.toNat_of_nonneg (by omega)⟩
    have e : m = -1 * (k : ℤ) := by rw [hk]; ring
    rw [e, jacobiSym.mul_left, hg.one, hpos k (by omega) (by omega), one_mul]
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = m := ⟨m.toNat, Int.toNat_of_nonneg (by omega)⟩
    rw [← hk]
    exact hpos k (by omega) (by omega)

lemma good_of {q : ℕ} [hq : Fact q.Prime] (hq2 : q ≠ 2) (h1 : jacobiSym (-1) q = 1) :
    Good q (leastNonres q) := by
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod q)
    (by rw [ZMod.ringChar_zmod_n]; exact hq2)
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha (IsSquare.zero)
  have hk : ((a.val : ℕ) : ZMod q) = a := ZMod.natCast_zmod_val a
  have hk1 : 1 ≤ a.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero a).mpr ha0)
  have hkq : a.val < q := ZMod.val_lt a
  have hJk : jacobiSym ((a.val : ℕ) : ℤ) q = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff]
    push_cast
    rw [hk]
    exact ha
  obtain ⟨hL1, hLmem, hLmin⟩ := L_spec q ⟨a.val, hk1, hJk⟩
  have hLk := L_le q a.val hk1 (Or.inl hJk)
  have hJneg : ∀ j : ℕ, jacobiSym (-(j : ℤ)) q = jacobiSym (j : ℤ) q := by
    intro j
    rw [show (-(j : ℤ)) = -1 * j by ring, jacobiSym.mul_left, h1, one_mul]
  refine ⟨h1, hL1, by omega, ?_, fun j hj1 hjn hj => hLmin j hj1 hjn (Or.inl hj)⟩
  rcases hLmem with h | h
  · exact h
  · rwa [hJneg] at h

lemma a_big {q n : ℕ} [hq : Fact q.Prime] (hq2 : q ≠ 2) (hg : Good q n) (hn5 : 5 ≤ n) :
    a205535 q = ((n - 2 : ℕ) : ℤ) := by
  have hnq := hg.nq
  apply a_eq q (n - 2) (by omega)
  · rw [test_iff hq2]
    have e : (((n - 2 : ℕ) : ℤ)) ^ 2 - 4 = ((n - 4 : ℕ) : ℤ) * (n : ℤ) := by
      push_cast [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 4 ≤ n)]
      ring
    rw [e, jacobiSym.mul_left, good_res hg _ (by omega) (by omega) (by omega), hg.jn]
    norm_num
  · intro y hy ht
    rw [test_iff hq2] at ht
    by_cases hy2 : y = 2
    · subst hy2
      norm_num [jacobiSym.zero_left hq.out.one_lt] at ht
    · have e : ((y : ℤ)) ^ 2 - 4 = ((y : ℤ) - 2) * ((y : ℤ) + 2) := by ring
      rw [e, jacobiSym.mul_left, good_res hg _ (by omega) (by omega) (by omega),
        good_res hg _ (by omega) (by omega) (by omega)] at ht
      norm_num at ht

lemma a_small {q n : ℕ} [hq : Fact q.Prime] (hq2 : q ≠ 2) (hq7 : 7 ≤ q) (hg : Good q n)
    (hn5 : n < 5) : 0 ≤ a205535 q ∧ a205535 q ≤ 6 := by
  have hJ1 : jacobiSym 1 q = 1 := jacobiSym.one_left q
  have hn1 := hg.n1
  have hjn := hg.jn
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with h | h | h | h
  · exfalso
    rw [h] at hjn
    norm_num [hJ1] at hjn
  · rw [h] at hjn
    have hJ2 : jacobiSym 2 q = -1 := by exact_mod_cast hjn
    have ht : test q 6 := by
      rw [test_iff hq2]
      have e : ((6 : ℕ) : ℤ) ^ 2 - 4 = 2 * (2 * (2 * (2 * 2))) := by norm_num
      rw [e]
      simp only [jacobiSym.mul_left, hJ2]
      norm_num
    obtain ⟨h0, h1⟩ := a_le q 6 (by omega) ht
    exact ⟨h0, by exact_mod_cast h1⟩
  · rw [h] at hjn
    have hJ3 : jacobiSym 3 q = -1 := by exact_mod_cast hjn
    have ht : test q 1 := by
      rw [test_iff hq2]
      have e : ((1 : ℕ) : ℤ) ^ 2 - 4 = -1 * 3 := by norm_num
      rw [e, jacobiSym.mul_left, hg.one, hJ3]
      norm_num
    obtain ⟨h0, h1⟩ := a_le q 1 (by omega) ht
    exact ⟨h0, by push_cast at h1; omega⟩
  · exfalso
    have hJ2 : jacobiSym 2 q = 1 :=
      good_res hg 2 (by norm_num) (by rw [h]; norm_num) (by rw [h]; norm_num)
    rw [h] at hjn
    have e : ((4 : ℕ) : ℤ) = 2 * 2 := by norm_num
    rw [e, jacobiSym.mul_left, hJ2] at hjn
    norm_num at hjn

lemma neg_case {q : ℕ} [hq : Fact q.Prime] (hq2 : q ≠ 2) (hm : jacobiSym (-1) q = -1) :
    a205535 q = 0 ∧ leastNonres q = 1 := by
  have h3 := (odd_prime_facts hq.out hq2).1
  constructor
  · have ht : test q 0 := by
      rw [test_iff hq2]
      have e : ((0 : ℕ) : ℤ) ^ 2 - 4 = -1 * (2 * 2) := by norm_num
      rw [e, jacobiSym.mul_left, jacobiSym.mul_left, hm]
      rcases J_nat_pm (q := q) 2 (by norm_num) (by omega) with h | h
      · push_cast at h
        rw [h]
        norm_num
      · push_cast at h
        rw [h]
        norm_num
    exact_mod_cast a_eq q 0 (by omega) ht (fun y hy => absurd hy (by omega))
  · apply L_eq q 1 le_rfl (Or.inr (by push_cast; exact hm))
    intro k hk1 hk
    omega

end OMA.Aux5532

namespace OMA.Aux5532

open OMA.S_oeis_a205532

lemma belowA (r : ℕ) (v : ℤ) (hr : r ≤ 1009) (h1 : 1 < v)
    (hBA : ∀ q, 3 ≤ q → q < r → (BA q : ℤ) < v) :
    ∀ q, q.Prime → q < r → a205535 q < v := by
  intro q hq hqr
  by_cases hq2 : q = 2
  · subst hq2
    rw [a2]
    exact h1
  · obtain ⟨_, hb⟩ := aBound hq hq2 (by omega)
    exact lt_of_le_of_lt hb (hBA q (odd_prime_facts hq hq2).1 hqr)

lemma belowL (r v : ℕ) (hr : r ≤ 1009) (hBL : ∀ q, 3 ≤ q → q < r → BL q < v) :
    ∀ q, q.Prime → q ≠ 2 → q < r → leastNonres q < v := by
  intro q hq hq2 hqr
  exact lt_of_le_of_lt (LBound hq hq2 (by omega)) (hBL q (odd_prime_facts hq hq2).1 hqr)

lemma recA_small (p : ℕ) (hp : p ≤ 1009) :
    IsRecord p ↔ (p = 2 ∨ p = 13 ∨ p = 61 ∨ p = 109 ∨ p = 1009) := by
  constructor
  · rintro ⟨hpp, hrec⟩
    by_contra hne
    have hp2 : p ≠ 2 := fun h => hne (Or.inl h)
    have hlt : p < 1009 := by omega
    obtain ⟨_, hpb⟩ := aBound hpp hp2 hlt
    have h3 := (odd_prime_facts hpp hp2).1
    unfold BA at hpb
    by_cases c1 : p < 13
    · have := hrec 2 Nat.prime_two (by omega)
      rw [a2] at this
      rw [if_pos c1] at hpb
      push_cast at hpb
      omega
    by_cases c2 : p < 61
    · have := hrec 13 (by norm_num) (by omega)
      rw [a13] at this
      rw [if_neg c1, if_pos c2] at hpb
      push_cast at hpb
      omega
    by_cases c3 : p < 109
    · have := hrec 61 (by norm_num) (by omega)
      rw [a61] at this
      rw [if_neg c1, if_neg c2, if_pos c3] at hpb
      push_cast at hpb
      omega
    · have := hrec 109 (by norm_num) (by omega)
      rw [a109] at this
      rw [if_neg c1, if_neg c2, if_neg c3] at hpb
      push_cast at hpb
      omega
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨Nat.prime_two, fun q hq hlt => absurd hq.two_le (by omega)⟩
    · refine ⟨by norm_num, ?_⟩
      rw [a13]
      exact belowA 13 3 (by norm_num) (by norm_num)
        (fun q h3 hq => by unfold BA; split_ifs; norm_num)
    · refine ⟨by norm_num, ?_⟩
      rw [a61]
      exact belowA 61 5 (by norm_num) (by norm_num)
        (fun q h3 hq => by unfold BA; split_ifs <;> norm_num)
    · refine ⟨by norm_num, ?_⟩
      rw [a109]
      exact belowA 109 6 (by norm_num) (by norm_num)
        (fun q h3 hq => by unfold BA; split_ifs <;> norm_num)
    · refine ⟨by norm_num, ?_⟩
      rw [a1009]
      exact belowA 1009 9 (by norm_num) (by norm_num)
        (fun q h3 hq => by unfold BA; split_ifs <;> norm_num)

lemma recL_small (p : ℕ) (hp : p ≤ 1009) :
    IsA102295 p ↔ (p = 3 ∨ p = 5 ∨ p = 17 ∨ p = 73 ∨ p = 241 ∨ p = 1009) := by
  constructor
  · rintro ⟨hpp, hp2, hrec⟩
    by_contra hne
    obtain ⟨h3, hodd⟩ := odd_prime_facts hpp hp2
    have hlt : p < 1009 := by omega
    have hpb := LBound hpp hp2 hlt
    unfold BL at hpb
    by_cases c1 : p < 5
    · omega
    by_cases c2 : p < 17
    · have := hrec 5 (by norm_num) (by norm_num) (by omega)
      rw [l5] at this
      rw [if_neg c1, if_pos c2] at hpb
      omega
    by_cases c3 : p < 73
    · have := hrec 17 (by norm_num) (by norm_num) (by omega)
      rw [l17] at this
      rw [if_neg c1, if_neg c2, if_pos c3] at hpb
      omega
    by_cases c4 : p < 241
    · have := hrec 73 (by norm_num) (by norm_num) (by omega)
      rw [l73] at this
      rw [if_neg c1, if_neg c2, if_neg c3, if_pos c4] at hpb
      omega
    · have := hrec 241 (by norm_num) (by norm_num) (by omega)
      rw [l241] at this
      rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4] at hpb
      omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨by norm_num, by norm_num, fun q hq hq2 hlt =>
        absurd (odd_prime_facts hq hq2).1 (by omega)⟩
    · refine ⟨by norm_num, by norm_num, ?_⟩
      rw [l5]
      exact belowL 5 2 (by norm_num) (fun q h3 hq => by unfold BL; split_ifs; omega)
    · refine ⟨by norm_num, by norm_num, ?_⟩
      rw [l17]
      exact belowL 17 3 (by norm_num) (fun q h3 hq => by unfold BL; split_ifs <;> omega)
    · refine ⟨by norm_num, by norm_num, ?_⟩
      rw [l73]
      exact belowL 73 5 (by norm_num) (fun q h3 hq => by unfold BL; split_ifs <;> omega)
    · refine ⟨by norm_num, by norm_num, ?_⟩
      rw [l241]
      exact belowL 241 7 (by norm_num) (fun q h3 hq => by unfold BL; split_ifs <;> omega)
    · refine ⟨by norm_num, by norm_num, ?_⟩
      rw [l1009]
      exact belowL 1009 11 (by norm_num) (fun q h3 hq => by unfold BL; split_ifs <;> omega)

lemma aLe9 (q : ℕ) (hq : q.Prime) (h : q ≤ 1009) : a205535 q ≤ 9 := by
  by_cases hq2 : q = 2
  · subst hq2
    rw [a2]
    norm_num
  by_cases h1009 : q = 1009
  · subst h1009
    rw [a1009]
  · obtain ⟨_, hb⟩ := aBound hq hq2 (by omega)
    have : BA q ≤ 6 := by unfold BA; split_ifs <;> omega
    omega

lemma LLe11 (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (h : q ≤ 1009) : leastNonres q ≤ 11 := by
  by_cases h1009 : q = 1009
  · subst h1009
    rw [l1009]
  · have hb := LBound hq hq2 (by omega)
    have : BL q ≤ 7 := by unfold BL; split_ifs <;> omega
    omega

lemma big_iff (p : ℕ) (hp : 1009 < p) : IsRecord p ↔ IsA102295 p := by
  constructor
  · rintro ⟨hpp, hrec⟩
    have hp2 : p ≠ 2 := by omega
    have : Fact p.Prime := ⟨hpp⟩
    have h10 : 9 < a205535 p := by
      have := hrec 1009 (by norm_num) hp
      rwa [a1009] at this
    have hone : jacobiSym (-1) p = 1 := by
      rcases Jm1_pm (q := p) with h | h
      · exact h
      · have := (neg_case hp2 h).1
        omega
    have hg := good_of hp2 hone
    have hn5 : 5 ≤ leastNonres p := by
      by_contra h
      push Not at h
      have := (a_small hp2 (by omega) hg h).2
      omega
    have hap := a_big hp2 hg hn5
    have hn12 : 12 ≤ leastNonres p := by
      rw [hap] at h10
      omega
    refine ⟨hpp, hp2, fun q hq hq2 hqp => ?_⟩
    by_cases hq1009 : q ≤ 1009
    · have := LLe11 q hq hq2 hq1009
      omega
    · have : Fact q.Prime := ⟨hq⟩
      rcases Jm1_pm (q := q) with h | h
      · have hgq := good_of hq2 h
        by_cases hm5 : 5 ≤ leastNonres q
        · have haq := a_big hq2 hgq hm5
          have := hrec q hq hqp
          rw [haq, hap] at this
          omega
        · omega
      · rw [(neg_case hq2 h).2]
        omega
  · rintro ⟨hpp, hp2, hL⟩
    have : Fact p.Prime := ⟨hpp⟩
    have h11 : 11 < leastNonres p := by
      have := hL 1009 (by norm_num) (by norm_num) hp
      rwa [l1009] at this
    have hone : jacobiSym (-1) p = 1 := by
      rcases Jm1_pm (q := p) with h | h
      · exact h
      · have := (neg_case hp2 h).2
        omega
    have hg := good_of hp2 hone
    have hap := a_big hp2 hg (by omega)
    refine ⟨hpp, fun q hq hqp => ?_⟩
    rw [hap]
    by_cases hq1009 : q ≤ 1009
    · have := aLe9 q hq hq1009
      omega
    · have hq2 : q ≠ 2 := by omega
      have : Fact q.Prime := ⟨hq⟩
      rcases Jm1_pm (q := q) with h | h
      · have hgq := good_of hq2 h
        have hlt := hL q hq hq2 hqp
        by_cases hm5 : 5 ≤ leastNonres q
        · rw [a_big hq2 hgq hm5]
          omega
        · have := (a_small hq2 (by omega) hgq (by omega)).2
          omega
      · rw [(neg_case hq2 h).1]
        omega

lemma nth_char (P : ℕ → Prop) [DecidablePred P] (k : ℕ) :
    (P (Nat.nth P k) ∧ Nat.count P (Nat.nth P k) = k) ∨
      (Nat.nth P k = 0 ∧ ∀ n, P n → Nat.count P n ≠ k) := by
  by_cases h : ∀ hf : (Set.ofPred P).Finite, k < hf.toFinset.card
  · exact Or.inl ⟨Nat.nth_mem k h, Nat.count_nth h⟩
  · right
    push Not at h
    obtain ⟨hf, hle⟩ := h
    have h0 := Nat.nth_of_card_le hf hle
    refine ⟨h0, fun n hn hc => ?_⟩
    have := Nat.nth_count hn
    rw [hc, h0] at this
    subst this
    rw [Nat.count_zero] at hc
    subst hc
    have hmem : 0 ∈ hf.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact hn
    have := Finset.card_pos.mpr ⟨0, hmem⟩
    omega

end OMA.Aux5532

open OMA.Aux5532 OMA.S_oeis_a205532 in
theorem OMA.solution : type_of% @OMA.S_oeis_a205532.main := by
  classical
  intro k hk
  have hPQ : ∀ n, 1009 ≤ n → (IsRecord n ↔ IsA102295 n) := by
    intro n hn
    rcases eq_or_lt_of_le hn with h | h
    · subst h
      rw [recA_small 1009 le_rfl, recL_small 1009 le_rfl]
      simp
    · exact big_iff n h
  have hcP : Nat.count IsRecord 1009 = 4 := by
    rw [Nat.count_eq_card_filter_range]
    have : (Finset.range 1009).filter IsRecord = {2, 13, 61, 109} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hr⟩
        have := (recA_small x (by omega)).mp hr
        omega
      · intro hx
        exact ⟨by omega, (recA_small x (by omega)).mpr (by omega)⟩
    rw [this]
    decide
  have hcQ : Nat.count IsA102295 1009 = 5 := by
    rw [Nat.count_eq_card_filter_range]
    have : (Finset.range 1009).filter IsA102295 = {3, 5, 17, 73, 241} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hr⟩
        have := (recL_small x (by omega)).mp hr
        omega
      · intro hx
        exact ⟨by omega, (recL_small x (by omega)).mpr (by omega)⟩
    rw [this]
    decide
  have hcnt : ∀ n, 1009 ≤ n → Nat.count IsA102295 n = Nat.count IsRecord n + 1 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [hcP, hcQ]
    | succ n hn ih =>
      rw [Nat.count_succ, Nat.count_succ, ih]
      by_cases h : IsRecord n
      · rw [if_pos h, if_pos ((hPQ n hn).mp h)]
      · rw [if_neg h, if_neg (fun h' => h ((hPQ n hn).mpr h'))]
  have hbigP : ∀ n, IsRecord n → 4 ≤ Nat.count IsRecord n → 1009 ≤ n := by
    intro n hn hc
    by_contra hlt
    push Not at hlt
    have h1 := Nat.count_succ IsRecord n
    rw [if_pos hn] at h1
    have h2 := Nat.count_monotone IsRecord (show n + 1 ≤ 1009 by omega)
    omega
  have hbigQ : ∀ n, IsA102295 n → 5 ≤ Nat.count IsA102295 n → 1009 ≤ n := by
    intro n hn hc
    by_contra hlt
    push Not at hlt
    have h1 := Nat.count_succ IsA102295 n
    rw [if_pos hn] at h1
    have h2 := Nat.count_monotone IsA102295 (show n + 1 ≤ 1009 by omega)
    omega
  rcases nth_char IsRecord k with ⟨hP, hc⟩ | ⟨h0, hno⟩
  · have hn := hbigP _ hP (by omega)
    have hQ := (hPQ _ hn).mp hP
    have hcq : Nat.count IsA102295 (Nat.nth IsRecord k) = k + 1 := by
      rw [hcnt _ hn, hc]
    rw [← hcq, Nat.nth_count hQ]
  · rcases nth_char IsA102295 (k + 1) with ⟨hQ, hc⟩ | ⟨h0', _⟩
    · exfalso
      have hm := hbigQ _ hQ (by omega)
      have hP := (hPQ _ hm).mpr hQ
      apply hno _ hP
      have := hcnt _ hm
      omega
    · rw [h0, h0']
