import OMAStatements.S_mo_264513
import Mathlib


namespace G23x
open Polynomial

def g1 {K : Type*} [Field K] (x : K) : K := x^11 + x^9 + x^7 + x^6 + x^5 + x + 1

def elt {K : Type*} [Field K] (z : K) (n : ℕ) : K := ∑ i : Fin 11, if n.testBit i then z ^ (i : ℕ) else 0

theorem elt_xor {K : Type*} [Field K] [CharP K 2] (z : K) (m n : ℕ) :
    elt z (m ^^^ n) = elt z m + elt z n := by
  unfold elt; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Nat.testBit_xor]; cases m.testBit i <;> cases n.testBit i <;> simp [CharTwo.add_self_eq_zero]

theorem zmod23 {K : Type*} [Field K] (z : K) (hz : IsPrimitiveRoot z 23) (n : ℕ) : z ^ (n % 23) = z ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 23, pow_add, pow_mul, hz.pow_eq_one, one_pow, one_mul]

theorem li {K : Type*} [Field K] [CharP K 2] (z : K) (hz : IsPrimitiveRoot z 23) (n : ℕ) (hn : n < 2048)
    (h : elt z n = 0) : n = 0 := by
  have hf : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set p : K[X] := ∑ i : Fin 11, C (if n.testBit i then (1:K) else 0) * X ^ (i:ℕ) with hp
  have hdeg : p.natDegree < Fintype.card (Fin 11) := by
    simp only [Fintype.card_fin]
    have : p.natDegree ≤ 10 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i _
      exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    omega
  have hinj : Function.Injective (fun k : Fin 11 => z ^ (2 ^ (k:ℕ) % 23)) := by
    intro a b hab
    have := hz.pow_inj (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) hab
    exact (by decide : ∀ a b : Fin 11, 2 ^ (a:ℕ) % 23 = 2 ^ (b:ℕ) % 23 → a = b) a b this
  have heval : ∀ k : Fin 11, p.eval (z ^ (2 ^ (k:ℕ) % 23)) = 0 := by
    intro k
    rw [zmod23 z hz, hp, eval_finsetSum]
    have : (elt z n) ^ (2 ^ (k:ℕ)) = 0 := by rw [h]; exact zero_pow (by positivity)
    refine Eq.trans ?_ this
    rw [elt, sum_pow_char_pow]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs
    · simp [← pow_mul, mul_comm]
    · simp
  have p0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hinj heval hdeg
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  by_cases hi : i < 11
  · have := congrArg (fun q => q.coeff i) p0
    simp only [hp, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single ⟨i, hi⟩] at this
    · by_contra hb; simp [hb] at this
    · intro b _ hb; rw [if_neg]; intro e; exact hb (Fin.ext e.symm)
    · simp
  · refine Nat.testBit_lt_two_pow (lt_of_lt_of_le hn ?_)
    calc (2048:ℕ) = 2 ^ 11 := by norm_num
      _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)

def V : Fin 23 → ℕ := ![1,2,4,8,16,32,64,128,256,512,1024,739,1478,367,734,1468,411,822,1644,1595,1685,1993,1393]

theorem tab0 {K : Type*} [Field K] [CharP K 2] (z : K) : z ^ 0 = elt z 1 := by
  simp only [elt, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.testBit]; norm_num; (try simp only [Nat.reduceShiftRight, Nat.reduceMod]); (try norm_num)

theorem tab1 {K : Type*} [Field K] [CharP K 2] (z : K) : z ^ 1 = elt z 2 := by
  simp only [elt, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.testBit]; norm_num; (try simp only [Nat.reduceShiftRight, Nat.reduceMod]); (try norm_num)

theorem tab2 {K : Type*} [Field K] [CharP K 2] (z : K) : z ^ 2 = elt z 4 := by
  simp only [elt, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.testBit]; norm_num; (try simp only [Nat.reduceShiftRight, Nat.reduceMod]); (try norm_num)

theorem tab3 {K : Type*} [Field K] [CharP K 2] (z : K) : z ^ 3 = elt z 8 := by
  simp only [elt, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.testBit]; norm_num; (try simp only [Nat.reduceShiftRight, Nat.reduceMod]); (try norm_num)

theorem tab4 {K : Type*} [Field K] [CharP K 2] (z : K) : z ^ 4 = elt z 16 := by
  simp only [elt, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.testBit]; norm_num; (try simp only [Nat.reduceShiftRight, Nat.reduceMod]); (try norm_num)

theorem tab5 {K : Type*} [Field K] [CharP K 2] (z : K) : z ^ 5 = elt z 32 := by
  simp only [elt, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.testBit]; norm_num; (try simp only [Nat.reduceShiftRight, Nat.reduceMod]); (try norm_num)

theorem tab6 {K : Type*} [Field K] [CharP K 2] (z : K) : z ^ 6 = elt z 64 := by
  simp only [elt, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.testBit]; norm_num; (try simp only [Nat.reduceShiftRight, Nat.reduceMod]); (try norm_num)

theorem tab7 {K : Type*} [Field K] [CharP K 2] (z : K) : z ^ 7 = elt z 128 := by
  simp only [elt, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.testBit]; norm_num; (try simp only [Nat.reduceShiftRight, Nat.reduceMod]); (try norm_num)

theorem tab8 {K : Type*} [Field K] [CharP K 2] (z : K) : z ^ 8 = elt z 256 := by
  simp only [elt, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.testBit]; norm_num; (try simp only [Nat.reduceShiftRight, Nat.reduceMod]); (try norm_num)

theorem tab9 {K : Type*} [Field K] [CharP K 2] (z : K) : z ^ 9 = elt z 512 := by
  simp only [elt, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.testBit]; norm_num; (try simp only [Nat.reduceShiftRight, Nat.reduceMod]); (try norm_num)

theorem tab10 {K : Type*} [Field K] [CharP K 2] (z : K) : z ^ 10 = elt z 1024 := by
  simp only [elt, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.testBit]; norm_num; (try simp only [Nat.reduceShiftRight, Nat.reduceMod]); (try norm_num)

theorem tab11 {K : Type*} [Field K] [CharP K 2] (z : K) (hg : g1 z = 0) : z ^ 11 = elt z 739 := by
  have h2 : (2:K) = 0 := CharTwo.two_eq_zero
  unfold g1 at hg
  simp only [elt, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.testBit]; norm_num; (try simp only [Nat.reduceShiftRight, Nat.reduceMod]); (try norm_num)
  linear_combination (1) * hg + ((-1)*z^9 + (-1)*z^7 + (-1)*z^6 + (-1)*z^5 + (-1)*z + (-1)*1) * h2

theorem tab12 {K : Type*} [Field K] [CharP K 2] (z : K) (hg : g1 z = 0) : z ^ 12 = elt z 1478 := by
  have h2 : (2:K) = 0 := CharTwo.two_eq_zero
  unfold g1 at hg
  simp only [elt, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.testBit]; norm_num; (try simp only [Nat.reduceShiftRight, Nat.reduceMod]); (try norm_num)
  linear_combination (z) * hg + ((-1)*z^10 + (-1)*z^8 + (-1)*z^7 + (-1)*z^6 + (-1)*z^2 + (-1)*z) * h2

theorem tab13 {K : Type*} [Field K] [CharP K 2] (z : K) (hg : g1 z = 0) : z ^ 13 = elt z 367 := by
  have h2 : (2:K) = 0 := CharTwo.two_eq_zero
  unfold g1 at hg
  simp only [elt, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.testBit]; norm_num; (try simp only [Nat.reduceShiftRight, Nat.reduceMod]); (try norm_num)
  linear_combination (z^2 + (-1)*1) * hg + ((-1)*z^8 + (-1)*z^3 + (-1)*z^2) * h2

theorem tab14 {K : Type*} [Field K] [CharP K 2] (z : K) (hg : g1 z = 0) : z ^ 14 = elt z 734 := by
  have h2 : (2:K) = 0 := CharTwo.two_eq_zero
  unfold g1 at hg
  simp only [elt, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.testBit]; norm_num; (try simp only [Nat.reduceShiftRight, Nat.reduceMod]); (try norm_num)
  linear_combination (z^3 + (-1)*z) * hg + ((-1)*z^9 + (-1)*z^4 + (-1)*z^3) * h2

theorem tab15 {K : Type*} [Field K] [CharP K 2] (z : K) (hg : g1 z = 0) : z ^ 15 = elt z 1468 := by
  have h2 : (2:K) = 0 := CharTwo.two_eq_zero
  unfold g1 at hg
  simp only [elt, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.testBit]; norm_num; (try simp only [Nat.reduceShiftRight, Nat.reduceMod]); (try norm_num)
  linear_combination (z^4 + (-1)*z^2) * hg + ((-1)*z^10 + (-1)*z^5 + (-1)*z^4) * h2

theorem tab16 {K : Type*} [Field K] [CharP K 2] (z : K) (hg : g1 z = 0) : z ^ 16 = elt z 411 := by
  have h2 : (2:K) = 0 := CharTwo.two_eq_zero
  unfold g1 at hg
  simp only [elt, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.testBit]; norm_num; (try simp only [Nat.reduceShiftRight, Nat.reduceMod]); (try norm_num)
  linear_combination (z^5 + (-1)*z^3 + (-1)*1) * hg + (z^9) * h2

theorem tab17 {K : Type*} [Field K] [CharP K 2] (z : K) (hg : g1 z = 0) : z ^ 17 = elt z 822 := by
  have h2 : (2:K) = 0 := CharTwo.two_eq_zero
  unfold g1 at hg
  simp only [elt, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.testBit]; norm_num; (try simp only [Nat.reduceShiftRight, Nat.reduceMod]); (try norm_num)
  linear_combination (z^6 + (-1)*z^4 + (-1)*z) * hg + (z^10) * h2

theorem tab18 {K : Type*} [Field K] [CharP K 2] (z : K) (hg : g1 z = 0) : z ^ 18 = elt z 1644 := by
  have h2 : (2:K) = 0 := CharTwo.two_eq_zero
  unfold g1 at hg
  simp only [elt, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.testBit]; norm_num; (try simp only [Nat.reduceShiftRight, Nat.reduceMod]); (try norm_num)
  linear_combination (z^7 + (-1)*z^5 + (-1)*z^2 + (2)*1) * hg + ((-1)*z^9 + (-1)*z^7 + (-1)*z^6 + (-1)*z^5 + (-1)*z + (-1)*1) * h2

theorem tab19 {K : Type*} [Field K] [CharP K 2] (z : K) (hg : g1 z = 0) : z ^ 19 = elt z 1595 := by
  have h2 : (2:K) = 0 := CharTwo.two_eq_zero
  unfold g1 at hg
  simp only [elt, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.testBit]; norm_num; (try simp only [Nat.reduceShiftRight, Nat.reduceMod]); (try norm_num)
  linear_combination (z^8 + (-1)*z^6 + (-1)*z^3 + (2)*z + 1) * hg + ((-1)*z^10 + (-1)*z^9 + (-1)*z^8 + (-1)*z^7 + (-1)*z^6 + (-1)*z^5 + (-1)*z^2 + (-2)*z + (-1)*1) * h2

theorem tab20 {K : Type*} [Field K] [CharP K 2] (z : K) (hg : g1 z = 0) : z ^ 20 = elt z 1685 := by
  have h2 : (2:K) = 0 := CharTwo.two_eq_zero
  unfold g1 at hg
  simp only [elt, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.testBit]; norm_num; (try simp only [Nat.reduceShiftRight, Nat.reduceMod]); (try norm_num)
  linear_combination (z^9 + (-1)*z^7 + (-1)*z^4 + (2)*z^2 + z + (-1)*1) * hg + ((-1)*z^10 + (-1)*z^9 + (-1)*z^8 + (-1)*z^7 + z^5 + (-1)*z^3 + (-2)*z^2) * h2

theorem tab21 {K : Type*} [Field K] [CharP K 2] (z : K) (hg : g1 z = 0) : z ^ 21 = elt z 1993 := by
  have h2 : (2:K) = 0 := CharTwo.two_eq_zero
  unfold g1 at hg
  simp only [elt, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.testBit]; norm_num; (try simp only [Nat.reduceShiftRight, Nat.reduceMod]); (try norm_num)
  linear_combination (z^10 + (-1)*z^8 + (-1)*z^5 + (2)*z^3 + z^2 + (-1)*z + (-1)*1) * hg + ((-1)*z^10 + (-1)*z^9 + (-1)*z^8 + z^6 + z^5 + (-1)*z^4 + (-2)*z^3 + z) * h2

theorem tab22 {K : Type*} [Field K] [CharP K 2] (z : K) (hg : g1 z = 0) : z ^ 22 = elt z 1393 := by
  have h2 : (2:K) = 0 := CharTwo.two_eq_zero
  unfold g1 at hg
  simp only [elt, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.testBit]; norm_num; (try simp only [Nat.reduceShiftRight, Nat.reduceMod]); (try norm_num)
  linear_combination (z^11 + (-1)*z^9 + (-1)*z^6 + (2)*z^4 + z^3 + (-1)*z^2 + (-1)*z + (-1)*1) * hg + ((-1)*z^10 + (2)*z^7 + z^6 + (-1)*z^5 + (-2)*z^4 + z^2 + z) * h2

theorem tab {K : Type*} [Field K] [CharP K 2] (z : K) (hg : g1 z = 0) : ∀ j : Fin 23, z ^ (j:ℕ) = elt z (V j)
  | ⟨0, _⟩ => tab0 z | ⟨1, _⟩ => tab1 z | ⟨2, _⟩ => tab2 z | ⟨3, _⟩ => tab3 z | ⟨4, _⟩ => tab4 z
  | ⟨5, _⟩ => tab5 z | ⟨6, _⟩ => tab6 z | ⟨7, _⟩ => tab7 z | ⟨8, _⟩ => tab8 z | ⟨9, _⟩ => tab9 z
  | ⟨10, _⟩ => tab10 z | ⟨11, _⟩ => tab11 z hg | ⟨12, _⟩ => tab12 z hg | ⟨13, _⟩ => tab13 z hg
  | ⟨14, _⟩ => tab14 z hg | ⟨15, _⟩ => tab15 z hg | ⟨16, _⟩ => tab16 z hg | ⟨17, _⟩ => tab17 z hg
  | ⟨18, _⟩ => tab18 z hg | ⟨19, _⟩ => tab19 z hg | ⟨20, _⟩ => tab20 z hg | ⟨21, _⟩ => tab21 z hg
  | ⟨22, _⟩ => tab22 z hg
  | ⟨n + 23, h⟩ => absurd h (by omega)


def Mm : ℕ := 568076224893400764841528102917057078949160945869626938295712913822711108179845010693697177086940940284795226090295794685228756362736206730008685372784623718867841373844535818499900804388039769005548055731512467922694438941273492398598855200628454121913283726633787351791140737883713893100134657740908179107985967682580967009309296166902489887720506203757091414166362573350094235186430469660501434157822509316109680817332266865242668063394901328727633429933037053289586178631065508000273762893433540516453663258907189745875000993085706796951464114954388575704614093192363710456382299201009236282695784011939479688809

theorem Vlt : ∀ j : Fin 23, V j < 2 ^ 11 := by decide +kernel
theorem dec2 : ∀ d e : Fin 23, Mm.testBit (V d ^^^ V e) = true := by decide +kernel
theorem dec3 : ∀ a b c : Fin 23, Mm.testBit (V a ^^^ V b ^^^ V c) = false := by decide +kernel

theorem P5 {K : Type*} [Field K] [CharP K 2] (z : K) (hz : IsPrimitiveRoot z 23) (hg : g1 z = 0)
    (a b c d e : Fin 23) : z ^ (a:ℕ) + z ^ (b:ℕ) + z ^ (c:ℕ) + z ^ (d:ℕ) + z ^ (e:ℕ) ≠ 0 := by
  intro h
  rw [tab z hg a, tab z hg b, tab z hg c, tab z hg d, tab z hg e, ← elt_xor, ← elt_xor, ← elt_xor,
    ← elt_xor] at h
  have hb : V a ^^^ V b ^^^ V c ^^^ V d ^^^ V e < 2 ^ 11 :=
    Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Vlt a) (Vlt b))
      (Vlt c)) (Vlt d)) (Vlt e)
  have h0 := li z hz _ (lt_of_lt_of_eq hb (by norm_num)) h
  have e3 : V a ^^^ V b ^^^ V c = V d ^^^ V e := by
    apply Nat.eq_of_testBit_eq; intro i
    have := congrArg (fun n => Nat.testBit n i) h0
    simp only [Nat.testBit_xor, Nat.zero_testBit] at this ⊢
    revert this
    cases (V a).testBit i <;> cases (V b).testBit i <;> cases (V c).testBit i <;>
      cases (V d).testBit i <;> cases (V e).testBit i <;> decide
  have h1 := dec3 a b c
  rw [e3, dec2 d e] at h1
  exact Bool.noConfusion h1

def T : Fin 7 → Fin 23 := ![0, 1, 5, 6, 7, 9, 11]

theorem pair : ∀ d : Fin 23, ∃ p q : Fin 7, T q - T p = d := by decide

theorem zadd {K : Type*} [Field K] (z : K) (hz : IsPrimitiveRoot z 23) (x y : Fin 23) :
    z ^ ((x + y : Fin 23) : ℕ) = z ^ (x:ℕ) * z ^ (y:ℕ) := by
  rw [Fin.val_add, zmod23 z hz, pow_add]

theorem cw {K : Type*} [Field K] (z : K) (hz : IsPrimitiveRoot z 23) (hg : g1 z = 0) (s : Fin 23) :
    ∑ i : Fin 7, z ^ ((s + T i : Fin 23) : ℕ) = 0 := by
  simp only [zadd z hz, ← Finset.mul_sum]
  unfold g1 at hg
  rw [Fin.sum_univ_seven]
  simp [T]
  right
  linear_combination hg

theorem P7 {K : Type*} [Field K] [CharP K 2] (z : K) (hz : IsPrimitiveRoot z 23) (hg : g1 z = 0)
    (y : Fin 7 → Fin 23) (h : ∑ i : Fin 7, z ^ (y i : ℕ) = 0) : Function.Injective y := by
  have h2 : (2:K) = 0 := CharTwo.two_eq_zero
  rw [Fin.sum_univ_seven] at h
  have P := P5 z hz hg
  have c01 : y 0 ≠ y 1 := fun e => P (y 2) (y 3) (y 4) (y 5) (y 6) (by rw [e] at h; linear_combination h - z ^ ((y 1 : Fin 23) : ℕ) * h2)
  have c02 : y 0 ≠ y 2 := fun e => P (y 1) (y 3) (y 4) (y 5) (y 6) (by rw [e] at h; linear_combination h - z ^ ((y 2 : Fin 23) : ℕ) * h2)
  have c03 : y 0 ≠ y 3 := fun e => P (y 1) (y 2) (y 4) (y 5) (y 6) (by rw [e] at h; linear_combination h - z ^ ((y 3 : Fin 23) : ℕ) * h2)
  have c04 : y 0 ≠ y 4 := fun e => P (y 1) (y 2) (y 3) (y 5) (y 6) (by rw [e] at h; linear_combination h - z ^ ((y 4 : Fin 23) : ℕ) * h2)
  have c05 : y 0 ≠ y 5 := fun e => P (y 1) (y 2) (y 3) (y 4) (y 6) (by rw [e] at h; linear_combination h - z ^ ((y 5 : Fin 23) : ℕ) * h2)
  have c06 : y 0 ≠ y 6 := fun e => P (y 1) (y 2) (y 3) (y 4) (y 5) (by rw [e] at h; linear_combination h - z ^ ((y 6 : Fin 23) : ℕ) * h2)
  have c12 : y 1 ≠ y 2 := fun e => P (y 0) (y 3) (y 4) (y 5) (y 6) (by rw [e] at h; linear_combination h - z ^ ((y 2 : Fin 23) : ℕ) * h2)
  have c13 : y 1 ≠ y 3 := fun e => P (y 0) (y 2) (y 4) (y 5) (y 6) (by rw [e] at h; linear_combination h - z ^ ((y 3 : Fin 23) : ℕ) * h2)
  have c14 : y 1 ≠ y 4 := fun e => P (y 0) (y 2) (y 3) (y 5) (y 6) (by rw [e] at h; linear_combination h - z ^ ((y 4 : Fin 23) : ℕ) * h2)
  have c15 : y 1 ≠ y 5 := fun e => P (y 0) (y 2) (y 3) (y 4) (y 6) (by rw [e] at h; linear_combination h - z ^ ((y 5 : Fin 23) : ℕ) * h2)
  have c16 : y 1 ≠ y 6 := fun e => P (y 0) (y 2) (y 3) (y 4) (y 5) (by rw [e] at h; linear_combination h - z ^ ((y 6 : Fin 23) : ℕ) * h2)
  have c23 : y 2 ≠ y 3 := fun e => P (y 0) (y 1) (y 4) (y 5) (y 6) (by rw [e] at h; linear_combination h - z ^ ((y 3 : Fin 23) : ℕ) * h2)
  have c24 : y 2 ≠ y 4 := fun e => P (y 0) (y 1) (y 3) (y 5) (y 6) (by rw [e] at h; linear_combination h - z ^ ((y 4 : Fin 23) : ℕ) * h2)
  have c25 : y 2 ≠ y 5 := fun e => P (y 0) (y 1) (y 3) (y 4) (y 6) (by rw [e] at h; linear_combination h - z ^ ((y 5 : Fin 23) : ℕ) * h2)
  have c26 : y 2 ≠ y 6 := fun e => P (y 0) (y 1) (y 3) (y 4) (y 5) (by rw [e] at h; linear_combination h - z ^ ((y 6 : Fin 23) : ℕ) * h2)
  have c34 : y 3 ≠ y 4 := fun e => P (y 0) (y 1) (y 2) (y 5) (y 6) (by rw [e] at h; linear_combination h - z ^ ((y 4 : Fin 23) : ℕ) * h2)
  have c35 : y 3 ≠ y 5 := fun e => P (y 0) (y 1) (y 2) (y 4) (y 6) (by rw [e] at h; linear_combination h - z ^ ((y 5 : Fin 23) : ℕ) * h2)
  have c36 : y 3 ≠ y 6 := fun e => P (y 0) (y 1) (y 2) (y 4) (y 5) (by rw [e] at h; linear_combination h - z ^ ((y 6 : Fin 23) : ℕ) * h2)
  have c45 : y 4 ≠ y 5 := fun e => P (y 0) (y 1) (y 2) (y 3) (y 6) (by rw [e] at h; linear_combination h - z ^ ((y 5 : Fin 23) : ℕ) * h2)
  have c46 : y 4 ≠ y 6 := fun e => P (y 0) (y 1) (y 2) (y 3) (y 5) (by rw [e] at h; linear_combination h - z ^ ((y 6 : Fin 23) : ℕ) * h2)
  have c56 : y 5 ≠ y 6 := fun e => P (y 0) (y 1) (y 2) (y 3) (y 4) (by rw [e] at h; linear_combination h - z ^ ((y 6 : Fin 23) : ℕ) * h2)
  intro p q e
  fin_cases p <;> fin_cases q <;> first | rfl | (exfalso; simp at e; first | exact absurd e (by assumption) | exact absurd e.symm (by assumption))

theorem Ladd {K : Type*} [Field K] [CharP K 2] (a : Fin 11 → K) (x y : K) :
    OMA.S_mo_264513.linearized a (x + y) = OMA.S_mo_264513.linearized a x + OMA.S_mo_264513.linearized a y := by
  have hf : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simp only [OMA.S_mo_264513.linearized, add_pow_char_pow, mul_add, Finset.sum_add_distrib]

def Lhom {K : Type*} [Field K] [CharP K 2] (a : Fin 11 → K) : K →+ K :=
  AddMonoidHom.mk' (OMA.S_mo_264513.linearized a) (Ladd a)

theorem inj_part {K : Type*} [Field K] [CharP K 2] (z : K) (hz : IsPrimitiveRoot z 23) (hg : g1 z = 0)
    (a : Fin 11 → K) (f : Fin 23 → Fin 23)
    (hf : ∀ j : Fin 23, OMA.S_mo_264513.linearized a (z ^ (j:ℕ)) = z ^ ((f j):ℕ)) : Function.Injective f := by
  intro j k e
  obtain ⟨p, q, hpq⟩ := pair (k - j)
  have hy : Function.Injective (fun i => f (j - T p + T i)) := by
    apply P7 z hz hg
    have := cw z hz hg (j - T p)
    calc ∑ i, z ^ (f (j - T p + T i) : ℕ) = ∑ i, Lhom a (z ^ ((j - T p + T i : Fin 23) : ℕ)) :=
          Finset.sum_congr rfl fun i _ => (hf _).symm
      _ = Lhom a (∑ i, z ^ ((j - T p + T i : Fin 23) : ℕ)) := (map_sum _ _ _).symm
      _ = 0 := by rw [this, map_zero]
  have e1 : j - T p + T p = j := by abel
  have e2 : j - T p + T q = k := by rw [add_comm, ← add_sub_assoc, add_comm, add_sub_assoc, hpq]; abel
  have := @hy p q (by simp only; rw [e1, e2]; exact e)
  subst this
  rw [sub_self] at hpq
  exact (sub_eq_zero.mp hpq.symm).symm


theorem partA {K : Type*} [Field K] [CharP K 2] (z : K) (hz : IsPrimitiveRoot z 23) (a : Fin 11 → K)
    (H : ∀ j : Fin 23, (OMA.S_mo_264513.linearized a (z ^ (j:ℕ))) ^ 23 = 1) : ∀ i, a i ^ 2048 = a i := by
  have hf : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2048 : ∀ x : K, x ^ 23 = 1 → x ^ 2048 = x := fun x hx => by
    calc x ^ 2048 = (x ^ 23) ^ 89 * x := by ring
    _ = x := by rw [hx]; simp
  set P : K[X] := ∑ i : Fin 11, C (a i ^ 2048 - a i) * X ^ (2 ^ (i:ℕ)) with hP
  have Padd : ∀ x y, P.eval (x + y) = P.eval x + P.eval y := by
    intro x y
    simp only [hP, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, add_pow_char_pow, mul_add,
      Finset.sum_add_distrib]
  have P0 : P.eval 0 = 0 := by
    simp only [hP, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact Finset.sum_eq_zero fun i _ => by rw [zero_pow (pow_ne_zero _ two_ne_zero), mul_zero]
  let Ph : K →+ K := AddMonoidHom.mk' (fun x => P.eval x) Padd
  have Pz : ∀ j : Fin 23, P.eval (z ^ (j:ℕ)) = 0 := by
    intro j
    have e1 := h2048 _ (H j)
    have ez : (z ^ (j:ℕ)) ^ 2048 = z ^ (j:ℕ) :=
      h2048 _ (by rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow])
    have hL : (OMA.S_mo_264513.linearized a (z ^ (j:ℕ))) ^ 2048
        = ∑ i, (a i) ^ 2048 * (z ^ (j:ℕ)) ^ (2 ^ (i:ℕ)) := by
      rw [show (2048:ℕ) = 2 ^ 11 by norm_num, OMA.S_mo_264513.linearized, sum_pow_char_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, ← pow_mul, mul_comm (2 ^ (i:ℕ)), pow_mul, show (2:ℕ) ^ 11 = 2048 by norm_num, ez]
    simp only [hP, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, sub_mul, Finset.sum_sub_distrib]
    rw [← hL, e1, OMA.S_mo_264513.linearized, sub_self]
  have Pelt : ∀ n : ℕ, P.eval (elt z n) = 0 := by
    intro n
    show Ph (elt z n) = 0
    rw [elt, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs
    · exact Pz ⟨i, lt_trans i.2 (by norm_num)⟩
    · exact P0
  have hinj : Function.Injective (fun n : Fin 2048 => elt z n) := by
    intro m n e
    have h0 : elt z ((m:ℕ) ^^^ n) = 0 := by
      rw [elt_xor]; simp only at e; rw [e]; exact CharTwo.add_self_eq_zero _
    have hb := Nat.xor_lt_two_pow (n := 11) (show (m:ℕ) < 2 ^ 11 from m.2) (show (n:ℕ) < 2 ^ 11 from n.2)
    have := li z hz _ (lt_of_lt_of_eq hb (by norm_num)) h0
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    have h' := congrArg (fun t => Nat.testBit t i) this
    simp only [Nat.testBit_xor, Nat.zero_testBit] at h'
    revert h'
    cases (m:ℕ).testBit i <;> cases (n:ℕ).testBit i <;> decide
  have hdeg : P.natDegree < Fintype.card (Fin 2048) := by
    have : P.natDegree ≤ 1024 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i _
      refine (natDegree_C_mul_X_pow_le _ _).trans ?_
      calc 2 ^ (i:ℕ) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 1024 := by norm_num
    simp only [Fintype.card_fin]; omega
  have p0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hinj (fun n => Pelt n) hdeg
  intro i
  have := congrArg (fun q => q.coeff (2 ^ (i:ℕ))) p0
  simp only [hP, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
  rw [Finset.sum_eq_single i] at this
  · rw [if_pos rfl] at this; exact sub_eq_zero.mp this
  · intro b _ hb; rw [if_neg]; intro e; exact hb (Fin.ext (Nat.pow_right_injective (le_refl 2) e).symm)
  · simp

theorem core {K : Type*} [Field K] [CharP K 2] (z : K) (hz : IsPrimitiveRoot z 23) (hg : g1 z = 0)
    (a : Fin 11 → K) (H : ∀ j : Fin 23, (OMA.S_mo_264513.linearized a (z ^ (j:ℕ))) ^ 23 = 1) :
    (∀ i, a i ^ 2048 = a i) ∧ ∃ σ : Equiv.Perm (Fin 23), ∀ j : Fin 23,
      OMA.S_mo_264513.linearized a (z ^ (j:ℕ)) = z ^ ((σ j):ℕ) := by
  refine ⟨partA z hz a H, ?_⟩
  have hex : ∀ j : Fin 23, ∃ k : Fin 23, OMA.S_mo_264513.linearized a (z ^ (j:ℕ)) = z ^ (k:ℕ) := by
    intro j
    obtain ⟨i, hi, e⟩ := hz.eq_pow_of_pow_eq_one (H j)
    exact ⟨⟨i, hi⟩, e.symm⟩
  choose f hf using hex
  have finj := inj_part z hz hg a f hf
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp finj), hf⟩

theorem g1alt {K : Type*} [Field K] [CharP K 2] (z : K) (hz : IsPrimitiveRoot z 23) :
    g1 z = 0 ∨ g1 (z ^ 22) = 0 := by
  have h2 : (2:K) = 0 := CharTwo.two_eq_zero
  have h23 : z ^ 23 = 1 := hz.pow_eq_one
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (hz.ne_one (by norm_num))
  have hz0 : z ^ 11 ≠ 0 := pow_ne_zero _ (hz.ne_zero (by norm_num))
  have key : (z - 1) * g1 z * (z ^ 11 * g1 (z ^ 22)) = 0 := by
    unfold g1
    linear_combination (1 + (z - 1) * (z^11 + z^9 + z^7 + z^6 + z^5 + z + 1) * (z^230 + z^207 + z^186 + z^184 + z^163 + z^161 + z^142 + z^140 + z^138 + z^120 + z^119 + z^117 + z^115 + z^98 + z^97 + z^96 + z^94 + z^92 + z^75 + z^74 + z^73 + z^71 + z^69 + z^52 + z^51 + z^50 + z^48 + z^46 + z^29 + z^28 + z^27 + z^25 + z^23 + z^10 + z^6 + z^5 + z^4 + z^2 + 1)) * h23 + (z^18 + (-1)*z^15 + z^14 + (2)*z^12 + (-2)*z^11 + (-1)*z^9 + z^8 + (-1)*z^5) * h2
  rcases mul_eq_zero.mp key with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h hz1
    · exact Or.inl h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h hz0
    · exact Or.inr h

theorem final : ∀ (K : Type*) [Field K] [CharP K 2] (z : K), IsPrimitiveRoot z 23 →
      ∀ a : Fin 11 → K,
        (∀ j : Fin 23, (OMA.S_mo_264513.linearized a (z ^ j.val)) ^ 23 = 1) ↔
        ((∀ i : Fin 11, (a i) ^ 2048 = a i) ∧
          ∃ σ : Equiv.Perm (Fin 23), ∀ j : Fin 23,
            OMA.S_mo_264513.linearized a (z ^ j.val) = z ^ (σ j).val) := by
  intro K _ _ z hz a
  constructor
  · intro H
    rcases g1alt z hz with hg | hg
    · exact core z hz hg a H
    · have hw : IsPrimitiveRoot (z ^ 22) 23 := hz.pow_of_coprime 22 (by norm_num)
      have r1 : ∀ j : Fin 23, (z ^ 22) ^ (j:ℕ) = z ^ ((-j : Fin 23) : ℕ) := by
        intro j
        rw [← pow_mul, ← zmod23 z hz (22 * _),
          (by decide : ∀ j : Fin 23, 22 * (j:ℕ) % 23 = ((-j : Fin 23) : ℕ)) j]
      have r2 : ∀ j : Fin 23, z ^ (j:ℕ) = (z ^ 22) ^ ((-j : Fin 23) : ℕ) := by
        intro j
        rw [← pow_mul, ← zmod23 z hz (22 * _),
          (by decide : ∀ j : Fin 23, 22 * ((-j : Fin 23) : ℕ) % 23 = (j:ℕ)) j]
      obtain ⟨hA, σ, hσ⟩ := core (z ^ 22) hw hg a (fun j => by rw [r1]; exact H (-j))
      refine ⟨hA, (Equiv.neg (Fin 23)).trans (σ.trans (Equiv.neg (Fin 23))), fun j => ?_⟩
      rw [r2 j, hσ, r1]
      rfl
  · rintro ⟨_, σ, hσ⟩ j
    rw [hσ, ← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]

end G23x

theorem OMA.solution : type_of% @OMA.S_mo_264513.main := G23x.final
