import OMAStatements.S_mo_102086
import Mathlib.Tactic

/-!
# Proof of MathOverflow 102086

We prove the exact rational mean and variance formulas for the coverage size of `draws`
independent uniformly chosen Hamming balls of radius `radius` in `(Fin q)^length` (`0 < q`):
1. `shellCard` and `ballCard` count Hamming shells and balls by induction on `length`, and transfer
   to any finite coordinate type via `Fintype.equivFinOfCardEq`.
2. `intersectionCard` counts the intersection of two Hamming balls whose centers are at distance `d`
   by splitting coordinates into the `d` differing positions (counted via `interSCard` by
   induction on `d`) and the `length - d` agreeing positions (counted via `ballCard_fintype`).
3. Swapping sums over centers and words (`Finset.sum_comm`), counting avoiding sample tuples via
   `Fintype.card_piFinset`, and applying inclusion-exclusion on pairs of balls yields both
   exact rational formulas.
-/

namespace OMA.S_mo_102086_proof

open OMA.S_mo_102086

private def splitFin (n : ℕ) (α : Type*) : (Fin (n + 1) → α) ≃ α × (Fin n → α) where
  toFun f := (f 0, fun i : Fin n => f i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv f := by
    ext i
    refine Fin.cases rfl (fun _ => rfl) i
  right_inv p := by
    rcases p with ⟨a, g⟩
    ext <;> simp

private lemma hammingDist_eq_card {ι : Type*} [Fintype ι] {α : Type*} [DecidableEq α]
    (x y : ι → α) : hammingDist x y = (Finset.univ.filter fun i => x i ≠ y i).card := by
  simp [hammingDist]

private lemma hammingDist_splitFin {n q : ℕ} (w u : Fin (n + 1) → Fin q) :
    hammingDist w u =
      (if w 0 ≠ u 0 then 1 else 0) +
        hammingDist (fun i : Fin n => w i.succ) (fun i : Fin n => u i.succ) := by
  simp only [hammingDist_eq_card, Finset.card_filter, Fin.sum_univ_succ]

private lemma hammingDist_congr_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α : Type*} [DecidableEq α] (e : ι ≃ κ) (w u : κ → α) :
    hammingDist (fun i => w (e i)) (fun i => u (e i)) = hammingDist w u := by
  simp only [hammingDist_eq_card]
  refine Finset.card_equiv e ?_
  intro i
  simp

private lemma shellCard (q n d : ℕ) (_hq : 0 < q) (w : Fin n → Fin q) :
    (Finset.univ.filter fun u : Fin n → Fin q => hammingDist w u = d).card =
      shellSize q n d := by
  induction n generalizing d with
  | zero =>
    have h0 : ∀ u : Fin 0 → Fin q, hammingDist w u = 0 := fun u => by
      simp [hammingDist_eq_card]
    cases d with
    | zero => simp [shellSize, h0]
    | succ k => simp [shellSize, h0]
  | succ n ih =>
    have hEq : (Finset.univ.filter fun u : Fin (n + 1) → Fin q => hammingDist w u = d).card =
        (Finset.univ.filter fun p : Fin q × (Fin n → Fin q) =>
          (if w 0 ≠ p.1 then 1 else 0) +
            hammingDist (fun i : Fin n => w i.succ) p.2 = d).card := by
      refine Finset.card_equiv (splitFin n (Fin q)) ?_
      intro u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, splitFin, Equiv.coe_fn_mk]
      rw [hammingDist_splitFin w u]
    rw [hEq, Finset.card_filter, Fintype.sum_prod_type]
    simp_rw [← Finset.card_filter]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (w 0))]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    rw [ih d (fun i : Fin n => w i.succ)]
    cases d with
    | zero =>
      have hzero : ∀ u₀ ∈ Finset.univ.erase (w 0),
          (Finset.univ.filter fun u' : Fin n → Fin q =>
            (if ¬ w 0 = u₀ then 1 else 0) +
              hammingDist (fun i : Fin n => w i.succ) u' = 0).card = 0 := by
        intro u₀ hu₀
        have hne : w 0 ≠ u₀ := (Finset.mem_erase.mp hu₀).1.symm
        simp [hne]
      rw [Finset.sum_eq_zero hzero, add_zero]
      simp [shellSize]
    | succ k =>
      have hconst : ∀ u₀ ∈ Finset.univ.erase (w 0),
          (Finset.univ.filter fun u' : Fin n → Fin q =>
            (if ¬ w 0 = u₀ then 1 else 0) +
              hammingDist (fun i : Fin n => w i.succ) u' = k + 1).card =
            shellSize q n k := by
        intro u₀ hu₀
        have hne : w 0 ≠ u₀ := (Finset.mem_erase.mp hu₀).1.symm
        simp only [hne, not_false_eq_true, ↓reduceIte]
        have hEq' : (Finset.univ.filter fun u' : Fin n → Fin q =>
            1 + hammingDist (fun i : Fin n => w i.succ) u' = k + 1) =
            Finset.univ.filter fun u' : Fin n → Fin q =>
              hammingDist (fun i : Fin n => w i.succ) u' = k := by
          ext u'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        rw [hEq']
        exact ih k (fun i : Fin n => w i.succ)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      simp only [shellSize]
      rw [pow_succ' (q - 1) k]
      calc
        n.choose (k + 1) * ((q - 1) * (q - 1) ^ k) + (q - 1) * (n.choose k * (q - 1) ^ k)
            = (n.choose (k + 1) + n.choose k) * ((q - 1) * (q - 1) ^ k) := by ring
        _ = (n + 1).choose (k + 1) * ((q - 1) * (q - 1) ^ k) := by
          rw [Nat.choose_succ_succ, add_comm (n.choose k)]

private lemma shellCard_fintype {ι : Type*} [Fintype ι] [DecidableEq ι] (q n d : ℕ) (hq : 0 < q)
    (hcard : Fintype.card ι = n) (w : ι → Fin q) :
    (Finset.univ.filter fun u : ι → Fin q => hammingDist w u = d).card = shellSize q n d := by
  let e : ι ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let pe : (ι → Fin q) ≃ (Fin n → Fin q) := Equiv.piCongrLeft' (fun _ => Fin q) e
  have heq : (Finset.univ.filter fun u : ι → Fin q => hammingDist w u = d).card =
      (Finset.univ.filter fun u' : Fin n → Fin q =>
        hammingDist (fun j => w (e.symm j)) u' = d).card := by
    refine Finset.card_equiv pe ?_
    intro u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pe]
    have hhd := hammingDist_congr_equiv e.symm w u
    rw [← hhd]
    rfl
  rw [heq]
  exact shellCard q n d hq (fun j => w (e.symm j))

private lemma ballCard_fintype {ι : Type*} [Fintype ι] [DecidableEq ι] (q n radius : ℕ) (hq : 0 < q)
    (hcard : Fintype.card ι = n) (w : ι → Fin q) :
    (Finset.univ.filter fun u : ι → Fin q => hammingDist w u ≤ radius).card =
      ballVolume q n radius := by
  have hle : ∀ u : ι → Fin q, hammingDist w u ≤ n := fun u => by
    rw [hammingDist_eq_card, ← hcard]
    exact Finset.card_filter_le Finset.univ _
  have hmaps : ∀ u ∈ Finset.univ.filter (fun u : ι → Fin q => hammingDist w u ≤ radius),
      hammingDist w u ∈ Finset.range (min n radius + 1) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    have h1 := hle u
    rw [Finset.mem_range]
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps, ballVolume]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_range] at hd
  have hfilt : ((Finset.univ.filter fun u : ι → Fin q => hammingDist w u ≤ radius).filter
      fun u => hammingDist w u = d) =
      Finset.univ.filter fun u : ι → Fin q => hammingDist w u = d := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by omega, h⟩
  rw [hfilt]
  exact shellCard_fintype q n d hq hcard w

private lemma ballCard (q length radius : ℕ) (hq : 0 < q) (w : Word q length) :
    (Finset.univ.filter fun u : Word q length => hammingDist w u ≤ radius).card =
      ballVolume q length radius :=
  ballCard_fintype q length radius hq (Fintype.card_fin length) w

private def interCoeff (q d i j : ℕ) : ℕ :=
  if i + j ≤ d then d.choose i * (d - i).choose j * (q - 2) ^ (d - i - j) else 0

private lemma interCoeff_succ (q d i j : ℕ) :
    (if 0 < i then interCoeff q d (i - 1) j else 0) +
    (if 0 < j then interCoeff q d i (j - 1) else 0) +
    (q - 2) * interCoeff q d i j = interCoeff q (d + 1) i j := by
  by_cases hsum : i + j ≤ d + 1
  · cases i with
    | zero =>
      cases j with
      | zero =>
        simp [interCoeff, pow_succ']
      | succ j' =>
        simp only [lt_self_iff_false, ↓reduceIte, zero_add, Nat.zero_lt_succ, Nat.add_one_sub_one]
        by_cases hj : j' + 1 ≤ d
        · have hj' : j' ≤ d := by omega
          have h0j : 0 + (j' + 1) ≤ d := by omega
          have h1j : 0 + (j' + 1) ≤ d + 1 := by omega
          have h0j' : 0 + j' ≤ d := by omega
          simp only [interCoeff, zero_add] at *
          rw [if_pos hj', if_pos hj, if_pos h1j]
          simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero]
          have hpow : d - j' = (d - (j' + 1)) + 1 := by omega
          have hpow' : d + 1 - (j' + 1) = (d - (j' + 1)) + 1 := by omega
          rw [hpow, hpow', pow_succ' (q - 2) (d - (j' + 1))]
          have hchoose : (d + 1).choose (j' + 1) = d.choose j' + d.choose (j' + 1) := by
            rw [Nat.choose_succ_succ, add_comm]
          rw [hchoose]
          ring
        · have hj_eq : j' = d := by omega
          subst hj_eq
          simp [interCoeff]
    | succ i' =>
      cases j with
      | zero =>
        simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_one_sub_one, lt_self_iff_false, add_zero]
        by_cases hi : i' + 1 ≤ d
        · have hi' : i' ≤ d := by omega
          have h1i : i' + 1 ≤ d + 1 := by omega
          simp only [interCoeff, add_zero]
          rw [if_pos hi', if_pos hi, if_pos h1i]
          simp only [Nat.choose_zero_right, mul_one, Nat.sub_zero]
          have hpow : d - i' = (d - (i' + 1)) + 1 := by omega
          have hpow' : d + 1 - (i' + 1) = (d - (i' + 1)) + 1 := by omega
          rw [hpow, hpow', pow_succ' (q - 2) (d - (i' + 1))]
          have hchoose : (d + 1).choose (i' + 1) = d.choose i' + d.choose (i' + 1) := by
            rw [Nat.choose_succ_succ, add_comm]
          rw [hchoose]
          ring
        · have hi_eq : i' = d := by omega
          subst hi_eq
          simp [interCoeff]
      | succ j' =>
        simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_one_sub_one]
        by_cases hij : (i' + 1) + (j' + 1) ≤ d
        · have hij1 : i' + (j' + 1) ≤ d := by omega
          have hij2 : (i' + 1) + j' ≤ d := by omega
          simp only [interCoeff]
          rw [if_pos hij1, if_pos hij2, if_pos hij, if_pos hsum]
          have hd1 : d - i' = (d - (i' + 1)) + 1 := by omega
          have hp1 : d - i' - (j' + 1) = (d - (i' + 1) - (j' + 1)) + 1 := by omega
          have hp2 : d - (i' + 1) - j' = (d - (i' + 1) - (j' + 1)) + 1 := by omega
          have hp3 : d + 1 - (i' + 1) - (j' + 1) = (d - (i' + 1) - (j' + 1)) + 1 := by omega
          have hd2 : d + 1 - (i' + 1) = (d - (i' + 1)) + 1 := by omega
          rw [hp1, hp2, hp3, pow_succ' (q - 2) (d - (i' + 1) - (j' + 1))]
          rw [hd1, hd2]
          have hch1 : ((d - (i' + 1)) + 1).choose (j' + 1) =
              (d - (i' + 1)).choose j' + (d - (i' + 1)).choose (j' + 1) := by
            rw [Nat.choose_succ_succ, add_comm]
          have hch2 : (d + 1).choose (i' + 1) = d.choose i' + d.choose (i' + 1) := by
            rw [Nat.choose_succ_succ, add_comm]
          rw [hch1, hch2]
          ring
        · have hij_eq : i' + j' + 1 = d := by omega
          have hij1 : i' + (j' + 1) ≤ d := by omega
          have hij2 : (i' + 1) + j' ≤ d := by omega
          simp only [interCoeff]
          rw [if_pos hij1, if_pos hij2, if_neg hij, if_pos hsum]
          have hz1 : d - i' - (j' + 1) = 0 := by omega
          have hz2 : d - (i' + 1) - j' = 0 := by omega
          have hz3 : d + 1 - (i' + 1) - (j' + 1) = 0 := by omega
          have h1 : d - i' = j' + 1 := by omega
          have h2 : d - (i' + 1) = j' := by omega
          have h3 : d + 1 - (i' + 1) = j' + 1 := by omega
          rw [hz1, hz2, hz3, h1, h2, h3]
          simp only [Nat.choose_self, pow_zero, mul_one, mul_zero, add_zero]
          rw [Nat.choose_succ_succ, add_comm]
  · by_cases hi : 0 < i <;> by_cases hj : 0 < j <;> simp [interCoeff, hi, hj] <;>
      split_ifs <;> omega

private lemma interSCard (q d i j : ℕ) (hq : 0 < q) (w₁ w₂ : Fin d → Fin q)
    (hne : ∀ k, w₁ k ≠ w₂ k) :
    (Finset.univ.filter fun z : Fin d → Fin q =>
      (Finset.univ.filter fun k => z k = w₁ k).card = i ∧
      (Finset.univ.filter fun k => z k = w₂ k).card = j).card = interCoeff q d i j := by
  induction d generalizing i j with
  | zero =>
    have h0 : ∀ z : Fin 0 → Fin q,
        (Finset.univ.filter fun k => z k = w₁ k).card = 0 ∧
        (Finset.univ.filter fun k => z k = w₂ k).card = 0 := by simp
    cases i <;> cases j <;> simp [interCoeff]
  | succ d ih =>
    have hEq : (Finset.univ.filter fun z : Fin (d + 1) → Fin q =>
        (Finset.univ.filter fun k => z k = w₁ k).card = i ∧
        (Finset.univ.filter fun k => z k = w₂ k).card = j).card =
        (Finset.univ.filter fun p : Fin q × (Fin d → Fin q) =>
          (if p.1 = w₁ 0 then 1 else 0) +
            (Finset.univ.filter fun k : Fin d => p.2 k = w₁ k.succ).card = i ∧
          (if p.1 = w₂ 0 then 1 else 0) +
            (Finset.univ.filter fun k : Fin d => p.2 k = w₂ k.succ).card = j).card := by
      refine Finset.card_equiv (splitFin d (Fin q)) ?_
      intro z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, splitFin, Equiv.coe_fn_mk,
        Finset.card_filter, Fin.sum_univ_succ]
    rw [hEq, Finset.card_filter, Fintype.sum_prod_type]
    simp_rw [← Finset.card_filter]
    have hw0 : w₂ 0 ∈ Finset.univ.erase (w₁ 0) :=
      Finset.mem_erase.mpr ⟨(hne 0).symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (w₁ 0))]
    rw [← Finset.add_sum_erase (Finset.univ.erase (w₁ 0)) _ hw0]
    have t1 : (Finset.univ.filter fun z' : Fin d → Fin q =>
        (if w₁ 0 = w₁ 0 then 1 else 0) +
          (Finset.univ.filter fun k : Fin d => z' k = w₁ k.succ).card = i ∧
        (if w₁ 0 = w₂ 0 then 1 else 0) +
          (Finset.univ.filter fun k : Fin d => z' k = w₂ k.succ).card = j).card =
        if 0 < i then interCoeff q d (i - 1) j else 0 := by
      simp only [↓reduceIte, hne 0, zero_add]
      cases i with
      | zero => simp
      | succ i' =>
        simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_one_sub_one]
        have hfl : (Finset.univ.filter fun z' : Fin d → Fin q =>
            1 + (Finset.univ.filter fun k : Fin d => z' k = w₁ k.succ).card = i' + 1 ∧
            (Finset.univ.filter fun k : Fin d => z' k = w₂ k.succ).card = j) =
            Finset.univ.filter fun z' : Fin d → Fin q =>
              (Finset.univ.filter fun k : Fin d => z' k = w₁ k.succ).card = i' ∧
              (Finset.univ.filter fun k : Fin d => z' k = w₂ k.succ).card = j := by
          ext z'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
        rw [hfl]
        exact ih i' j (fun k => w₁ k.succ) (fun k => w₂ k.succ) (fun k => hne k.succ)
    have t2 : (Finset.univ.filter fun z' : Fin d → Fin q =>
        (if w₂ 0 = w₁ 0 then 1 else 0) +
          (Finset.univ.filter fun k : Fin d => z' k = w₁ k.succ).card = i ∧
        (if w₂ 0 = w₂ 0 then 1 else 0) +
          (Finset.univ.filter fun k : Fin d => z' k = w₂ k.succ).card = j).card =
        if 0 < j then interCoeff q d i (j - 1) else 0 := by
      simp only [(hne 0).symm, ↓reduceIte, zero_add]
      cases j with
      | zero => simp
      | succ j' =>
        simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_one_sub_one]
        have hfl : (Finset.univ.filter fun z' : Fin d → Fin q =>
            (Finset.univ.filter fun k : Fin d => z' k = w₁ k.succ).card = i ∧
            1 + (Finset.univ.filter fun k : Fin d => z' k = w₂ k.succ).card = j' + 1) =
            Finset.univ.filter fun z' : Fin d → Fin q =>
              (Finset.univ.filter fun k : Fin d => z' k = w₁ k.succ).card = i ∧
              (Finset.univ.filter fun k : Fin d => z' k = w₂ k.succ).card = j' := by
          ext z'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
        rw [hfl]
        exact ih i j' (fun k => w₁ k.succ) (fun k => w₂ k.succ) (fun k => hne k.succ)
    have t3 : ∀ z₀ ∈ (Finset.univ.erase (w₁ 0)).erase (w₂ 0),
        (Finset.univ.filter fun z' : Fin d → Fin q =>
          (if z₀ = w₁ 0 then 1 else 0) +
            (Finset.univ.filter fun k : Fin d => z' k = w₁ k.succ).card = i ∧
          (if z₀ = w₂ 0 then 1 else 0) +
            (Finset.univ.filter fun k : Fin d => z' k = w₂ k.succ).card = j).card =
          interCoeff q d i j := by
      intro z₀ hz₀
      have hz2 : z₀ ≠ w₂ 0 := (Finset.mem_erase.mp hz₀).1
      have hz1 : z₀ ≠ w₁ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz₀).2).1
      simp only [hz1, hz2, ↓reduceIte, zero_add]
      exact ih i j (fun k => w₁ k.succ) (fun k => w₂ k.succ) (fun k => hne k.succ)
    rw [t1, t2, Finset.sum_congr rfl t3, Finset.sum_const,
      Finset.card_erase_of_mem hw0, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hq2 : q - 1 - 1 = q - 2 := by omega
    rw [hq2, ← interCoeff_succ q d i j]
    ring

private lemma interSCard_fintype {ι : Type*} [Fintype ι] [DecidableEq ι] (q d i j : ℕ)
    (hq : 0 < q) (hcard : Fintype.card ι = d) (w₁ w₂ : ι → Fin q) (hne : ∀ k, w₁ k ≠ w₂ k) :
    (Finset.univ.filter fun z : ι → Fin q =>
      (Finset.univ.filter fun k => z k = w₁ k).card = i ∧
      (Finset.univ.filter fun k => z k = w₂ k).card = j).card = interCoeff q d i j := by
  let e : ι ≃ Fin d := Fintype.equivFinOfCardEq hcard
  let pe : (ι → Fin q) ≃ (Fin d → Fin q) := Equiv.piCongrLeft' (fun _ => Fin q) e
  have heq : (Finset.univ.filter fun z : ι → Fin q =>
      (Finset.univ.filter fun k => z k = w₁ k).card = i ∧
      (Finset.univ.filter fun k => z k = w₂ k).card = j).card =
      (Finset.univ.filter fun z' : Fin d → Fin q =>
        (Finset.univ.filter fun k => z' k = w₁ (e.symm k)).card = i ∧
        (Finset.univ.filter fun k => z' k = w₂ (e.symm k)).card = j).card := by
    refine Finset.card_equiv pe ?_
    intro z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pe]
    have hc1 : (Finset.univ.filter fun k : ι => z k = w₁ k).card =
        (Finset.univ.filter fun k : Fin d => z (e.symm k) = w₁ (e.symm k)).card :=
      Finset.card_equiv e (by intro k; simp)
    have hc2 : (Finset.univ.filter fun k : ι => z k = w₂ k).card =
        (Finset.univ.filter fun k : Fin d => z (e.symm k) = w₂ (e.symm k)).card :=
      Finset.card_equiv e (by intro k; simp)
    rw [hc1, hc2]
    rfl
  rw [heq]
  exact interSCard q d i j hq (fun k => w₁ (e.symm k)) (fun k => w₂ (e.symm k))
    (fun k => hne (e.symm k))

private def splitSubset {n : ℕ} (S : Finset (Fin n)) (α : Type*) :
    (Fin n → α) ≃ (S → α) × ({k : Fin n // k ∉ S} → α) where
  toFun z := (fun k => z k.1, fun k => z k.1)
  invFun p k := if hk : k ∈ S then p.1 ⟨k, hk⟩ else p.2 ⟨k, hk⟩
  left_inv z := by
    ext k
    by_cases hk : k ∈ S <;> simp [hk]
  right_inv p := by
    rcases p with ⟨p1, p2⟩
    ext k
    · simp [k.2]
    · simp [k.2]

private lemma hammingDist_splitSubset {n q : ℕ} (S : Finset (Fin n)) (w z : Fin n → Fin q) :
    hammingDist w z =
      hammingDist (fun k : S => w k.1) (fun k : S => z k.1) +
      hammingDist (fun k : {k : Fin n // k ∉ S} => w k.1)
        (fun k : {k : Fin n // k ∉ S} => z k.1) := by
  simp only [hammingDist_eq_card]
  rw [← Finset.card_inter_add_card_sdiff (Finset.univ.filter fun k => w k ≠ z k) S]
  congr 1
  · refine Finset.card_bij (fun k hk => ⟨k, (Finset.mem_inter.mp hk).2⟩)
      (fun k hk => by simp [(Finset.mem_filter.mp (Finset.mem_inter.mp hk).1).2])
      (fun a _ b _ h => congrArg Subtype.val h)
      (fun ⟨k, hk⟩ hkf => ⟨k, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hkf).2⟩, hk⟩, rfl⟩)
  · refine Finset.card_bij (fun k hk => ⟨k, (Finset.mem_sdiff.mp hk).2⟩)
      (fun k hk => by simp [(Finset.mem_filter.mp (Finset.mem_sdiff.mp hk).1).2])
      (fun a _ b _ h => congrArg Subtype.val h)
      (fun ⟨k, hk⟩ hkf => ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hkf).2⟩, hk⟩, rfl⟩)

private lemma intersectionCard (q length radius d : ℕ) (hq : 0 < q) (w₁ w₂ : Word q length)
    (hd : hammingDist w₁ w₂ = d) :
    (Finset.univ.filter fun z : Word q length =>
      hammingDist w₁ z ≤ radius ∧ hammingDist w₂ z ≤ radius).card =
      intersectionVolume q length radius d := by
  let S : Finset (Fin length) := Finset.univ.filter fun k => w₁ k ≠ w₂ k
  have hS_card : S.card = d := by simpa [S, hammingDist_eq_card] using hd
  have hS_fintype : Fintype.card S = d := by simp [hS_card]
  have hSc_fintype : Fintype.card {k : Fin length // k ∉ S} = length - d := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hS_fintype]
  have hneS : ∀ k : S, w₁ k.1 ≠ w₂ k.1 := fun k => (Finset.mem_filter.mp k.2).2
  have heqSc : ∀ k : {k : Fin length // k ∉ S}, w₁ k.1 = w₂ k.1 := fun k => by
    have hk := k.2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
    exact hk
  let m₁ : (S → Fin q) → ℕ := fun z₁ => (Finset.univ.filter fun k : S => z₁ k = w₁ k.1).card
  let m₂ : (S → Fin q) → ℕ := fun z₁ => (Finset.univ.filter fun k : S => z₁ k = w₂ k.1).card
  have hdisj : ∀ z₁ : S → Fin q, m₁ z₁ + m₂ z₁ ≤ d := fun z₁ => by
    have hdis : Disjoint (Finset.univ.filter fun k : S => z₁ k = w₁ k.1)
        (Finset.univ.filter fun k : S => z₁ k = w₂ k.1) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
      exact hneS k (hk1.symm.trans hk2)
    have hsub := Finset.card_le_univ
      ((Finset.univ.filter fun k : S => z₁ k = w₁ k.1) ∪
        (Finset.univ.filter fun k : S => z₁ k = w₂ k.1))
    rw [Finset.card_union_of_disjoint hdis, hS_fintype] at hsub
    exact hsub
  have hd1 : ∀ z₁ : S → Fin q,
      hammingDist (fun k : S => w₁ k.1) z₁ = d - m₁ z₁ := fun z₁ => by
    rw [hammingDist_eq_card]
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset S))
      (p := fun k => w₁ k.1 ≠ z₁ k)
    have hsw : (Finset.univ.filter fun k : S => ¬ w₁ k.1 ≠ z₁ k).card = m₁ z₁ :=
      Finset.card_bij (fun k _ => k)
        (fun k hk => by simpa [m₁, eq_comm] using hk)
        (fun _ _ _ _ h => h)
        (fun k hk => ⟨k, by simpa [m₁, eq_comm] using hk, rfl⟩)
    have hm1 : m₁ z₁ ≤ d := by have := hdisj z₁; omega
    rw [hsw, Finset.card_univ, hS_fintype] at hpart
    omega
  have hd2 : ∀ z₁ : S → Fin q,
      hammingDist (fun k : S => w₂ k.1) z₁ = d - m₂ z₁ := fun z₁ => by
    rw [hammingDist_eq_card]
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset S))
      (p := fun k => w₂ k.1 ≠ z₁ k)
    have hsw : (Finset.univ.filter fun k : S => ¬ w₂ k.1 ≠ z₁ k).card = m₂ z₁ :=
      Finset.card_bij (fun k _ => k)
        (fun k hk => by simpa [m₂, eq_comm] using hk)
        (fun _ _ _ _ h => h)
        (fun k hk => ⟨k, by simpa [m₂, eq_comm] using hk, rfl⟩)
    have hm2 : m₂ z₁ ≤ d := by have := hdisj z₁; omega
    rw [hsw, Finset.card_univ, hS_fintype] at hpart
    omega
  have hSc_eq : ∀ z₂ : {k : Fin length // k ∉ S} → Fin q,
      hammingDist (fun k : {k : Fin length // k ∉ S} => w₂ k.1) z₂ =
      hammingDist (fun k : {k : Fin length // k ∉ S} => w₁ k.1) z₂ := fun z₂ => by
    simp only [hammingDist_eq_card]
    congr 1; ext k; simp [heqSc k]
  have hEquiv : (Finset.univ.filter fun z : Word q length =>
      hammingDist w₁ z ≤ radius ∧ hammingDist w₂ z ≤ radius).card =
      (Finset.univ.filter fun p : (S → Fin q) × ({k : Fin length // k ∉ S} → Fin q) =>
        (d - min (m₁ p.1) (m₂ p.1)) ≤ radius ∧
        hammingDist (fun k : {k : Fin length // k ∉ S} => w₁ k.1) p.2 ≤
          radius - (d - min (m₁ p.1) (m₂ p.1))).card := by
    refine Finset.card_equiv (splitSubset S (Fin q)) ?_
    intro z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, splitSubset, Equiv.coe_fn_mk]
    rw [hammingDist_splitSubset S w₁ z, hammingDist_splitSubset S w₂ z, hd1, hd2, hSc_eq]
    have hm1_le : m₁ (fun k : S => z k.1) ≤ d := by
      have := hdisj (fun k : S => z k.1); omega
    have hm2_le : m₂ (fun k : S => z k.1) ≤ d := by
      have := hdisj (fun k : S => z k.1); omega
    omega
  rw [hEquiv]
  have hprod : (Finset.univ.filter fun p : (S → Fin q) × ({k : Fin length // k ∉ S} → Fin q) =>
      (d - min (m₁ p.1) (m₂ p.1)) ≤ radius ∧
      hammingDist (fun k : {k : Fin length // k ∉ S} => w₁ k.1) p.2 ≤
        radius - (d - min (m₁ p.1) (m₂ p.1))).card =
      ∑ z₁ : S → Fin q,
        if d - min (m₁ z₁) (m₂ z₁) ≤ radius then
          ballVolume q (length - d) (radius - (d - min (m₁ z₁) (m₂ z₁)))
        else 0 := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    by_cases hr : d - min (m₁ z₁) (m₂ z₁) ≤ radius
    · simp only [hr, true_and, ↓reduceIte, ← Finset.card_filter]
      exact ballCard_fintype q (length - d) (radius - (d - min (m₁ z₁) (m₂ z₁))) hq hSc_fintype _
    · simp [hr]
  rw [hprod]
  have hsum_ij : (∑ z₁ : S → Fin q,
      if d - min (m₁ z₁) (m₂ z₁) ≤ radius then
        ballVolume q (length - d) (radius - (d - min (m₁ z₁) (m₂ z₁)))
      else 0) =
      ∑ i ∈ Finset.range (d + 1),
        ∑ j ∈ Finset.range (d - i + 1),
          (Finset.univ.filter fun z₁ : S → Fin q => m₁ z₁ = i ∧ m₂ z₁ = j).card *
            (if d - min i j ≤ radius then
              ballVolume q (length - d) (radius - (d - min i j))
            else 0) := by
    have hsplit : ∀ z₁ : S → Fin q,
        (if d - min (m₁ z₁) (m₂ z₁) ≤ radius then
          ballVolume q (length - d) (radius - (d - min (m₁ z₁) (m₂ z₁)))
        else 0) =
        ∑ i ∈ Finset.range (d + 1),
          ∑ j ∈ Finset.range (d - i + 1),
            if m₁ z₁ = i ∧ m₂ z₁ = j then
              (if d - min i j ≤ radius then
                ballVolume q (length - d) (radius - (d - min i j))
              else 0)
            else 0 := by
      intro z₁
      have hbound := hdisj z₁
      have hi_mem : m₁ z₁ ∈ Finset.range (d + 1) := by rw [Finset.mem_range]; omega
      have hj_mem : m₂ z₁ ∈ Finset.range (d - m₁ z₁ + 1) := by rw [Finset.mem_range]; omega
      symm
      rw [Finset.sum_eq_single (m₁ z₁)
        (fun i _ hi_ne => Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi_ne])
        (fun h => absurd hi_mem h)]
      rw [Finset.sum_eq_single (m₂ z₁)
        (fun j _ hj_ne => by simp [Ne.symm hj_ne])
        (fun h => absurd hj_mem h)]
      simp
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  rw [hsum_ij, intersectionVolume]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hi hj
  have hij : i + j ≤ d := by omega
  have hsc := interSCard_fintype q d i j hq hS_fintype (fun k => w₁ k.1) (fun k => w₂ k.1) hneS
  have heq_f : (Finset.univ.filter fun z₁ : S → Fin q => m₁ z₁ = i ∧ m₂ z₁ = j) =
      Finset.univ.filter fun z₁ : S → Fin q =>
        (Finset.univ.filter fun k => z₁ k = w₁ k.1).card = i ∧
        (Finset.univ.filter fun k => z₁ k = w₂ k.1).card = j := rfl
  rw [heq_f, hsc]
  simp only [interCoeff, hij, ↓reduceIte]
  by_cases hcond : d - min i j ≤ radius <;> simp [hcond] <;> ring

private lemma hammingDist_symm_word {q length : ℕ} (u v : Word q length) :
    hammingDist u v = hammingDist v u := by
  simp only [hammingDist_eq_card]
  congr 1; ext k; simp [ne_comm]

private lemma card_avoiding_single (q length radius draws : ℕ) (hq : 0 < q)
    (w : Word q length) :
    (Finset.univ.filter fun centers : Sample q length draws =>
      ∀ i : Fin draws, ¬ hammingDist (centers i) w ≤ radius).card =
      (q ^ length - ballVolume q length radius) ^ draws := by
  let A : Finset (Word q length) :=
    Finset.univ.filter fun c => ¬ hammingDist c w ≤ radius
  have hA_card : A.card = q ^ length - ballVolume q length radius := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Word q length)))
      (p := fun c => hammingDist c w ≤ radius)
    have hball : (Finset.univ.filter fun c : Word q length => hammingDist c w ≤ radius).card =
        ballVolume q length radius := by
      have heq : (Finset.univ.filter fun c : Word q length => hammingDist c w ≤ radius) =
          Finset.univ.filter fun c => hammingDist w c ≤ radius := by
        ext c; simp [hammingDist_symm_word]
      rw [heq]
      exact ballCard q length radius hq w
    have huniv : (Finset.univ : Finset (Word q length)).card = q ^ length := by
      simp [Word]
    change (Finset.univ.filter fun c : Word q length => ¬ hammingDist c w ≤ radius).card = _
    omega
  have hpi : (Finset.univ.filter fun centers : Sample q length draws =>
      ∀ i : Fin draws, ¬ hammingDist (centers i) w ≤ radius) =
      Fintype.piFinset (fun _ : Fin draws => A) := by
    ext centers
    simp [A, Fintype.mem_piFinset]
  rw [hpi, Fintype.card_piFinset]
  simp [hA_card]

private lemma card_avoiding_pair (q length radius draws : ℕ) (hq : 0 < q)
    (w₁ w₂ : Word q length) :
    (Finset.univ.filter fun centers : Sample q length draws =>
      (∀ i : Fin draws, ¬ hammingDist (centers i) w₁ ≤ radius) ∧
      (∀ i : Fin draws, ¬ hammingDist (centers i) w₂ ≤ radius)).card =
      (q ^ length - (2 * ballVolume q length radius -
        intersectionVolume q length radius (hammingDist w₁ w₂))) ^ draws := by
  let B₁ : Finset (Word q length) := Finset.univ.filter fun c => hammingDist w₁ c ≤ radius
  let B₂ : Finset (Word q length) := Finset.univ.filter fun c => hammingDist w₂ c ≤ radius
  have hB1 : B₁.card = ballVolume q length radius := ballCard q length radius hq w₁
  have hB2 : B₂.card = ballVolume q length radius := ballCard q length radius hq w₂
  have hInt : (B₁ ∩ B₂).card = intersectionVolume q length radius (hammingDist w₁ w₂) := by
    have heq : B₁ ∩ B₂ = Finset.univ.filter fun z : Word q length =>
        hammingDist w₁ z ≤ radius ∧ hammingDist w₂ z ≤ radius := by
      ext z; simp [B₁, B₂]
    rw [heq]
    exact intersectionCard q length radius (hammingDist w₁ w₂) hq w₁ w₂ rfl
  have hUni : (B₁ ∪ B₂).card = 2 * ballVolume q length radius -
      intersectionVolume q length radius (hammingDist w₁ w₂) := by
    have hinc := Finset.card_union_add_card_inter B₁ B₂
    rw [hB1, hB2, hInt] at hinc
    omega
  let A : Finset (Word q length) :=
    Finset.univ.filter fun c => ¬ hammingDist c w₁ ≤ radius ∧ ¬ hammingDist c w₂ ≤ radius
  have hA_card : A.card = q ^ length - (B₁ ∪ B₂).card := by
    have hcomp : A = Finset.univ \ (B₁ ∪ B₂) := by
      ext c
      simp only [A, B₁, B₂, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union,
        Finset.mem_univ, true_and]
      simp only [hammingDist_symm_word c w₁, hammingDist_symm_word c w₂]
      tauto
    rw [hcomp, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ]
    simp [Word]
  have hpi : (Finset.univ.filter fun centers : Sample q length draws =>
      (∀ i : Fin draws, ¬ hammingDist (centers i) w₁ ≤ radius) ∧
      (∀ i : Fin draws, ¬ hammingDist (centers i) w₂ ≤ radius)) =
      Fintype.piFinset (fun _ : Fin draws => A) := by
    ext centers
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro ⟨h1, h2⟩ i; exact ⟨h1 i, h2 i⟩
    · intro h; exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  rw [hpi, Fintype.card_piFinset]
  simp [hA_card, hUni]

private lemma card_covered_single (q length radius draws : ℕ) (hq : 0 < q)
    (w : Word q length) :
    ((Finset.univ.filter fun centers : Sample q length draws =>
        ∃ i : Fin draws, hammingDist (centers i) w ≤ radius).card : ℚ) =
      ((q ^ length : ℕ) : ℚ) ^ draws *
        (1 - (1 - (ballVolume q length radius : ℚ) / ((q ^ length : ℕ) : ℚ)) ^ draws) := by
  have hNpos : (0 : ℚ) < ((q ^ length : ℕ) : ℚ) := by positivity
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Sample q length draws)))
    (p := fun centers => ∃ i : Fin draws, hammingDist (centers i) w ≤ radius)
  have hnot : (Finset.univ.filter fun centers : Sample q length draws =>
      ¬ ∃ i : Fin draws, hammingDist (centers i) w ≤ radius).card =
      (q ^ length - ballVolume q length radius) ^ draws := by
    simp_rw [not_exists]
    exact card_avoiding_single q length radius draws hq w
  have hVle : ballVolume q length radius ≤ q ^ length := by
    rw [← ballCard q length radius hq w]
    have := Finset.card_filter_le (Finset.univ : Finset (Word q length))
      (fun u => hammingDist w u ≤ radius)
    simpa [Word] using this
  have htot : (Finset.univ : Finset (Sample q length draws)).card = (q ^ length) ^ draws := by
    simp [Sample, Word]
  rw [hnot, htot] at hpart
  have hc : (Finset.univ.filter fun centers : Sample q length draws =>
      ∃ i : Fin draws, hammingDist (centers i) w ≤ radius).card =
      (q ^ length) ^ draws - (q ^ length - ballVolume q length radius) ^ draws := by omega
  have hpow_le : (q ^ length - ballVolume q length radius) ^ draws ≤ (q ^ length) ^ draws :=
    Nat.pow_le_pow_left (Nat.sub_le _ _) _
  rw [hc, Nat.cast_sub hpow_le, Nat.cast_pow (q ^ length) draws,
    Nat.cast_pow (q ^ length - ballVolume q length radius) draws, Nat.cast_sub hVle]
  have hfrac : (1 - (ballVolume q length radius : ℚ) / ((q ^ length : ℕ) : ℚ)) =
      (((q ^ length : ℕ) : ℚ) - (ballVolume q length radius : ℚ)) / ((q ^ length : ℕ) : ℚ) := by
    field_simp
  rw [hfrac, div_pow]
  field_simp

private lemma card_covered_pair (q length radius draws : ℕ) (hq : 0 < q)
    (w₁ w₂ : Word q length) :
    ((Finset.univ.filter fun centers : Sample q length draws =>
        (∃ i : Fin draws, hammingDist (centers i) w₁ ≤ radius) ∧
        (∃ i : Fin draws, hammingDist (centers i) w₂ ≤ radius)).card : ℚ) =
      ((q ^ length : ℕ) : ℚ) ^ draws *
        (1 - 2 * (1 - (ballVolume q length radius : ℚ) / ((q ^ length : ℕ) : ℚ)) ^ draws +
          (1 - (2 * (ballVolume q length radius : ℚ) -
            (intersectionVolume q length radius (hammingDist w₁ w₂) : ℚ)) /
            ((q ^ length : ℕ) : ℚ)) ^ draws) := by
  have hNpos : (0 : ℚ) < ((q ^ length : ℕ) : ℚ) := by positivity
  let U : Finset (Sample q length draws) := Finset.univ
  let P₁ : Sample q length draws → Prop := fun c => ∃ i : Fin draws, hammingDist (c i) w₁ ≤ radius
  let P₂ : Sample q length draws → Prop := fun c => ∃ i : Fin draws, hammingDist (c i) w₂ ≤ radius
  let A₁ := U.filter fun c => ¬ P₁ c
  let A₂ := U.filter fun c => ¬ P₂ c
  have hinc : (A₁ ∪ A₂).card + (A₁ ∩ A₂).card = A₁.card + A₂.card :=
    Finset.card_union_add_card_inter A₁ A₂
  have hcomp : U.filter (fun c => P₁ c ∧ P₂ c) = U \ (A₁ ∪ A₂) := by
    ext c
    simp only [U, A₁, A₂, P₁, P₂, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_univ, true_and]
    tauto
  have hcov : ((U.filter (fun c => P₁ c ∧ P₂ c)).card : ℚ) =
      (U.card : ℚ) - (A₁.card : ℚ) - (A₂.card : ℚ) + ((A₁ ∩ A₂).card : ℚ) := by
    rw [hcomp, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _)]
    have hle : (A₁ ∪ A₂).card ≤ U.card := Finset.card_le_univ _
    have hincQ : ((A₁ ∪ A₂).card : ℚ) + ((A₁ ∩ A₂).card : ℚ) = (A₁.card : ℚ) + (A₂.card : ℚ) := by
      exact_mod_cast hinc
    rw [Nat.cast_sub hle]
    linarith
  have hA1 : A₁.card = (q ^ length - ballVolume q length radius) ^ draws := by
    simp only [A₁, U, P₁, not_exists]
    exact card_avoiding_single q length radius draws hq w₁
  have hA2 : A₂.card = (q ^ length - ballVolume q length radius) ^ draws := by
    simp only [A₂, U, P₂, not_exists]
    exact card_avoiding_single q length radius draws hq w₂
  have hA12 : (A₁ ∩ A₂).card =
      (q ^ length - (2 * ballVolume q length radius -
        intersectionVolume q length radius (hammingDist w₁ w₂))) ^ draws := by
    have heq : A₁ ∩ A₂ = U.filter fun c => (∀ i, ¬ hammingDist (c i) w₁ ≤ radius) ∧
        (∀ i, ¬ hammingDist (c i) w₂ ≤ radius) := by
      ext c
      simp only [A₁, A₂, U, P₁, P₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and, not_exists]
    rw [heq]
    exact card_avoiding_pair q length radius draws hq w₁ w₂
  have hU : U.card = (q ^ length) ^ draws := by simp [U, Sample, Word]
  have hVle : ballVolume q length radius ≤ q ^ length := by
    rw [← ballCard q length radius hq w₁]
    have := Finset.card_filter_le (Finset.univ : Finset (Word q length))
      (fun u => hammingDist w₁ u ≤ radius)
    simpa [Word] using this
  let B₁ : Finset (Word q length) := Finset.univ.filter fun c => hammingDist w₁ c ≤ radius
  let B₂ : Finset (Word q length) := Finset.univ.filter fun c => hammingDist w₂ c ≤ radius
  have hB1 : B₁.card = ballVolume q length radius := ballCard q length radius hq w₁
  have hB2 : B₂.card = ballVolume q length radius := ballCard q length radius hq w₂
  have hInt : (B₁ ∩ B₂).card = intersectionVolume q length radius (hammingDist w₁ w₂) := by
    have heq : B₁ ∩ B₂ = Finset.univ.filter fun z : Word q length =>
        hammingDist w₁ z ≤ radius ∧ hammingDist w₂ z ≤ radius := by
      ext z; simp [B₁, B₂]
    rw [heq]
    exact intersectionCard q length radius (hammingDist w₁ w₂) hq w₁ w₂ rfl
  have hI_le : intersectionVolume q length radius (hammingDist w₁ w₂) ≤
      2 * ballVolume q length radius := by
    have h1 : (B₁ ∩ B₂).card ≤ B₁.card := Finset.card_le_card Finset.inter_subset_left
    rw [hB1, hInt] at h1
    omega
  have hU_le : 2 * ballVolume q length radius -
      intersectionVolume q length radius (hammingDist w₁ w₂) ≤ q ^ length := by
    have hinc' := Finset.card_union_add_card_inter B₁ B₂
    rw [hB1, hB2, hInt] at hinc'
    have hle : (B₁ ∪ B₂).card ≤ q ^ length := by
      have := Finset.card_le_univ (B₁ ∪ B₂)
      simpa [Word] using this
    omega
  change ((U.filter (fun c => P₁ c ∧ P₂ c)).card : ℚ) = _
  rw [hcov, hU, hA1, hA2, hA12, Nat.cast_pow (q ^ length) draws,
    Nat.cast_pow (q ^ length - ballVolume q length radius) draws,
    Nat.cast_pow (q ^ length - (2 * ballVolume q length radius -
      intersectionVolume q length radius (hammingDist w₁ w₂))) draws,
    Nat.cast_sub hVle, Nat.cast_sub hU_le, Nat.cast_sub hI_le, Nat.cast_mul, Nat.cast_ofNat]
  have hfrac1 : (1 - (ballVolume q length radius : ℚ) / ((q ^ length : ℕ) : ℚ)) =
      (((q ^ length : ℕ) : ℚ) - (ballVolume q length radius : ℚ)) / ((q ^ length : ℕ) : ℚ) := by
    field_simp
  have hfrac2 : (1 - (2 * (ballVolume q length radius : ℚ) -
      (intersectionVolume q length radius (hammingDist w₁ w₂) : ℚ)) / ((q ^ length : ℕ) : ℚ)) =
      (((q ^ length : ℕ) : ℚ) - (2 * (ballVolume q length radius : ℚ) -
        (intersectionVolume q length radius (hammingDist w₁ w₂) : ℚ))) /
        ((q ^ length : ℕ) : ℚ) := by
    field_simp
  rw [hfrac1, hfrac2, div_pow, div_pow]
  field_simp
  ring

private lemma main_proof : type_of% @OMA.S_mo_102086.main := by
  intro q length radius draws hq
  dsimp only
  have hNpos : (0 : ℚ) < ((q ^ length : ℕ) : ℚ) := by positivity
  have hSamp_card : (Fintype.card (Sample q length draws) : ℚ) =
      ((q ^ length : ℕ) : ℚ) ^ draws := by
    simp [Sample, Word]
  have hWord_card : (Finset.univ : Finset (Word q length)).card = q ^ length := by
    simp [Word]
  have hmean : meanCoverage q length radius draws =
      ((q ^ length : ℕ) : ℚ) *
        (1 - (1 - (ballVolume q length radius : ℚ) / ((q ^ length : ℕ) : ℚ)) ^ draws) := by
    rw [meanCoverage, uniformAverage, hSamp_card]
    have hsum : (∑ centers : Sample q length draws, (coveredSize radius centers : ℚ)) =
        ∑ word : Word q length,
          ((Finset.univ.filter fun centers : Sample q length draws =>
            ∃ i : Fin draws, hammingDist (centers i) word ≤ radius).card : ℚ) := by
      simp only [coveredSize, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
      rw [Finset.sum_comm]
    rw [hsum]
    simp_rw [card_covered_single q length radius draws hq]
    rw [Finset.sum_const, hWord_card, nsmul_eq_mul]
    have hpow_ne : (((q ^ length : ℕ) : ℚ) ^ draws) ≠ 0 := by positivity
    rw [← mul_assoc, mul_comm (((q ^ length : ℕ) : ℚ)), mul_assoc, mul_div_cancel_left₀ _ hpow_ne]
  refine ⟨hmean, ?_⟩
  rw [varianceCoverage, uniformAverage]
  have hvar_split : (∑ x : Sample q length draws,
        ((coveredSize radius x : ℚ) - meanCoverage q length radius draws) ^ 2) /
      (Fintype.card (Sample q length draws) : ℚ) =
      (∑ x : Sample q length draws, (coveredSize radius x : ℚ) ^ 2) /
        (Fintype.card (Sample q length draws) : ℚ) -
      (meanCoverage q length radius draws) ^ 2 := by
    have hcard_ne : (Fintype.card (Sample q length draws) : ℚ) ≠ 0 := by
      rw [hSamp_card]; positivity
    have hμ : (∑ x : Sample q length draws, (coveredSize radius x : ℚ)) =
        (Fintype.card (Sample q length draws) : ℚ) * meanCoverage q length radius draws := by
      rw [meanCoverage, uniformAverage, mul_div_cancel₀ _ hcard_ne]
    have hsum_sq : (∑ x : Sample q length draws,
        ((coveredSize radius x : ℚ) - meanCoverage q length radius draws) ^ 2) =
        (∑ x : Sample q length draws, (coveredSize radius x : ℚ) ^ 2) -
        2 * meanCoverage q length radius draws *
          (∑ x : Sample q length draws, (coveredSize radius x : ℚ)) +
        (Fintype.card (Sample q length draws) : ℚ) * (meanCoverage q length radius draws) ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [hsum_sq, hμ]
    field_simp [hcard_ne]
    ring
  rw [hvar_split, hSamp_card]
  have hsum2 : (∑ centers : Sample q length draws, (coveredSize radius centers : ℚ) ^ 2) =
      ∑ w₁ : Word q length, ∑ w₂ : Word q length,
        ((Finset.univ.filter fun centers : Sample q length draws =>
          (∃ i : Fin draws, hammingDist (centers i) w₁ ≤ radius) ∧
          (∃ i : Fin draws, hammingDist (centers i) w₂ ≤ radius)).card : ℚ) := by
    have hsq : ∀ centers : Sample q length draws, (coveredSize radius centers : ℚ) ^ 2 =
        ∑ w₁ : Word q length, ∑ w₂ : Word q length,
          if (∃ i : Fin draws, hammingDist (centers i) w₁ ≤ radius) ∧
             (∃ i : Fin draws, hammingDist (centers i) w₂ ≤ radius) then (1 : ℚ) else 0 := by
      intro centers
      rw [coveredSize, sq, Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
      split_ifs <;> simp_all
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hsum2]
  simp_rw [card_covered_pair q length radius draws hq]
  have hfiber : ∀ w₁ : Word q length,
      (∑ w₂ : Word q length,
        ((q ^ length : ℕ) : ℚ) ^ draws *
          (1 - 2 * (1 - (ballVolume q length radius : ℚ) / ((q ^ length : ℕ) : ℚ)) ^ draws +
            (1 - (2 * (ballVolume q length radius : ℚ) -
              (intersectionVolume q length radius (hammingDist w₁ w₂) : ℚ)) /
              ((q ^ length : ℕ) : ℚ)) ^ draws)) =
      ((q ^ length : ℕ) : ℚ) ^ draws *
        (((q ^ length : ℕ) : ℚ) *
          (1 - 2 * (1 - (ballVolume q length radius : ℚ) / ((q ^ length : ℕ) : ℚ)) ^ draws) +
          ∑ d ∈ Finset.range (length + 1),
            (shellSize q length d : ℚ) *
              (1 - (2 * (ballVolume q length radius : ℚ) -
                (intersectionVolume q length radius d : ℚ)) / ((q ^ length : ℕ) : ℚ)) ^ draws) := by
    intro w₁
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_const, hWord_card, nsmul_eq_mul]
    congr 1
    have hmaps : ∀ w₂ ∈ (Finset.univ : Finset (Word q length)),
        hammingDist w₁ w₂ ∈ Finset.range (length + 1) := fun w₂ _ => by
      have hle : hammingDist w₁ w₂ ≤ length := by
        rw [hammingDist_eq_card]
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin length)) _
      rw [Finset.mem_range]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hconst : ∀ w₂ ∈ Finset.univ.filter (fun x : Word q length => hammingDist w₁ x = d),
        (1 - (2 * (ballVolume q length radius : ℚ) -
          (intersectionVolume q length radius (hammingDist w₁ w₂) : ℚ)) /
          ((q ^ length : ℕ) : ℚ)) ^ draws =
        (1 - (2 * (ballVolume q length radius : ℚ) -
          (intersectionVolume q length radius d : ℚ)) /
          ((q ^ length : ℕ) : ℚ)) ^ draws := by
      intro w₂ hw₂
      rw [(Finset.mem_filter.mp hw₂).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, shellCard q length d hq w₁, nsmul_eq_mul]
  simp_rw [hfiber]
  rw [Finset.sum_const, hWord_card, nsmul_eq_mul, hmean]
  have hpow_ne : (((q ^ length : ℕ) : ℚ) ^ draws) ≠ 0 := by positivity
  rw [← mul_assoc, mul_comm (((q ^ length : ℕ) : ℚ)), mul_assoc, mul_div_cancel_left₀ _ hpow_ne]
  have h2draws : (1 - (ballVolume q length radius : ℚ) / ((q ^ length : ℕ) : ℚ)) ^ (2 * draws) =
      ((1 - (ballVolume q length radius : ℚ) / ((q ^ length : ℕ) : ℚ)) ^ draws) ^ 2 := by
    rw [mul_comm, pow_mul]
  rw [h2draws]
  ring

end OMA.S_mo_102086_proof

open OMA.S_mo_102086_proof in
theorem OMA.solution : type_of% @OMA.S_mo_102086.main := main_proof
