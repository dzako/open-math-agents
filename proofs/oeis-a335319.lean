import OMAStatements.S_oeis_a335319
import Mathlib

namespace OMA.Aux335319

open Finset Filter Topology

/- coefficient-list polynomials -/

noncomputable def peval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: l, x => (a : ℝ) + x * peval l x

def pevalQ : List ℤ → ℚ → ℚ
  | [], _ => 0
  | a :: l, x => (a : ℚ) + x * pevalQ l x

def padd : List ℤ → List ℤ → List ℤ
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: padd l m

def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: l, m => padd (m.map (a * ·)) (0 :: pmul l m)

def fac (k : ℕ) : List ℤ := 1 :: (List.replicate (k - 1) 0 ++ [-1])

def mul1 (k : ℕ) (acc : List ℤ) : List ℤ := padd acc (List.replicate k 0 ++ acc.map ((-1) * ·))

def mulFac (k : ℕ) : ℕ → List ℤ → List ℤ
  | 0, acc => acc
  | n + 1, acc => mul1 k (mulFac k n acc)

def posPoly : List (ℕ × ℤ) → List ℤ
  | [] => [1]
  | q :: t => mulFac q.1 q.2.toNat (posPoly t)

def negPoly : List (ℕ × ℤ) → List ℤ
  | [] => [1]
  | q :: t => mulFac q.1 (-q.2).toNat (negPoly t)

def absL (l : List ℤ) : List ℤ := l.map (fun a => |a|)

noncomputable def posR : List (ℕ × ℤ) → ℝ → ℝ
  | [], _ => 1
  | q :: t, x => (1 - x ^ q.1) ^ q.2.toNat * posR t x

noncomputable def negR : List (ℕ × ℤ) → ℝ → ℝ
  | [], _ => 1
  | q :: t, x => (1 - x ^ q.1) ^ (-q.2).toNat * negR t x

noncomputable def prodZ : List (ℕ × ℤ) → ℝ → ℝ
  | [], _ => 1
  | q :: t, x => (1 - x ^ q.1) ^ q.2 * prodZ t x

def prodZQ : List (ℕ × ℤ) → ℚ → ℚ
  | [], _ => 1
  | q :: t, x => (1 - x ^ q.1) ^ q.2 * prodZQ t x

lemma peval_cons (a : ℤ) (l : List ℤ) (x : ℝ) : peval (a :: l) x = a + x * peval l x := rfl

lemma peval_padd : ∀ (l m : List ℤ) (x : ℝ), peval (padd l m) x = peval l x + peval m x
  | [], m, x => by simp [padd, peval]
  | a :: l, [], x => by simp [padd, peval]
  | a :: l, b :: m, x => by
    simp only [padd, peval, peval_padd l m x]; push_cast; ring

lemma peval_map_mul (a : ℤ) : ∀ (m : List ℤ) (x : ℝ), peval (m.map (a * ·)) x = a * peval m x
  | [], x => by simp [peval]
  | b :: m, x => by simp only [List.map, peval, peval_map_mul a m x]; push_cast; ring

lemma peval_pmul : ∀ (l m : List ℤ) (x : ℝ), peval (pmul l m) x = peval l x * peval m x
  | [], m, x => by simp [pmul, peval]
  | a :: l, m, x => by
    simp only [pmul, peval_padd, peval_map_mul, peval, peval_pmul l m x]; push_cast; ring

lemma peval_replicate_append (l : List ℤ) (x : ℝ) : ∀ m : ℕ,
    peval (List.replicate m 0 ++ l) x = x ^ m * peval l x
  | 0 => by simp
  | m + 1 => by
    simp only [List.replicate_succ, List.cons_append, peval, peval_replicate_append l x m]
    push_cast; ring

lemma peval_fac (k : ℕ) (hk : 1 ≤ k) (x : ℝ) : peval (fac k) x = 1 - x ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [fac, Nat.add_sub_cancel, peval, peval_replicate_append]
  push_cast; ring

lemma peval_mulFac (k : ℕ) (hk : 1 ≤ k) (x : ℝ) (acc : List ℤ) : ∀ n : ℕ,
    peval (mulFac k n acc) x = (1 - x ^ k) ^ n * peval acc x
  | 0 => by simp [mulFac]
  | n + 1 => by
    simp only [mulFac, mul1, peval_padd, peval_replicate_append, peval_map_mul,
      peval_mulFac k hk x acc n]; push_cast; ring

lemma peval_posPoly (x : ℝ) : ∀ bs : List (ℕ × ℤ), (∀ q ∈ bs, 1 ≤ q.1) →
    peval (posPoly bs) x = posR bs x
  | [], _ => by simp [posPoly, posR, peval]
  | q :: t, h => by
    simp only [posPoly, posR]
    rw [peval_mulFac _ (h q (by simp)), peval_posPoly x t (fun r hr => h r (by simp [hr]))]

lemma peval_negPoly (x : ℝ) : ∀ bs : List (ℕ × ℤ), (∀ q ∈ bs, 1 ≤ q.1) →
    peval (negPoly bs) x = negR bs x
  | [], _ => by simp [negPoly, negR, peval]
  | q :: t, h => by
    simp only [negPoly, negR]
    rw [peval_mulFac _ (h q (by simp)), peval_negPoly x t (fun r hr => h r (by simp [hr]))]

lemma one_sub_pow_pos {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (k : ℕ) (hk : 1 ≤ k) : 0 < 1 - x ^ k := by
  have : x ^ k < 1 := pow_lt_one₀ h0 h1 (by omega)
  linarith

lemma negR_pos {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : ∀ bs : List (ℕ × ℤ), (∀ q ∈ bs, 1 ≤ q.1) →
    0 < negR bs x
  | [], _ => by simp [negR]
  | q :: t, h => by
    simp only [negR]
    exact mul_pos (pow_pos (one_sub_pow_pos h0 h1 _ (h q (by simp))) _)
      (negR_pos h0 h1 t (fun r hr => h r (by simp [hr])))

lemma prodZ_pos {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : ∀ bs : List (ℕ × ℤ), (∀ q ∈ bs, 1 ≤ q.1) →
    0 < prodZ bs x
  | [], _ => by simp [prodZ]
  | q :: t, h => by
    simp only [prodZ]
    exact mul_pos (zpow_pos (one_sub_pow_pos h0 h1 _ (h q (by simp))) _)
      (prodZ_pos h0 h1 t (fun r hr => h r (by simp [hr])))

lemma zpow_mul_toNat {y : ℝ} (hy : y ≠ 0) (b : ℤ) : y ^ b * y ^ (-b).toNat = y ^ b.toNat := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg b
  · simp
  · simp only [neg_neg, Int.toNat_natCast]
    have : (-(n : ℤ)).toNat = 0 := by omega
    rw [this, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hy), pow_zero]

lemma prodZ_mul_negR {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : ∀ bs : List (ℕ × ℤ), (∀ q ∈ bs, 1 ≤ q.1) →
    prodZ bs x * negR bs x = posR bs x
  | [], _ => by simp [prodZ, negR, posR]
  | q :: t, h => by
    simp only [prodZ, negR, posR]
    have hy := (one_sub_pow_pos h0 h1 _ (h q (by simp))).ne'
    rw [← prodZ_mul_negR h0 h1 t (fun r hr => h r (by simp [hr]))]
    linear_combination (prodZ t x * negR t x) * zpow_mul_toNat hy q.2

lemma log_prodZ {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : ∀ bs : List (ℕ × ℤ), (∀ q ∈ bs, 1 ≤ q.1) →
    Real.log (prodZ bs x) = (bs.map (fun q => (q.2 : ℝ) * Real.log (1 - x ^ q.1))).sum
  | [], _ => by simp [prodZ]
  | q :: t, h => by
    simp only [prodZ, List.map_cons, List.sum_cons]
    have hy := one_sub_pow_pos h0 h1 _ (h q (by simp))
    rw [Real.log_mul (zpow_pos hy _).ne' (prodZ_pos h0 h1 t (fun r hr => h r (by simp [hr]))).ne',
      Real.log_zpow, log_prodZ h0 h1 t (fun r hr => h r (by simp [hr]))]

lemma pevalQ_cast : ∀ (l : List ℤ) (q : ℚ), ((pevalQ l q : ℚ) : ℝ) = peval l (q : ℝ)
  | [], q => by simp [pevalQ, peval]
  | a :: l, q => by simp [pevalQ, peval, pevalQ_cast l q]

lemma prodZQ_cast : ∀ (bs : List (ℕ × ℤ)) (q : ℚ), ((prodZQ bs q : ℚ) : ℝ) = prodZ bs (q : ℝ)
  | [], q => by simp [prodZQ, prodZ]
  | b :: t, q => by simp [prodZQ, prodZ, prodZQ_cast t q]

lemma abs_peval_le : ∀ (l : List ℤ) (x : ℝ), |peval l x| ≤ peval (absL l) |x|
  | [], x => by simp [peval, absL]
  | a :: l, x => by
    have ih := abs_peval_le l x
    simp only [absL, List.map_cons, peval] at ih ⊢
    calc |(a : ℝ) + x * peval l x| ≤ |(a : ℝ)| + |x| * |peval l x| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ _ := by push_cast; gcongr

lemma peval_absL_nonneg : ∀ (l : List ℤ) (x : ℝ), 0 ≤ x → 0 ≤ peval (absL l) x
  | [], x, _ => by simp [peval, absL]
  | a :: l, x, hx => by
    have ih := peval_absL_nonneg l x hx
    simp only [absL, List.map_cons, peval] at ih ⊢
    push_cast; positivity

lemma peval_absL_mono : ∀ (l : List ℤ) (x y : ℝ), 0 ≤ x → x ≤ y →
    peval (absL l) x ≤ peval (absL l) y
  | [], x, y, _, _ => by simp [peval, absL]
  | a :: l, x, y, hx, hxy => by
    have ih := peval_absL_mono l x y hx hxy
    have h0 := peval_absL_nonneg l x hx
    have hy : 0 ≤ y := hx.trans hxy
    simp only [absL, List.map_cons, peval] at ih h0 ⊢
    gcongr

lemma peval_append (l m : List ℤ) (x : ℝ) :
    peval (l ++ m) x = peval l x + x ^ l.length * peval m x := by
  induction l with
  | nil => simp [peval]
  | cons a l ih => simp only [List.cons_append, peval, ih, List.length_cons]; ring

lemma peval_zero_list : ∀ (l : List ℤ) (x : ℝ), l.all (· == 0) = true → peval l x = 0
  | [], _, _ => rfl
  | a :: l, x, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [peval, h.1, peval_zero_list l x h.2]


/- tails of zeta via inverse factorials -/

noncomputable def Tr : ℕ → ℝ → ℝ
  | 0, _ => 1
  | j + 1, x => Tr j x / (x + j)

def PN (N : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => PN N j * (N + j)

lemma PN_pos (N : ℕ) (hN : 1 ≤ N) : ∀ j, 0 < PN N j
  | 0 => by simp [PN]
  | j + 1 => by simp only [PN]; have := PN_pos N hN j; positivity

lemma Tr_PN (N : ℕ) : ∀ j, Tr j N = ((PN N j : ℕ) : ℝ)⁻¹
  | 0 => by simp [Tr, PN]
  | j + 1 => by simp [Tr, PN, Tr_PN N j, div_eq_mul_inv, mul_inv]; ring

lemma ceil_div_ge (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  have h3 : a ≤ (a + b - 1) / b * b := by
    rw [mul_comm]
    generalize (a + b - 1) / b = q at *
    generalize (a + b - 1) % b = r at *
    generalize b * q = t at *
    omega
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast h3

lemma fl_le (S d : ℕ) (hS : 0 < S) (hd : 0 < d) : (((S / d : ℕ) : ℝ)) / S ≤ ((d : ℝ))⁻¹ := by
  have := Nat.cast_div_le (α := ℝ) (m := S) (n := d)
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  rw [div_le_iff₀ hS']
  calc ((S / d : ℕ) : ℝ) ≤ (S : ℝ) / d := this
    _ = _ := by ring

lemma le_ce (S d : ℕ) (hS : 0 < S) (hd : 0 < d) : ((d : ℝ))⁻¹ ≤ (((S + d - 1) / d : ℕ) : ℝ) / S := by
  have := ceil_div_ge S d hd
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  rw [le_div_iff₀ hS']
  calc (d : ℝ)⁻¹ * S = (S : ℝ) / d := by ring
    _ ≤ _ := this

lemma Tr_pos {x : ℝ} (hx : 0 < x) : ∀ j, 0 < Tr j x
  | 0 => by simp [Tr]
  | j + 1 => by simp only [Tr]; have := Tr_pos hx j; positivity

lemma Tr_shift {x : ℝ} (hx : 0 < x) : ∀ j, Tr j (x + 1) = x * Tr (j + 1) x
  | 0 => by simp [Tr]; field_simp
  | j + 1 => by
    simp only [Tr] at *
    rw [Tr_shift hx j]
    simp only [Tr]
    have h1 : (0 : ℝ) < x + j := by positivity
    have h2 : (0 : ℝ) < x + 1 + j := by positivity
    have h3 : (0 : ℝ) < x + ((j + 1 : ℕ) : ℝ) := by positivity
    field_simp
    push_cast; ring

lemma Tr_tele {x : ℝ} (hx : 0 < x) (j : ℕ) : Tr j x - Tr j (x + 1) = j * Tr (j + 1) x := by
  rw [Tr_shift hx]
  have : Tr j x = Tr (j + 1) x * (x + j) := by
    simp only [Tr]; field_simp
  rw [this]; ring

lemma Tr_le {x : ℝ} (hx : 1 ≤ x) : ∀ j, 1 ≤ j → Tr j x ≤ 1 / x
  | 0, h => by omega
  | 1, _ => by simp [Tr]
  | j + 2, _ => by
    have ih := Tr_le hx (j + 1) (by omega)
    have hp := Tr_pos (by linarith) (j + 1) (x := x)
    simp only [Tr] at ih hp ⊢
    have h1 : 1 ≤ x + ((j + 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by positivity
      linarith
    calc Tr j x / (x + ↑j) / (x + ↑(j + 1)) ≤ Tr j x / (x + ↑j) / 1 := by
          apply div_le_div_of_nonneg_left hp.le one_pos h1
      _ ≤ 1 / x := by simpa using ih

lemma hasSum_Tr (N : ℕ) (hN : 1 ≤ N) (j : ℕ) (hj : 1 ≤ j) :
    HasSum (fun n : ℕ => Tr (j + 1) ((n : ℝ) + N)) (Tr j N / j) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  set u : ℕ → ℝ := fun n => Tr j ((n : ℝ) + N)
  have key : ∀ n : ℕ, Tr (j + 1) ((n : ℝ) + N) = (u n - u (n + 1)) / j := by
    intro n
    have hp : (0 : ℝ) < (n : ℝ) + N := by positivity
    have := Tr_tele hp j
    simp only [u]
    rw [show ((n + 1 : ℕ) : ℝ) + N = (n : ℝ) + N + 1 by push_cast; ring, this]
    field_simp
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => (Tr_pos (by positivity) _).le)]
  have hs : ∀ n, ∑ i ∈ range n, Tr (j + 1) ((i : ℝ) + N) = (u 0 - u n) / j := by
    intro n
    simp_rw [key]
    rw [← Finset.sum_div, Finset.sum_range_sub']
  simp_rw [hs]
  have hu0 : u 0 = Tr j N := by simp [u]
  have hlim : Tendsto u atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    · intro n; exact (Tr_pos (by positivity) _).le
    · intro n
      simp only [u]
      calc Tr j ((n : ℝ) + N) ≤ 1 / ((n : ℝ) + N) := Tr_le (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]) j hj
        _ ≤ 1 / ((n : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity); linarith
  rw [← hu0]
  have := (tendsto_const_nhds (x := u 0)).sub hlim
  simpa using this.div_const (j : ℝ)

noncomputable def term (N a j : ℕ) (n : ℕ) : ℝ := (((n : ℝ) + N) ^ a)⁻¹ * Tr j ((n : ℝ) + N)

lemma term_nonneg (N a j n : ℕ) (hN : 1 ≤ N) : 0 ≤ term N a j n := by
  unfold term
  have : (0 : ℝ) < (n : ℝ) + N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    positivity
  exact mul_nonneg (by positivity) (Tr_pos this j).le

lemma term_le (N a j n : ℕ) (hN : 1 ≤ N) :
    term N a j n ≤ ((N : ℝ) ^ a)⁻¹ * Tr j ((n : ℝ) + N) := by
  unfold term
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp := Tr_pos (x := (n : ℝ) + N) (by positivity) j
  gcongr
  linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]

lemma term_rel (N a j n : ℕ) (hN : 1 ≤ N) :
    term N (a + 1) j n = term N a (j + 1) n + j * term N (a + 1) (j + 1) n := by
  unfold term
  have hp : (0 : ℝ) < (n : ℝ) + N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    positivity
  have hq : (0 : ℝ) < (n : ℝ) + N + j := by positivity
  simp only [Tr]
  field_simp
  ring

lemma term_zero (N j n : ℕ) : term N 0 j n = Tr j ((n : ℝ) + N) := by simp [term]

lemma hasSum_term_zero (N j : ℕ) (hN : 1 ≤ N) (hj : 1 ≤ j) :
    HasSum (term N 0 (j + 1)) (Tr j N / j) := by
  have : term N 0 (j + 1) = fun n : ℕ => Tr (j + 1) ((n : ℝ) + N) := funext (term_zero N (j + 1))
  rw [this]; exact hasSum_Tr N hN j hj

lemma summable_term (N a j : ℕ) (hN : 1 ≤ N) (hj : 1 ≤ j) : Summable (term N a (j + 1)) := by
  refine Summable.of_nonneg_of_le (fun n => term_nonneg _ _ _ _ hN) (fun n => term_le N a _ n hN) ?_
  exact ((hasSum_Tr N hN j hj).summable).mul_left _

lemma tsum_term_le (N a j : ℕ) (hN : 1 ≤ N) (hj : 1 ≤ j) :
    ∑' n, term N a (j + 1) n ≤ ((N : ℝ) ^ a)⁻¹ * (Tr j N / j) := by
  rw [← (hasSum_Tr N hN j hj).tsum_eq, ← tsum_mul_left]
  exact (summable_term N a j hN hj).tsum_le_tsum (fun n => term_le N a _ n hN)
    (((hasSum_Tr N hN j hj).summable).mul_left _)

def Good (N j S : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | a, q :: t => Summable (term N a j) ∧ (q.1 : ℝ) / S ≤ ∑' n, term N a j n ∧
      ∑' n, term N a j n ≤ (q.2 : ℝ) / S ∧ Good N j S (a + 1) t

def stepAux (c : ℕ) : ℕ × ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, [] => []
  | p, q :: t => (p.1 + c * q.1, p.2 + c * q.2) :: stepAux c q t

lemma stepAux_good (N j S : ℕ) (hN : 1 ≤ N) : ∀ (st : List (ℕ × ℕ)) (a : ℕ) (p : ℕ × ℕ),
    Summable (term N a (j + 1)) → (p.1 : ℝ) / S ≤ ∑' n, term N a (j + 1) n →
    ∑' n, term N a (j + 1) n ≤ (p.2 : ℝ) / S →
    Good N (j + 1) S (a + 1) st → Good N j S (a + 1) (stepAux j p st)
  | [], _, _, _, _, _, _ => trivial
  | q :: t, a, p, hs, hp1, hp2, hg => by
    obtain ⟨hs', hq1, hq2, hg'⟩ := hg
    have hrel : term N (a + 1) j = fun n => term N a (j + 1) n + j * term N (a + 1) (j + 1) n := by
      funext n; exact term_rel N a j n hN
    have hsum : Summable (term N (a + 1) j) := by rw [hrel]; exact hs.add (hs'.mul_left _)
    have htsum : ∑' n, term N (a + 1) j n =
        ∑' n, term N a (j + 1) n + j * ∑' n, term N (a + 1) (j + 1) n := by
      rw [hrel, hs.tsum_add (hs'.mul_left _), tsum_mul_left]
    have hj0 : (0 : ℝ) ≤ j := by positivity
    refine ⟨hsum, ?_, ?_, stepAux_good N j S hN t (a + 1) q hs' hq1 hq2 hg'⟩
    · rw [htsum]; push_cast; rw [add_div, mul_div_assoc]; gcongr
    · rw [htsum]; push_cast; rw [add_div, mul_div_assoc]; gcongr

def step (N j S : ℕ) (st : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  stepAux j (S / (PN N j * j), (S + PN N j * j - 1) / (PN N j * j)) st

lemma step_good (N j S : ℕ) (hN : 1 ≤ N) (hj : 1 ≤ j) (hS : 0 < S) (st : List (ℕ × ℕ))
    (h : Good N (j + 1) S 1 st) : Good N j S 1 (step N j S st) := by
  have hs := hasSum_term_zero N j hN hj
  have hd : 0 < PN N j * j := Nat.mul_pos (PN_pos N hN j) hj
  have hv : Tr j N / j = (((PN N j * j : ℕ) : ℝ))⁻¹ := by
    rw [Tr_PN]; push_cast; rw [mul_inv, div_eq_mul_inv]
  apply stepAux_good N j S hN st 0 _ hs.summable
  · rw [hs.tsum_eq, hv]; exact fl_le S _ hS hd
  · rw [hs.tsum_eq, hv]; exact le_ce S _ hS hd
  · exact h

def run (N S : ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, st => st
  | m + 1, st => run N S m (step N (m + 1) S st)

lemma run_good (N S : ℕ) (hN : 1 ≤ N) (hS : 0 < S) : ∀ (m : ℕ) (st : List (ℕ × ℕ)),
    Good N (m + 1) S 1 st → Good N 1 S 1 (run N S m st)
  | 0, st, h => h
  | m + 1, st, h => run_good N S hN hS m _ (step_good N (m + 1) S hN (by omega) hS st h)

def initL (N J S : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | _, 0 => []
  | a, m + 1 => (0, (S + PN N J * J * N ^ a - 1) / (PN N J * J * N ^ a)) :: initL N J S (a + 1) m

lemma initL_good (N J S : ℕ) (hN : 1 ≤ N) (hJ : 1 ≤ J) (hS : 0 < S) :
    ∀ m a, Good N (J + 1) S a (initL N J S a m)
  | 0, _ => trivial
  | m + 1, a => by
    refine ⟨summable_term N a J hN hJ, ?_, ?_, initL_good N J S hN hJ hS m (a + 1)⟩
    · simp only [Nat.cast_zero, zero_div]; exact tsum_nonneg (fun n => term_nonneg _ _ _ _ hN)
    · have := tsum_term_le N a J hN hJ
      have hd : 0 < PN N J * J * N ^ a :=
        Nat.mul_pos (Nat.mul_pos (PN_pos N hN J) hJ) (by positivity)
      refine this.trans (le_trans (le_of_eq ?_) (le_ce S _ hS hd))
      rw [Tr_PN]; push_cast; rw [mul_inv, mul_inv]; ring

lemma good_get (N j S : ℕ) : ∀ (st : List (ℕ × ℕ)) (a i : ℕ), Good N j S a st → i < st.length →
    Summable (term N (a + i) j) ∧ ((st.getD i (0, 0)).1 : ℝ) / S ≤ ∑' n, term N (a + i) j n ∧
      ∑' n, term N (a + i) j n ≤ ((st.getD i (0, 0)).2 : ℝ) / S
  | [], _, _, _, h => by simp at h
  | q :: t, a, 0, h, _ => by simpa using ⟨h.1, h.2.1, h.2.2.1⟩
  | q :: t, a, i + 1, h, hi => by
    have := good_get N j S t (a + 1) i h.2.2.2 (by simpa using hi)
    simpa [show a + 1 + i = a + (i + 1) by omega] using this

lemma stepAux_length (c : ℕ) : ∀ (p : ℕ × ℕ) (st : List (ℕ × ℕ)), (stepAux c p st).length = st.length
  | _, [] => rfl
  | p, q :: t => by simp [stepAux, stepAux_length c q t]

lemma run_length (N S : ℕ) : ∀ m (st : List (ℕ × ℕ)), (run N S m st).length = st.length
  | 0, _ => rfl
  | m + 1, st => by simp [run, run_length N S m, step, stepAux_length]

lemma initL_length (N J S : ℕ) : ∀ m a, (initL N J S a m).length = m
  | 0, _ => rfl
  | m + 1, a => by simp [initL, initL_length N J S m]

/-- the tail interval for `∑_{n ≥ N} n^{-k}`, scaled by `S` -/
def tailI (N J S k : ℕ) : ℕ × ℕ := (run N S J (initL N J S 1 (k - 1))).getD (k - 2) (0, 0)

lemma tailI_spec (N J S k : ℕ) (hN : 1 ≤ N) (hJ : 1 ≤ J) (hS : 0 < S) (hk : 2 ≤ k) :
    Summable (fun n : ℕ => (((n : ℝ) + N) ^ k)⁻¹) ∧
    ((tailI N J S k).1 : ℝ) / S ≤ ∑' n : ℕ, (((n : ℝ) + N) ^ k)⁻¹ ∧
    ∑' n : ℕ, (((n : ℝ) + N) ^ k)⁻¹ ≤ ((tailI N J S k).2 : ℝ) / S := by
  have hg := run_good N S hN hS J _ (initL_good N J S hN hJ hS (k - 1) 1)
  have := good_get N 1 S _ 1 (k - 2) hg (by rw [run_length, initL_length]; omega)
  have he : (fun n : ℕ => (((n : ℝ) + N) ^ k)⁻¹) = term N (1 + (k - 2)) 1 := by
    funext n
    simp only [term, Tr]
    have hp : (0 : ℝ) < (n : ℝ) + N := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      positivity
    rw [show 1 + (k - 2) = k - 1 by omega]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel, CharP.cast_eq_zero, add_zero, pow_succ]
    field_simp
  rw [he]
  exact this

/- the analytic part -/

noncomputable def g (n : ℕ) : ℝ := ((n : ℝ) * (Nat.totient n : ℝ))⁻¹

noncomputable def h (n : ℕ) : ℝ := if Even n then -g n else g n

lemma g_nonneg (n : ℕ) : 0 ≤ g n := by unfold g; positivity

lemma not_two_dvd_both {a b : ℕ} (hc : Nat.Coprime a b) (ha : 2 ∣ a) (hb : 2 ∣ b) : False := by
  have := Nat.dvd_gcd ha hb
  rw [hc.gcd_eq_one] at this
  omega

lemma totient_sq_bound : ∀ n : ℕ,
    n ≤ 2 * (Nat.totient n) ^ 2 ∧ (¬ 2 ∣ n → n ≤ (Nat.totient n) ^ 2) := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p k hp hk =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ hp]
    have h2 := hp.two_le
    rcases Nat.lt_or_ge p 3 with hp3 | hp3
    · have : p = 2 := by omega
      subst this
      refine ⟨?_, fun h => absurd (dvd_pow_self 2 (by omega)) h⟩
      have : 2 ^ m ≤ (2 ^ m) ^ 2 := by
        rw [sq]; exact Nat.le_mul_of_pos_left _ (by positivity)
      have h21 : (2 : ℕ) - 1 = 1 := rfl
      rw [h21, mul_one, pow_succ]
      nlinarith [this]
    · have hq : p ≤ (p - 1) ^ 2 := by
        obtain ⟨t, rfl⟩ : ∃ t, p = t + 3 := ⟨p - 3, by omega⟩
        rw [show t + 3 - 1 = t + 2 by omega]
        nlinarith
      have hm : p ^ m ≤ (p ^ m) ^ 2 := by
        rw [sq]; exact Nat.le_mul_of_pos_left _ (by positivity)
      have key : p ^ (m + 1) ≤ (p ^ m * (p - 1)) ^ 2 := by
        rw [mul_pow, pow_succ]
        exact Nat.mul_le_mul hm hq
      exact ⟨by omega, fun _ => key⟩
  | coprime a b ha hb hab iha ihb =>
    rw [Nat.totient_mul hab, mul_pow]
    obtain ⟨ia1, ia2⟩ := iha
    obtain ⟨ib1, ib2⟩ := ihb
    refine ⟨?_, ?_⟩
    · by_cases h2b : 2 ∣ b
      · have h2a : ¬ 2 ∣ a := fun h => not_two_dvd_both hab h h2b
        have := Nat.mul_le_mul (ia2 h2a) ib1
        calc a * b ≤ _ := this
          _ = _ := by ring
      · have := Nat.mul_le_mul ia1 (ib2 h2b)
        calc a * b ≤ _ := this
          _ = _ := by ring
    · intro hab2
      have h2a : ¬ 2 ∣ a := fun h => hab2 (Dvd.dvd.mul_right h b)
      have h2b : ¬ 2 ∣ b := fun h => hab2 (Dvd.dvd.mul_left h a)
      exact Nat.mul_le_mul (ia2 h2a) (ib2 h2b)

lemma g_le (n : ℕ) : g n ≤ 2 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [g]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hφ : 0 < Nat.totient n := Nat.totient_pos.mpr hn
  have hφr : (0 : ℝ) < Nat.totient n := by exact_mod_cast hφ
  set y : ℝ := (n : ℝ) ^ (3 / 2 : ℝ) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hnr _
  have hy2 : y ^ 2 = (n : ℝ) ^ 3 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hnr.le]; norm_num
  have hb : (n : ℝ) ≤ 2 * (Nat.totient n : ℝ) ^ 2 := by
    exact_mod_cast (totient_sq_bound n).1
  have hle : y ≤ 2 * ((n : ℝ) * Nat.totient n) := by
    have h1 : y ^ 2 ≤ (2 * ((n : ℝ) * Nat.totient n)) ^ 2 := by
      rw [hy2]
      have : (n : ℝ) ^ 3 = n ^ 2 * n := by ring
      rw [this]
      calc (n : ℝ) ^ 2 * n ≤ n ^ 2 * (2 * (Nat.totient n : ℝ) ^ 2) := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg ((n : ℝ) * Nat.totient n)]
    exact (pow_le_pow_iff_left₀ hy0.le (by positivity) (by norm_num)).mp h1
  unfold g
  have e : 2 * y⁻¹ = (y / 2)⁻¹ := by rw [inv_div]; ring
  rw [e]
  exact inv_anti₀ (by positivity) (by linarith)

lemma summable_g : Summable g := by
  refine Summable.of_nonneg_of_le g_nonneg g_le ?_
  exact (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 2

lemma norm_h (n : ℕ) : ‖h n‖ = g n := by
  unfold h; split_ifs <;> simp [abs_of_nonneg (g_nonneg n)]

lemma h_one : h 1 = 1 := by simp [h, g]

lemma h_zero : h 0 = 0 := by simp [h, g]

lemma h_mul {m n : ℕ} (hc : Nat.Coprime m n) : h (m * n) = h m * h n := by
  have hg : g (m * n) = g m * g n := by
    simp only [g, Nat.totient_mul hc]; push_cast; rw [← mul_inv]; ring_nf
  unfold h
  rw [hg]
  by_cases hm : Even m <;> by_cases hn : Even n
  · exact (not_two_dvd_both hc (even_iff_two_dvd.mp hm) (even_iff_two_dvd.mp hn)).elim
  · simp [hm, hn, Nat.even_mul]
  · simp [hm, hn, Nat.even_mul]
  · simp [hm, hn, Nat.even_mul]

noncomputable def Fp (p : ℕ) : ℝ :=
  1 + (if p = 2 then -1 else 1) * ((p : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) ^ 2 - 1)))

lemma Fp_pos {p : ℕ} (hp : p.Prime) : 0 < Fp p := by
  unfold Fp
  by_cases h2 : p = 2
  · subst h2; norm_num
  · have : 3 ≤ p := by have := hp.two_le; omega
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast this
    have h4 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have h5 : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
    simp only [h2, if_false, one_mul]
    positivity

lemma hasSum_h_pow {p : ℕ} (hp : p.Prime) : HasSum (fun e => h (p ^ e)) (Fp p) := by
  have h2 := hp.two_le
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast h2
  set s : ℝ := if p = 2 then -1 else 1
  set c : ℝ := ((p : ℝ) * ((p : ℝ) - 1))⁻¹
  set q : ℝ := ((p : ℝ) ^ 2)⁻¹
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    simp only [q]; apply inv_lt_one_of_one_lt₀; nlinarith
  have hterm : ∀ e, h (p ^ (e + 1)) = s * (c * q ^ e) := by
    intro e
    have hev : Even (p ^ (e + 1)) ↔ p = 2 := by
      rw [Nat.even_pow]; simp [hp.even_iff]
    have hgv : g (p ^ (e + 1)) = c * q ^ e := by
      simp only [g, c, q]
      rw [Nat.totient_prime_pow_succ hp]
      push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
      have : (p : ℝ) ≠ 0 := by positivity
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have hq : ((p : ℝ) ^ 2)⁻¹ ^ e = (((p : ℝ) ^ e) ^ 2)⁻¹ := by
        rw [inv_pow, ← pow_mul, ← pow_mul, mul_comm]
      rw [hq]
      field_simp
      ring
    unfold h
    by_cases hp2 : p = 2
    · rw [if_pos (hev.mpr hp2), hgv]; simp [s, hp2]
    · rw [if_neg (fun h => hp2 (hev.mp h)), hgv]; simp [s, hp2]
  rw [← hasSum_nat_add_iff' 1]
  have e1 : (fun e => h (p ^ (e + 1))) = fun e => s * (c * q ^ e) := funext hterm
  have hs := ((hasSum_geometric_of_lt_one hq0 hq1).mul_left c).mul_left s
  have hv : Fp p - ∑ i ∈ range 1, h (p ^ i) = s * (c * (1 - q)⁻¹) := by
    rw [Finset.sum_range_one, pow_zero, h_one]
    simp only [Fp, s, c, q]
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h3 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    have h4 : (p : ℝ) ≠ 0 := by positivity
    have h5 : 1 - ((p : ℝ) ^ 2)⁻¹ ≠ 0 := by
      have : ((p : ℝ) ^ 2)⁻¹ < 1 := hq1
      linarith
    have h6 : (p : ℝ) ^ 2 - 1 = (p : ℝ) ^ 2 * (1 - ((p : ℝ) ^ 2)⁻¹) := by field_simp
    rw [h6]
    field_simp
    ring
  show HasSum (fun e => h (p ^ (e + 1))) _
  rw [hv, e1]; exact hs

lemma hasProd_h : HasProd (fun p : Nat.Primes => Fp p) (∑' n, h n) := by
  have hs : Summable (‖h ·‖) := by simp_rw [norm_h]; exact summable_g
  have := EulerProduct.eulerProduct_hasProd (R := ℝ) h_one (fun hc => h_mul hc) hs h_zero
  have e : (fun p : Nat.Primes => Fp p) = fun p : Nat.Primes => ∑' e : ℕ, h ((p : ℕ) ^ e) :=
    funext fun p => (hasSum_h_pow p.prop).tsum_eq.symm
  rw [e]; exact this

lemma le_of_hasProd {ι : Type*} {u : ι → ℝ} {a c : ℝ} (h : HasProd u a)
    (hc : ∀ s : Finset ι, c ≤ ∏ i ∈ s, u i) : c ≤ a :=
  ge_of_tendsto h (Eventually.of_forall hc)

lemma hasSum_log_of_hasProd {ι : Type*} {u : ι → ℝ} {a : ℝ} (hu : ∀ i, 0 < u i) (ha : 0 < a)
    (h : HasProd u a) : HasSum (fun i => Real.log (u i)) (Real.log a) := by
  have := (Real.continuousAt_log ha.ne').tendsto.comp h
  unfold HasSum
  convert this using 1
  funext s
  simp only [Function.comp]
  rw [Real.log_prod (fun i _ => (hu i).ne')]

lemma tsum_h_ge : (1 / 3 : ℝ) ≤ ∑' n, h n := by
  apply le_of_hasProd hasProd_h
  intro s
  have hle : ∀ p ∈ s, (if (p : ℕ) = 2 then (1 / 3 : ℝ) else 1) ≤ Fp p := by
    intro p _
    unfold Fp
    by_cases h2 : (p : ℕ) = 2
    · simp [h2]; norm_num
    · have : 3 ≤ (p : ℕ) := by have := p.prop.two_le; omega
      have h3 : (3 : ℝ) ≤ (p : ℕ) := by exact_mod_cast this
      have h4 : (0 : ℝ) < ((p : ℕ) : ℝ) - 1 := by linarith
      have h5 : (0 : ℝ) < ((p : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
      simp only [h2, if_false, one_mul]
      have : 0 ≤ ((p : ℕ) : ℝ) / ((((p : ℕ) : ℝ) - 1) * (((p : ℕ) : ℝ) ^ 2 - 1)) := by positivity
      linarith
  have h0 : ∀ p ∈ s, (0 : ℝ) ≤ (if (p : ℕ) = 2 then (1 / 3 : ℝ) else 1) := by
    intro p _; split_ifs <;> norm_num
  calc (1 / 3 : ℝ) ≤ ∏ p ∈ s, (if (p : ℕ) = 2 then (1 / 3 : ℝ) else 1) := by
        rw [Finset.prod_ite]
        simp only [Finset.prod_const_one, mul_one, Finset.prod_const]
        have : (s.filter (fun p : Nat.Primes => (p : ℕ) = 2)).card ≤ 1 := by
          apply Finset.card_le_one.mpr
          intro a ha b hb
          simp only [Finset.mem_filter] at ha hb
          exact Subtype.ext (ha.2.trans hb.2.symm)
        interval_cases (s.filter (fun p : Nat.Primes => (p : ℕ) = 2)).card <;> norm_num
    _ ≤ _ := Finset.prod_le_prod h0 hle

noncomputable def zeta (k : ℕ) : ℝ := ∑' n : ℕ, ((n : ℝ) ^ k)⁻¹

lemma hasSum_log_zeta (k : ℕ) (hk : 2 ≤ k) :
    HasSum (fun p : Nat.Primes => -Real.log (1 - (((p : ℕ) : ℝ) ^ k)⁻¹)) (Real.log (zeta k)) := by
  let f : ℕ →*₀ ℝ :=
    { toFun := fun n => ((n : ℝ) ^ k)⁻¹
      map_zero' := by simp; omega
      map_one' := by simp
      map_mul' := by intro a b; push_cast; rw [mul_pow, mul_inv] }
  have hs : Summable (‖f ·‖) := by
    have : (‖f ·‖) = fun n : ℕ => ((n : ℝ) ^ k)⁻¹ := by
      funext n; simp [f, abs_of_nonneg]
    rw [this]; exact Real.summable_nat_pow_inv.mpr (by omega)
  have hp := EulerProduct.eulerProduct_completely_multiplicative_hasProd hs
  have hlt : ∀ p : Nat.Primes, (((p : ℕ) : ℝ) ^ k)⁻¹ < 1 := by
    intro p
    have : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.two_le
    apply inv_lt_one_of_one_lt₀
    calc (1 : ℝ) < 2 := by norm_num
      _ ≤ 2 ^ k := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := by gcongr
  have hpos : ∀ p : Nat.Primes, 0 < (1 - f p)⁻¹ := by
    intro p; have := hlt p; simp only [f, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
    have : 0 < 1 - (((p : ℕ) : ℝ) ^ k)⁻¹ := by linarith
    positivity
  have hge : 1 ≤ ∑' n, f n := by
    apply le_of_hasProd hp
    intro s
    calc (1 : ℝ) = ∏ p ∈ s, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) (fun p _ => ?_)
    have := hlt p
    simp only [f, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
    have h0 : 0 ≤ (((p : ℕ) : ℝ) ^ k)⁻¹ := by positivity
    rw [one_le_inv₀ (by linarith)]
    linarith
  have := hasSum_log_of_hasProd hpos (by linarith) hp
  convert this using 1
  · funext p; simp [f, Real.log_inv]
  · rfl

/- primality test -/

def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, d => if n < d * d then true else if n % d = 0 then false else noDiv n f (d + 1)

def isPrimeB (n : ℕ) : Bool := 2 ≤ n && noDiv n n 2

lemma noDiv_sound (n : ℕ) : ∀ f d, noDiv n f d = true →
    ∀ m, d ≤ m → m < d + f → m * m ≤ n → ¬ m ∣ n
  | 0, d, _, m, h1, h2, _ => by omega
  | f + 1, d, h, m, h1, h2, h3 => by
    simp only [noDiv] at h
    by_cases hd : n < d * d
    · have : d * d ≤ m * m := Nat.mul_le_mul h1 h1
      omega
    · rw [if_neg hd] at h
      by_cases hz : n % d = 0
      · rw [if_pos hz] at h; exact absurd h (by simp)
      · rw [if_neg hz] at h
        rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
        · intro hdv; exact hz (Nat.mod_eq_zero_of_dvd hdv)
        · exact noDiv_sound n f (d + 1) h m hlt (by omega) h3

lemma noDiv_complete (n : ℕ) : ∀ f d, (∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n) → noDiv n f d = true
  | 0, _, _ => rfl
  | f + 1, d, h => by
    simp only [noDiv]
    by_cases hd : n < d * d
    · rw [if_pos hd]
    · rw [if_neg hd]
      have hz : ¬ n % d = 0 := fun hz => h d le_rfl (by omega) (Nat.dvd_of_mod_eq_zero hz)
      rw [if_neg hz]
      exact noDiv_complete n f (d + 1) (fun m hm => h m (by omega))

lemma isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hms => ?_⟩
    have hmm : m * m ≤ n := Nat.le_sqrt.mp hms
    have : m ≤ n := le_trans (Nat.le_mul_self m) hmm
    exact noDiv_sound n n 2 h m hm (by omega) hmm
  · rintro ⟨h2, h⟩
    exact ⟨h2, noDiv_complete n n 2 (fun m hm hmm => h m hm (Nat.le_sqrt.mpr hmm))⟩

/- parameters -/

def bs : List (ℕ × ℤ) := [(2, 1), (3, 1), (4, 1), (5, 1), (8, -1), (9, -1), (10, -1), (13, 1),
  (14, 1), (17, -1), (18, -1), (19, -1), (21, 1), (22, 2), (23, 2), (24, 1), (25, -1), (26, -3),
  (27, -3), (28, -3)]

lemma bs_ge : ∀ q ∈ bs, 2 ≤ q.1 := by decide

lemma bs_ge1 : ∀ q ∈ bs, 1 ≤ q.1 := fun q hq => le_trans (by norm_num) (bs_ge q hq)

def Apoly : List ℤ := pmul [1, -1, 0, 1] (posPoly bs)
def Bpoly : List ℤ := pmul (pmul [1, -1] [1, 0, -1]) (negPoly bs)
def Dpoly : List ℤ := padd Apoly (Bpoly.map ((-1) * ·))
def sc (X : ℕ) : List ℤ → ℤ
  | [] => 0
  | a :: t => a * (X : ℤ) ^ (t.length + 1) + sc X t

lemma peval_sc (X : ℕ) (hX : 0 < X) : ∀ l : List ℤ,
    peval l (1 / X) * (X : ℝ) ^ l.length = ((sc X l : ℤ) : ℝ)
  | [] => by simp [peval, sc]
  | a :: t => by
    have ih := peval_sc X hX t
    have hX' : (X : ℝ) ≠ 0 := by positivity
    simp only [peval, sc, List.length_cons]
    push_cast
    rw [← ih]
    field_simp
    ring

def SC : ℕ := 10 ^ 300

lemma SC_pos : 0 < SC := by unfold SC; positivity

lemma peval_A (x : ℝ) : peval Apoly x = (1 - x + x ^ 3) * posR bs x := by
  simp only [Apoly, peval_pmul, peval_posPoly x bs bs_ge1, peval]; push_cast; ring

lemma peval_B (x : ℝ) : peval Bpoly x = (1 - x) * (1 - x ^ 2) * negR bs x := by
  simp only [Bpoly, peval_pmul, peval_negPoly x bs bs_ge1, peval]; push_cast; ring

lemma peval_D (x : ℝ) : peval Dpoly x = peval Apoly x - peval Bpoly x := by
  simp only [Dpoly, peval_padd, peval_map_mul]; push_cast; ring

lemma Fp_eq (p : ℕ) (hp3 : 3 ≤ p) :
    Fp p * prodZ bs (1 / p) = peval Apoly (1 / p) / peval Bpoly (1 / p) := by
  have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hx0 : (0 : ℝ) ≤ 1 / p := by positivity
  have hx1 : (1 : ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hN := negR_pos hx0 hx1 bs bs_ge1
  have hM := prodZ_mul_negR hx0 hx1 bs bs_ge1
  rw [peval_A, peval_B, ← hM]
  have hp2 : p ≠ 2 := by omega
  simp only [Fp, hp2, if_false, one_mul]
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have h3 : (p : ℝ) ≠ 0 := by linarith
  have h4 : (1 : ℝ) - 1 / p ≠ 0 := by linarith
  have h5 : (1 : ℝ) - (1 / p) ^ 2 ≠ 0 := by
    have : (1 / (p : ℝ)) ^ 2 < 1 := by nlinarith
    linarith
  field_simp
  ring

/- zeta bounds -/

def psLo (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => psLo k n + (if n = 0 then 0 else SC / n ^ k)

def psHi (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => psHi k n + (if n = 0 then 0 else (SC + n ^ k - 1) / n ^ k)

lemma psLo_le (k : ℕ) (hk : 1 ≤ k) : ∀ n,
    (psLo k n : ℝ) ≤ (SC : ℝ) * ∑ m ∈ range n, ((m : ℝ) ^ k)⁻¹
  | 0 => by simp [psLo]
  | n + 1 => by
    rw [Finset.sum_range_succ, mul_add]
    simp only [psLo]
    push_cast
    have ih := psLo_le k hk n
    by_cases hn : n = 0
    · subst hn; simp [psLo, show k ≠ 0 by omega]
    · rw [if_neg hn]
      have : (((SC / n ^ k : ℕ)) : ℝ) ≤ (SC : ℝ) * ((n : ℝ) ^ k)⁻¹ := by
        have := Nat.cast_div_le (α := ℝ) (m := SC) (n := n ^ k)
        rw [Nat.cast_pow] at this
        rwa [div_eq_mul_inv] at this
      linarith

lemma psHi_ge (k : ℕ) (hk : 1 ≤ k) : ∀ n,
    (SC : ℝ) * ∑ m ∈ range n, ((m : ℝ) ^ k)⁻¹ ≤ (psHi k n : ℝ)
  | 0 => by simp [psHi]
  | n + 1 => by
    rw [Finset.sum_range_succ, mul_add]
    simp only [psHi]
    push_cast
    have ih := psHi_ge k hk n
    by_cases hn : n = 0
    · subst hn; simp [psHi, show k ≠ 0 by omega]
    · rw [if_neg hn]
      have : (SC : ℝ) * ((n : ℝ) ^ k)⁻¹ ≤ ((((SC + n ^ k - 1) / n ^ k : ℕ)) : ℝ) := by
        have := ceil_div_ge SC (n ^ k) (by positivity)
        rw [Nat.cast_pow] at this
        rwa [div_eq_mul_inv] at this
      linarith

def Nz : ℕ → ℕ
  | 2 => 300 | 3 => 300 | 4 => 300 | 5 => 300 | 8 => 300 | 9 => 300 | 10 => 300 | 13 => 300
  | 14 => 300 | 17 => 250 | 18 => 250 | 19 => 250 | 21 => 250 | 22 => 250 | 23 => 250
  | 24 => 250 | 25 => 250 | 26 => 200 | 27 => 200 | 28 => 200
  | _ => 1000

def zloN (k : ℕ) : ℕ := psLo k (Nz k) + (tailI (Nz k) 100 SC k).1
def zhiN (k : ℕ) : ℕ := psHi k (Nz k) + (tailI (Nz k) 100 SC k).2

lemma zeta_split (k N : ℕ) (hk : 2 ≤ k) :
    zeta k = ∑ m ∈ range N, ((m : ℝ) ^ k)⁻¹ + ∑' n : ℕ, (((n : ℝ) + N) ^ k)⁻¹ := by
  have hs := (Real.summable_nat_pow_inv (p := k)).mpr (by omega)
  rw [zeta, ← hs.sum_add_tsum_nat_add N]
  push_cast; rfl

lemma zeta_bounds (k : ℕ) (hk : 2 ≤ k) (hN : 1 ≤ Nz k) :
    (zloN k : ℝ) / SC ≤ zeta k ∧ zeta k ≤ (zhiN k : ℝ) / SC := by
  obtain ⟨_, t1, t2⟩ := tailI_spec (Nz k) 100 SC k hN (by norm_num) SC_pos hk
  have l1 := psLo_le k (by omega) (Nz k)
  have l2 := psHi_ge k (by omega) (Nz k)
  have hS : (0 : ℝ) < SC := by exact_mod_cast SC_pos
  rw [zeta_split k (Nz k) hk]
  simp only [zloN, zhiN, Nat.cast_add, add_div]
  constructor
  · have : (psLo k (Nz k) : ℝ) / SC ≤ ∑ m ∈ range (Nz k), ((m : ℝ) ^ k)⁻¹ := by
      rw [div_le_iff₀ hS]; linarith
    linarith
  · have : ∑ m ∈ range (Nz k), ((m : ℝ) ^ k)⁻¹ ≤ (psHi k (Nz k) : ℝ) / SC := by
      rw [le_div_iff₀ hS]; linarith
    linarith

noncomputable def zprodR : List (ℕ × ℤ) → ℝ
  | [] => 1
  | q :: t => zeta q.1 ^ q.2 * zprodR t

def zpL (Lf Uf : ℕ → ℚ) : List (ℕ × ℤ) → ℚ
  | [] => 1
  | q :: t => (if 0 ≤ q.2 then Lf q.1 ^ q.2 else Uf q.1 ^ q.2) * zpL Lf Uf t

def zpH (Lf Uf : ℕ → ℚ) : List (ℕ × ℤ) → ℚ
  | [] => 1
  | q :: t => (if 0 ≤ q.2 then Uf q.1 ^ q.2 else Lf q.1 ^ q.2) * zpH Lf Uf t

lemma zpow_bounds {a z b : ℝ} (n : ℤ) (ha : 0 < a) (h1 : a ≤ z) (h2 : z ≤ b) :
    0 < (if 0 ≤ n then a ^ n else b ^ n) ∧ (if 0 ≤ n then a ^ n else b ^ n) ≤ z ^ n ∧
      z ^ n ≤ (if 0 ≤ n then b ^ n else a ^ n) := by
  have hz : 0 < z := lt_of_lt_of_le ha h1
  have hb : 0 < b := lt_of_lt_of_le hz h2
  split_ifs with hn
  · exact ⟨zpow_pos ha n, zpow_le_zpow_left₀ hn ha.le h1, zpow_le_zpow_left₀ hn hz.le h2⟩
  · refine ⟨zpow_pos hb n, ?_, ?_⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = -m := ⟨-n, by ring⟩
      rw [zpow_neg, zpow_neg]
      exact inv_anti₀ (zpow_pos hz m) (zpow_le_zpow_left₀ (by omega) hz.le h2)
    · obtain ⟨m, rfl⟩ : ∃ m, n = -m := ⟨-n, by ring⟩
      rw [zpow_neg, zpow_neg]
      exact inv_anti₀ (zpow_pos ha m) (zpow_le_zpow_left₀ (by omega) ha.le h1)

lemma zp_bounds (Lf Uf : ℕ → ℚ) : ∀ L : List (ℕ × ℤ),
    (∀ q ∈ L, 0 < ((Lf q.1 : ℚ) : ℝ) ∧ ((Lf q.1 : ℚ) : ℝ) ≤ zeta q.1 ∧ zeta q.1 ≤ ((Uf q.1 : ℚ) : ℝ)) →
    0 < ((zpL Lf Uf L : ℚ) : ℝ) ∧ ((zpL Lf Uf L : ℚ) : ℝ) ≤ zprodR L ∧
      zprodR L ≤ ((zpH Lf Uf L : ℚ) : ℝ)
  | [], _ => by simp [zpL, zpH, zprodR]
  | q :: t, h => by
    obtain ⟨ih0, ih1, ih2⟩ := zp_bounds Lf Uf t (fun r hr => h r (by simp [hr]))
    obtain ⟨hz, b1, b2⟩ := h q (by simp)
    have hz' : (0 : ℝ) < ((Lf q.1 : ℚ) : ℝ) := hz
    obtain ⟨f0, f1, f2⟩ := zpow_bounds q.2 hz' b1 b2
    have e1 : ((zpL Lf Uf (q :: t) : ℚ) : ℝ) = (if 0 ≤ q.2 then ((Lf q.1 : ℚ) : ℝ) ^ q.2 else
        ((Uf q.1 : ℚ) : ℝ) ^ q.2) * ((zpL Lf Uf t : ℚ) : ℝ) := by
      simp only [zpL]; push_cast; split_ifs <;> simp [Rat.cast_zpow]
    have e2 : ((zpH Lf Uf (q :: t) : ℚ) : ℝ) = (if 0 ≤ q.2 then ((Uf q.1 : ℚ) : ℝ) ^ q.2 else
        ((Lf q.1 : ℚ) : ℝ) ^ q.2) * ((zpH Lf Uf t : ℚ) : ℝ) := by
      simp only [zpH]; push_cast; split_ifs <;> simp [Rat.cast_zpow]
    rw [e1, e2]
    simp only [zprodR]
    refine ⟨mul_pos f0 ih0, mul_le_mul f1 ih1 ih0.le (by linarith), ?_⟩
    exact mul_le_mul f2 ih2 (by linarith) (by linarith)

/- the finite product over small primes -/

def FN (n : ℕ) : ℕ := if n = 2 then 1 else n ^ 3 - n ^ 2 + 1
def FD (n : ℕ) : ℕ := if n = 2 then 3 else (n - 1) * (n ^ 2 - 1)

lemma Fp_frac (p : ℕ) (hp : p.Prime) : Fp p = (FN p : ℝ) / FD p := by
  unfold Fp FN FD
  by_cases h2 : p = 2
  · subst h2; norm_num
  · have h3 : 3 ≤ p := by have := hp.two_le; omega
    have hpr : (3 : ℝ) ≤ p := by exact_mod_cast h3
    simp only [h2, if_false, one_mul]
    have e1 : p ^ 2 ≤ p ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have e2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
    push_cast [Nat.cast_sub e1, Nat.cast_sub e2, Nat.cast_sub (show 1 ≤ p by omega)]
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h4 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp
    ring

lemma zpow_split {y : ℝ} (hy : y ≠ 0) (b : ℤ) : y ^ b = y ^ b.toNat / y ^ (-b).toNat := by
  rw [eq_div_iff (pow_ne_zero _ hy)]; exact zpow_mul_toNat hy b

noncomputable def fr (m : ℕ) : ℝ := if m.Prime then Fp m * prodZ bs (1 / m) else 1

lemma fr_nonneg (m : ℕ) : 0 ≤ fr m := by
  unfold fr
  split_ifs with hm
  · have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm.two_le
    have hx0 : (0 : ℝ) ≤ 1 / m := by positivity
    have hx1 : (1 : ℝ) / m < 1 := by rw [div_lt_one (by linarith)]; linarith
    exact (mul_pos (Fp_pos hm) (prodZ_pos hx0 hx1 bs bs_ge1)).le
  · norm_num

noncomputable def rP (l : List (ℕ × ℕ)) : ℝ := (l.map (fun p => (p.1 : ℝ) / p.2)).prod

def facsZ (n : ℕ) : List (ℕ × ℤ) → List (ℕ × ℕ)
  | [] => []
  | q :: t => List.replicate q.2.toNat (n ^ q.1 - 1, n ^ q.1) ++
      List.replicate (-q.2).toNat (n ^ q.1, n ^ q.1 - 1) ++ facsZ n t

lemma rP_append (l m : List (ℕ × ℕ)) : rP (l ++ m) = rP l * rP m := by
  simp [rP, List.map_append, List.prod_append]

lemma rP_replicate (m : ℕ) (p : ℕ × ℕ) : rP (List.replicate m p) = ((p.1 : ℝ) / p.2) ^ m := by
  simp [rP, List.map_replicate, List.prod_replicate]

lemma rP_cons (p : ℕ × ℕ) (l : List (ℕ × ℕ)) : rP (p :: l) = (p.1 : ℝ) / p.2 * rP l := by
  simp [rP]

lemma prodZ_facs (n : ℕ) (hn : 2 ≤ n) : ∀ L : List (ℕ × ℤ), (∀ q ∈ L, 1 ≤ q.1) →
    (∀ p ∈ facsZ n L, 0 < p.1 ∧ 0 < p.2) ∧ prodZ L (1 / n) = rP (facsZ n L)
  | [], _ => by simp [facsZ, prodZ, rP]
  | q :: t, h => by
    obtain ⟨ih0, ih1⟩ := prodZ_facs n hn t (fun r hr => h r (by simp [hr]))
    have hk := h q (by simp)
    have hnk : 2 ≤ n ^ q.1 := le_trans hn (Nat.le_self_pow (by omega) n)
    have hA : (0 : ℝ) < ((n ^ q.1 - 1 : ℕ) : ℝ) := by
      have : 0 < n ^ q.1 - 1 := by omega
      exact_mod_cast this
    have hC : (0 : ℝ) < ((n ^ q.1 : ℕ) : ℝ) := by positivity
    have hy : (1 : ℝ) - (1 / (n : ℝ)) ^ q.1 = ((n ^ q.1 - 1 : ℕ) : ℝ) / ((n ^ q.1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      have : (n : ℝ) ^ q.1 ≠ 0 := by positivity
      rw [one_div_pow]
      field_simp
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [facsZ, List.mem_append, List.mem_replicate] at hp
      rcases hp with (⟨-, rfl⟩ | ⟨-, rfl⟩) | hp
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ih0 p hp
    · simp only [prodZ, facsZ, rP_append, rP_replicate]
      rw [ih1, zpow_split (by rw [hy]; positivity), hy]
      have e : (((n ^ q.1 - 1 : ℕ) : ℝ) / ((n ^ q.1 : ℕ) : ℝ)) ^ (-q.2).toNat =
          ((((n ^ q.1 : ℕ) : ℝ) / ((n ^ q.1 - 1 : ℕ) : ℝ)) ^ (-q.2).toNat)⁻¹ := by
        rw [← inv_pow, inv_div]
      rw [e, div_inv_eq_mul]

def facs (n : ℕ) : List (ℕ × ℕ) := if isPrimeB n then (FN n, FD n) :: facsZ n bs else []

lemma fr_facs (m : ℕ) : (∀ p ∈ facs m, 0 < p.1 ∧ 0 < p.2) ∧ fr m = rP (facs m) := by
  unfold facs fr
  by_cases hm : m.Prime
  · rw [if_pos ((isPrimeB_iff m).mpr hm), if_pos hm]
    obtain ⟨h0, h1⟩ := prodZ_facs m hm.two_le bs bs_ge1
    have hFD : 0 < FD m := by
      unfold FD
      split_ifs
      · norm_num
      · have := hm.two_le
        have : 1 ≤ m ^ 2 - 1 := by
          have : 4 ≤ m ^ 2 := by nlinarith
          omega
        exact Nat.mul_pos (by omega) (by omega)
    have hFN : 0 < FN m := by unfold FN; split_ifs <;> omega
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨hFN, hFD⟩
      · exact h0 p hp
    · rw [Fp_frac m hm, h1, rP_cons]
  · rw [if_neg (fun h => hm ((isPrimeB_iff m).mp h)), if_neg hm]; simp [rP]

def mulL (lo : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => lo
  | p :: t => mulL (lo * p.1 / p.2) t

def mulH (hi : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => hi
  | p :: t => mulH ((hi * p.1 + p.2 - 1) / p.2) t

lemma mulL_le : ∀ (l : List (ℕ × ℕ)) (lo : ℕ) (X : ℝ), (∀ p ∈ l, 0 < p.1 ∧ 0 < p.2) → 0 ≤ X →
    (lo : ℝ) / SC ≤ X → (mulL lo l : ℝ) / SC ≤ X * rP l
  | [], lo, X, _, _, h => by simpa [mulL, rP] using h
  | p :: t, lo, X, hp, hX, h => by
    obtain ⟨hp1, hp2⟩ := hp p (by simp)
    have hS : (0 : ℝ) < SC := by exact_mod_cast SC_pos
    have hb : (0 : ℝ) < p.2 := by exact_mod_cast hp2
    have hq : (0 : ℝ) ≤ (p.1 : ℝ) / p.2 := by positivity
    have step : ((lo * p.1 / p.2 : ℕ) : ℝ) / SC ≤ X * ((p.1 : ℝ) / p.2) := by
      have := Nat.cast_div_le (α := ℝ) (m := lo * p.1) (n := p.2)
      calc ((lo * p.1 / p.2 : ℕ) : ℝ) / SC ≤ ((lo * p.1 : ℕ) : ℝ) / p.2 / SC := by gcongr
        _ = (lo : ℝ) / SC * ((p.1 : ℝ) / p.2) := by push_cast; ring
        _ ≤ _ := by gcongr
    have := mulL_le t _ _ (fun r hr => hp r (by simp [hr])) (mul_nonneg hX hq) step
    simp only [mulL, rP_cons]
    calc _ ≤ _ := this
      _ = _ := by ring

lemma le_mulH : ∀ (l : List (ℕ × ℕ)) (hi : ℕ) (X : ℝ), (∀ p ∈ l, 0 < p.1 ∧ 0 < p.2) → 0 ≤ X →
    X ≤ (hi : ℝ) / SC → X * rP l ≤ (mulH hi l : ℝ) / SC
  | [], hi, X, _, _, h => by simpa [mulH, rP] using h
  | p :: t, hi, X, hp, hX, h => by
    obtain ⟨hp1, hp2⟩ := hp p (by simp)
    have hS : (0 : ℝ) < SC := by exact_mod_cast SC_pos
    have hb : (0 : ℝ) < p.2 := by exact_mod_cast hp2
    have hq : (0 : ℝ) ≤ (p.1 : ℝ) / p.2 := by positivity
    have step : X * ((p.1 : ℝ) / p.2) ≤ (((hi * p.1 + p.2 - 1) / p.2 : ℕ) : ℝ) / SC := by
      have := ceil_div_ge (hi * p.1) p.2 hp2
      calc X * ((p.1 : ℝ) / p.2) ≤ (hi : ℝ) / SC * ((p.1 : ℝ) / p.2) := by gcongr
        _ = ((hi * p.1 : ℕ) : ℝ) / p.2 / SC := by push_cast; ring
        _ ≤ _ := by gcongr
    have := le_mulH t _ _ (fun r hr => hp r (by simp [hr])) (mul_nonneg hX hq) step
    simp only [mulH, rP_cons]
    calc _ = X * ((p.1 : ℝ) / p.2) * rP t := by ring
      _ ≤ _ := this

def BL (a : ℕ) : ℕ → ℕ
  | 0 => SC
  | m + 1 => mulL (BL a m) (facs (a + m))

def BH (a : ℕ) : ℕ → ℕ
  | 0 => SC
  | m + 1 => mulH (BH a m) (facs (a + m))

lemma B_bounds (a : ℕ) : ∀ m, (BL a m : ℝ) / SC ≤ ∏ i ∈ range m, fr (a + i) ∧
    ∏ i ∈ range m, fr (a + i) ≤ (BH a m : ℝ) / SC
  | 0 => by
    have : (SC : ℝ) ≠ 0 := by have := SC_pos; positivity
    simp [BL, BH, this]
  | m + 1 => by
    obtain ⟨ih1, ih2⟩ := B_bounds a m
    rw [Finset.prod_range_succ]
    obtain ⟨hp, hc⟩ := fr_facs (a + m)
    have hS : (0 : ℝ) < SC := by exact_mod_cast SC_pos
    have hP : 0 ≤ ∏ i ∈ range m, fr (a + i) := Finset.prod_nonneg (fun i _ => fr_nonneg _)
    have hf := fr_nonneg (a + m)
    constructor
    · simp only [BL]
      have := mulL_le (facs (a + m)) (BL a m) _ hp (by positivity) le_rfl
      rw [← hc] at this
      calc _ ≤ _ := this
        _ ≤ _ := by gcongr
    · simp only [BH]
      have := le_mulH (facs (a + m)) (BH a m) _ hp hP ih2
      rw [← hc] at this
      exact this
lemma log_bound {y δ : ℝ} (hy : 0 < y) (h1 : |y - 1| ≤ δ) (h2 : δ ≤ 1 / 2) :
    |Real.log y| ≤ 2 * δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h1
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  rw [abs_le]
  constructor
  · have := Real.one_sub_inv_le_log_of_pos hy
    have e : 1 - y⁻¹ = (y - 1) / y := by field_simp
    have : -(2 * δ) ≤ (y - 1) / y := by
      rw [le_div_iff₀ hy]; nlinarith
    linarith
  · have := Real.log_le_sub_one_of_pos hy
    linarith

lemma list_neg (L : List (ℕ × ℤ)) (F : ℕ × ℤ → ℝ) :
    (L.map (fun q => -F q)).sum = -(L.map F).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [ih]; ring

lemma hasSum_W : ∀ L : List (ℕ × ℤ), (∀ q ∈ L, 2 ≤ q.1) →
    HasSum (fun p : Nat.Primes => (L.map (fun q => (q.2 : ℝ) *
      -Real.log (1 - (((p : ℕ) : ℝ) ^ q.1)⁻¹))).sum)
      ((L.map (fun q => (q.2 : ℝ) * Real.log (zeta q.1))).sum)
  | [], _ => by simpa using hasSum_zero
  | q :: t, h => by
    simp only [List.map_cons, List.sum_cons]
    exact ((hasSum_log_zeta q.1 (h q (by simp))).mul_left (q.2 : ℝ)).add
      (hasSum_W t (fun r hr => h r (by simp [hr])))

lemma exp_W : ∀ L : List (ℕ × ℤ), (∀ q ∈ L, 0 < zeta q.1) →
    Real.exp ((L.map (fun q => (q.2 : ℝ) * Real.log (zeta q.1))).sum) = zprodR L
  | [], _ => by simp [zprodR]
  | q :: t, h => by
    simp only [List.map_cons, List.sum_cons, zprodR, Real.exp_add]
    rw [exp_W t (fun r hr => h r (by simp [hr])), ← Real.log_zpow,
      Real.exp_log (zpow_pos (h q (by simp)) _)]

noncomputable def rt (n : ℕ) : ℝ := if n.Prime then Real.log (Fp n * prodZ bs (1 / n)) else 0



/- the numeric certificate -/

def Xn : ℕ := 559228680712428042425434336703982067486565361242428273165900891025666226376294609004854

def pchk : (Dpoly.take 30).all (· == 0) = true ∧ 30 ≤ Dpoly.length ∧ Bpoly = 1 :: Bpoly.tail ∧
    sc 2000 (absL Bpoly.tail) < 1000 * 2000 ^ Bpoly.tail.length ∧
    sc 2000 (absL (Dpoly.drop 30)) ≤ 4 * 2000 ^ (Dpoly.drop 30).length := by
  decide +kernel

def Lnum : ℕ → ℕ
  | 2 => 164493406684822643647241516664602518921894990120679843773555822937000747040320087383362890061975870528437511101 * 10 ^ 190
  | 3 => 120205690315959428539973816151144999076498629234049888179227155534183820578631309018645587360933525804431025241 * 10 ^ 190
  | 4 => 108232323371113819151600369654116790277475095191872690768297621544412061618696884655690963594169991698460115712 * 10 ^ 190
  | 5 => 103692775514336992633136548645703416805708091950191281197419267790380358978628148456004310655713333599751378598 * 10 ^ 190
  | 8 => 100407735619794433937868523850865246525896079064985002032911020265258295257474881439528723037237197088797101475 * 10 ^ 190
  | 9 => 100200839282608221441785276923241206048560585139488875654859661590978505339025839895039306912716958602652054864 * 10 ^ 190
  | 10 => 100099457512781808533714595890031901700601953156447751725778899463629146515191295439704196861038565269292939747 * 10 ^ 190
  | 13 => 100012271334757848914675183652635739571427510589550984513670267162089672682984420981289271395326813553640610728 * 10 ^ 190
  | 14 => 100006124813505870482925854510513533374748169616915454948275520225286294102317742087665978297199846751216661742 * 10 ^ 190
  | 17 => 100000763719763789976227360029356302921308824909026267909537984397293564329028245934208173863691661804321743612 * 10 ^ 190
  | 18 => 100000381729326499983985646164462193973045469721895333114317442998763003954265004563800196866898963985385947309 * 10 ^ 190
  | 19 => 100000190821271655393892565695779510135325857114483863023593304676182394970534130931266422711807630108716129202 * 10 ^ 190
  | 21 => 100000047693298678780646311671960437304596644669478493760020748737659683908789815983387663856449725609738813894 * 10 ^ 190
  | 22 => 100000023845050272773299000364818675299493504182177965826984960311647445893562291482131615616774398545004555397 * 10 ^ 190
  | 23 => 100000011921992596531107306778871888232638725499778451985860322579723624373042743512317431335223585983707501116 * 10 ^ 190
  | 24 => 100000005960818905125947961244020793580122750391883730279586424697232172449535546854484820683282500361382592090 * 10 ^ 190
  | 25 => 100000002980350351465228018606370506936601184473091954331239868133901338446076746408206917156289620043378167944 * 10 ^ 190
  | 26 => 100000001490155482836504123465850663069862886478816788591054743596878997129674486251025848617940556510553296258 * 10 ^ 190
  | 27 => 100000000745071178983542949198100417060411945471903188256582999323957835214760627157086790083710030521341604390 * 10 ^ 190
  | 28 => 100000000372533402478845705481920401840242323289305929581151976933470616960496030436497373880193006580469671864 * 10 ^ 190
  | _ => 1

def Unum : ℕ → ℕ
  | 2 => 164493406684822643647241516664602518921894990120679843773555822937000747040320087383362890061975870530419996525 * 10 ^ 190
  | 3 => 120205690315959428539973816151144999076498629234049888179227155534183820578631309018645587360933525814721533838 * 10 ^ 190
  | 4 => 108232323371113819151600369654116790277475095191872690768297621544412061618696884655690963594169991723546988169 * 10 ^ 190
  | 5 => 103692775514336992633136548645703416805708091950191281197419267790380358978628148456004310655713333638343699184 * 10 ^ 190
  | 8 => 100407735619794433937868523850865246525896079064985002032911020265258295257474881439528723037237197112689299384 * 10 ^ 190
  | 9 => 100200839282608221441785276923241206048560585139488875654859661590978505339025839895039306912716958615872097427 * 10 ^ 190
  | 10 => 100099457512781808533714595890031901700601953156447751725778899463629146515191295439704196861038565275461997527 * 10 ^ 190
  | 13 => 100012271334757848914675183652635739571427510589550984513670267162089672682984420981289271395326813553904981803 * 10 ^ 190
  | 14 => 100006124813505870482925854510513533374748169616915454948275520225286294102317742087665978297199846751288769262 * 10 ^ 190
  | 17 => 100000763719763789976227360029356302921308824909026267909537984397293564329028245934208173863691667174980687833 * 10 ^ 190
  | 18 => 100000381729326499983985646164462193973045469721895333114317442998763003954265004563800196866898964964801254023 * 10 ^ 190
  | 19 => 100000190821271655393892565695779510135325857114483863023593304676182394970534130931266422711807630272323756733 * 10 ^ 190
  | 21 => 100000047693298678780646311671960437304596644669478493760020748737659683908789815983387663856449725613302521189 * 10 ^ 190
  | 22 => 100000023845050272773299000364818675299493504182177965826984960311647445893562291482131615616774398545472383954 * 10 ^ 190
  | 23 => 100000011921992596531107306778871888232638725499778451985860322579723624373042743512317431335223585983764526124 * 10 ^ 190
  | 24 => 100000005960818905125947961244020793580122750391883730279586424697232172449535546854484820683282500361389062948 * 10 ^ 190
  | 25 => 100000002980350351465228018606370506936601184473091954331239868133901338446076746408206917156289620043378853111 * 10 ^ 190
  | 26 => 100000001490155482836504123465850663069862886478816788591054743596878997129674486251025848617940565555816609684 * 10 ^ 190
  | 27 => 100000000745071178983542949198100417060411945471903188256582999323957835214760627157086790083710031361107662332 * 10 ^ 190
  | 28 => 100000000372533402478845705481920401840242323289305929581151976933470616960496030436497373880193006653650866636 * 10 ^ 190
  | _ => 1

def lBn : ℕ → ℕ
  | 0 => 20000000121479816315258404784408145560135441726591710088223821887752713983689098887583276533262827679749606583 * 10 ^ 190
  | 1 => 100000000000000000000000000000000000000000000000000000000000000000000084313930085154520150320601350711073761916 * 10 ^ 190
  | 2 => 100000000000000000000000000000000000000000000000000000000000000000000000000000603873928936590949388494257556096 * 10 ^ 190
  | 3 => 100000000000000000000000000000000000000000000000000000000000000000000000000000000005330070216131184520230518986 * 10 ^ 190
  | 4 => 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000981132208242651546987214 * 10 ^ 190
  | 5 => 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000001536570174312097660147 * 10 ^ 190
  | 6 => 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007689416621287655660 * 10 ^ 190
  | 7 => 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081499850893347488 * 10 ^ 190
  | 8 => 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001945201580122648 * 10 ^ 190
  | 9 => 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045750124994815 * 10 ^ 190
  | _ => 1

def uBn : ℕ → ℕ
  | 0 => 20000000121479816315258404784408145560135441726591710088223821887752713983689098887583276533262827679749606584 * 10 ^ 190
  | 1 => 100000000000000000000000000000000000000000000000000000000000000000000084313930085154520150320601350711073761917 * 10 ^ 190
  | 2 => 100000000000000000000000000000000000000000000000000000000000000000000000000000603873928936590949388494257556097 * 10 ^ 190
  | 3 => 100000000000000000000000000000000000000000000000000000000000000000000000000000000005330070216131184520230518987 * 10 ^ 190
  | 4 => 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000981132208242651546987215 * 10 ^ 190
  | 5 => 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000001536570174312097660148 * 10 ^ 190
  | 6 => 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007689416621287655661 * 10 ^ 190
  | 7 => 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081499850893347489 * 10 ^ 190
  | 8 => 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001945201580122649 * 10 ^ 190
  | 9 => 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045750124994816 * 10 ^ 190
  | _ => 1

def T30 : ℕ := 6469596851265 * 10 ^ 190

def tchk : (tailI 2000 60 SC 30).2 ≤ T30 := by
  decide +kernel

def zchk2 : 0 < Lnum 2 ∧ Lnum 2 ≤ zloN 2 ∧ zhiN 2 ≤ Unum 2 := by
  decide +kernel

def zchk3 : 0 < Lnum 3 ∧ Lnum 3 ≤ zloN 3 ∧ zhiN 3 ≤ Unum 3 := by
  decide +kernel

def zchk4 : 0 < Lnum 4 ∧ Lnum 4 ≤ zloN 4 ∧ zhiN 4 ≤ Unum 4 := by
  decide +kernel

def zchk5 : 0 < Lnum 5 ∧ Lnum 5 ≤ zloN 5 ∧ zhiN 5 ≤ Unum 5 := by
  decide +kernel

def zchk8 : 0 < Lnum 8 ∧ Lnum 8 ≤ zloN 8 ∧ zhiN 8 ≤ Unum 8 := by
  decide +kernel

def zchk9 : 0 < Lnum 9 ∧ Lnum 9 ≤ zloN 9 ∧ zhiN 9 ≤ Unum 9 := by
  decide +kernel

def zchk10 : 0 < Lnum 10 ∧ Lnum 10 ≤ zloN 10 ∧ zhiN 10 ≤ Unum 10 := by
  decide +kernel

def zchk13 : 0 < Lnum 13 ∧ Lnum 13 ≤ zloN 13 ∧ zhiN 13 ≤ Unum 13 := by
  decide +kernel

def zchk14 : 0 < Lnum 14 ∧ Lnum 14 ≤ zloN 14 ∧ zhiN 14 ≤ Unum 14 := by
  decide +kernel

def zchk17 : 0 < Lnum 17 ∧ Lnum 17 ≤ zloN 17 ∧ zhiN 17 ≤ Unum 17 := by
  decide +kernel

def zchk18 : 0 < Lnum 18 ∧ Lnum 18 ≤ zloN 18 ∧ zhiN 18 ≤ Unum 18 := by
  decide +kernel

def zchk19 : 0 < Lnum 19 ∧ Lnum 19 ≤ zloN 19 ∧ zhiN 19 ≤ Unum 19 := by
  decide +kernel

def zchk21 : 0 < Lnum 21 ∧ Lnum 21 ≤ zloN 21 ∧ zhiN 21 ≤ Unum 21 := by
  decide +kernel

def zchk22 : 0 < Lnum 22 ∧ Lnum 22 ≤ zloN 22 ∧ zhiN 22 ≤ Unum 22 := by
  decide +kernel

def zchk23 : 0 < Lnum 23 ∧ Lnum 23 ≤ zloN 23 ∧ zhiN 23 ≤ Unum 23 := by
  decide +kernel

def zchk24 : 0 < Lnum 24 ∧ Lnum 24 ≤ zloN 24 ∧ zhiN 24 ≤ Unum 24 := by
  decide +kernel

def zchk25 : 0 < Lnum 25 ∧ Lnum 25 ≤ zloN 25 ∧ zhiN 25 ≤ Unum 25 := by
  decide +kernel

def zchk26 : 0 < Lnum 26 ∧ Lnum 26 ≤ zloN 26 ∧ zhiN 26 ≤ Unum 26 := by
  decide +kernel

def zchk27 : 0 < Lnum 27 ∧ Lnum 27 ≤ zloN 27 ∧ zhiN 27 ≤ Unum 27 := by
  decide +kernel

def zchk28 : 0 < Lnum 28 ∧ Lnum 28 ≤ zloN 28 ∧ zhiN 28 ≤ Unum 28 := by
  decide +kernel

def bchk0 : lBn 0 ≤ BL 0 200 ∧ BH 0 200 ≤ uBn 0 := by
  decide +kernel

def bchk1 : lBn 1 ≤ BL 200 200 ∧ BH 200 200 ≤ uBn 1 := by
  decide +kernel

def bchk2 : lBn 2 ≤ BL 400 200 ∧ BH 400 200 ≤ uBn 2 := by
  decide +kernel

def bchk3 : lBn 3 ≤ BL 600 200 ∧ BH 600 200 ≤ uBn 3 := by
  decide +kernel

def bchk4 : lBn 4 ≤ BL 800 200 ∧ BH 800 200 ≤ uBn 4 := by
  decide +kernel

def bchk5 : lBn 5 ≤ BL 1000 200 ∧ BH 1000 200 ≤ uBn 5 := by
  decide +kernel

def bchk6 : lBn 6 ≤ BL 1200 200 ∧ BH 1200 200 ≤ uBn 6 := by
  decide +kernel

def bchk7 : lBn 7 ≤ BL 1400 200 ∧ BH 1400 200 ≤ uBn 7 := by
  decide +kernel

def bchk8 : lBn 8 ≤ BL 1600 200 ∧ BH 1600 200 ≤ uBn 8 := by
  decide +kernel

def bchk9 : lBn 9 ≤ BL 1800 200 ∧ BH 1800 200 ≤ uBn 9 := by
  decide +kernel

def Lf (k : ℕ) : ℚ := (Lnum k : ℚ) / (SC : ℚ)
def Uf (k : ℕ) : ℚ := (Unum k : ℚ) / (SC : ℚ)
def lB (j : ℕ) : ℚ := (lBn j : ℚ) / (SC : ℚ)
def uB (j : ℕ) : ℚ := (uBn j : ℚ) / (SC : ℚ)
def tauQ : ℚ := 16 * ((T30 : ℚ) / (SC : ℚ))

def prodUpTo (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => prodUpTo f n * f n

def fchk : tauQ < 1 ∧
    (Xn : ℚ) / 10 ^ 87 ≤ 1 - prodUpTo uB 10 * zpH Lf Uf bs / (1 - tauQ) ∧
    1 - prodUpTo lB 10 * zpL Lf Uf bs * (1 - tauQ) < ((Xn : ℚ) + 1) / 10 ^ 87 := by
  decide +kernel

lemma cast_div_SC (a : ℕ) : (((a : ℚ) / (SC : ℚ) : ℚ) : ℝ) = (a : ℝ) / SC := by
  push_cast; rfl

lemma zfact (k : ℕ) (hk : 2 ≤ k) (hN : 1 ≤ Nz k) (h : 0 < Lnum k ∧ Lnum k ≤ zloN k ∧ zhiN k ≤ Unum k) :
    0 < ((Lf k : ℚ) : ℝ) ∧ ((Lf k : ℚ) : ℝ) ≤ zeta k ∧ zeta k ≤ ((Uf k : ℚ) : ℝ) := by
  obtain ⟨h0, h1, h2⟩ := h
  have c0 : (0 : ℝ) < (Lnum k : ℝ) := Nat.cast_pos.mpr h0
  have c1 : (Lnum k : ℝ) ≤ (zloN k : ℝ) := Nat.cast_le.mpr h1
  have c2 : (zhiN k : ℝ) ≤ (Unum k : ℝ) := Nat.cast_le.mpr h2
  obtain ⟨b1, b2⟩ := zeta_bounds k hk hN
  have hS : (0 : ℝ) < SC := Nat.cast_pos.mpr SC_pos
  have eL : ((Lf k : ℚ) : ℝ) = (Lnum k : ℝ) / SC := cast_div_SC (Lnum k)
  have eU : ((Uf k : ℚ) : ℝ) = (Unum k : ℝ) / SC := cast_div_SC (Unum k)
  rw [eL, eU]
  refine ⟨div_pos c0 hS, le_trans (div_le_div_of_nonneg_right c1 hS.le) b1,
    le_trans b2 (div_le_div_of_nonneg_right c2 hS.le)⟩

lemma zfacts : ∀ q ∈ bs, 0 < ((Lf q.1 : ℚ) : ℝ) ∧ ((Lf q.1 : ℚ) : ℝ) ≤ zeta q.1 ∧ zeta q.1 ≤ ((Uf q.1 : ℚ) : ℝ) := by
  intro q hq
  simp only [bs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact zfact 2 (by norm_num) (by decide) zchk2
  · exact zfact 3 (by norm_num) (by decide) zchk3
  · exact zfact 4 (by norm_num) (by decide) zchk4
  · exact zfact 5 (by norm_num) (by decide) zchk5
  · exact zfact 8 (by norm_num) (by decide) zchk8
  · exact zfact 9 (by norm_num) (by decide) zchk9
  · exact zfact 10 (by norm_num) (by decide) zchk10
  · exact zfact 13 (by norm_num) (by decide) zchk13
  · exact zfact 14 (by norm_num) (by decide) zchk14
  · exact zfact 17 (by norm_num) (by decide) zchk17
  · exact zfact 18 (by norm_num) (by decide) zchk18
  · exact zfact 19 (by norm_num) (by decide) zchk19
  · exact zfact 21 (by norm_num) (by decide) zchk21
  · exact zfact 22 (by norm_num) (by decide) zchk22
  · exact zfact 23 (by norm_num) (by decide) zchk23
  · exact zfact 24 (by norm_num) (by decide) zchk24
  · exact zfact 25 (by norm_num) (by decide) zchk25
  · exact zfact 26 (by norm_num) (by decide) zchk26
  · exact zfact 27 (by norm_num) (by decide) zchk27
  · exact zfact 28 (by norm_num) (by decide) zchk28

lemma bfacts : ∀ j < 10, lBn j ≤ BL (200 * j) 200 ∧ BH (200 * j) 200 ≤ uBn j := by
  intro j hj
  interval_cases j
  · exact bchk0
  · exact bchk1
  · exact bchk2
  · exact bchk3
  · exact bchk4
  · exact bchk5
  · exact bchk6
  · exact bchk7
  · exact bchk8
  · exact bchk9

lemma prodUpTo_nonneg (f : ℕ → ℚ) (hf : ∀ i, 0 ≤ f i) : ∀ n, 0 ≤ prodUpTo f n
  | 0 => by simp [prodUpTo]
  | n + 1 => by simp only [prodUpTo]; exact mul_nonneg (prodUpTo_nonneg f hf n) (hf n)

lemma chain : ∀ i, i ≤ 10 →
    ((prodUpTo lB i : ℚ) : ℝ) ≤ ∏ n ∈ range (200 * i), fr n ∧
    ∏ n ∈ range (200 * i), fr n ≤ ((prodUpTo uB i : ℚ) : ℝ)
  | 0, _ => by simp [prodUpTo]
  | i + 1, hi => by
    obtain ⟨ih1, ih2⟩ := chain i (by omega)
    obtain ⟨b1, b2⟩ := bfacts i (by omega)
    obtain ⟨B1, B2⟩ := B_bounds (200 * i) 200
    have hS : (0 : ℝ) < SC := Nat.cast_pos.mpr SC_pos
    have b1' : ((lB i : ℚ) : ℝ) ≤ (BL (200 * i) 200 : ℝ) / SC := by
      unfold lB; rw [cast_div_SC]
      have : (lBn i : ℝ) ≤ BL (200 * i) 200 := Nat.cast_le.mpr b1
      gcongr
    have b2' : (BH (200 * i) 200 : ℝ) / SC ≤ ((uB i : ℚ) : ℝ) := by
      unfold uB; rw [cast_div_SC]
      have : (BH (200 * i) 200 : ℝ) ≤ uBn i := Nat.cast_le.mpr b2
      gcongr
    have l0 : (0 : ℝ) ≤ ((prodUpTo lB i : ℚ) : ℝ) := by
      have := prodUpTo_nonneg lB (fun j => by unfold lB; positivity) i
      exact_mod_cast this
    have lb0 : (0 : ℝ) ≤ ((lB i : ℚ) : ℝ) := by
      have : (0 : ℚ) ≤ lB i := by unfold lB; positivity
      exact_mod_cast this
    have hP : 0 ≤ ∏ n ∈ range (200 * i), fr n := Finset.prod_nonneg (fun m _ => fr_nonneg m)
    have hB : 0 ≤ ∏ j ∈ range 200, fr (200 * i + j) := Finset.prod_nonneg (fun m _ => fr_nonneg _)
    rw [show 200 * (i + 1) = 200 * i + 200 by ring, Finset.prod_range_add]
    simp only [prodUpTo, Rat.cast_mul]
    refine ⟨?_, ?_⟩
    · exact mul_le_mul ih1 (b1'.trans B1) lb0 hP
    · exact mul_le_mul ih2 (B2.trans b2') hB (l0.trans (ih1.trans ih2))

lemma r_bound (p : ℕ) (hp : 2000 ≤ p) :
    |Real.log (Fp p * prodZ bs (1 / p))| ≤ 16 * ((p : ℝ) ^ 30)⁻¹ := by
  obtain ⟨htake, hlen, hBc, hBs, hDs⟩ := pchk
  have hpr : (2000 : ℝ) ≤ p := by exact_mod_cast hp
  set x : ℝ := 1 / p with hxdef
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 2000 := by
    rw [hxdef]; exact one_div_le_one_div_of_le (by norm_num) hpr
  rw [Fp_eq p (by omega)]
  have hD : peval Dpoly x = x ^ 30 * peval (Dpoly.drop 30) x := by
    have := peval_append (Dpoly.take 30) (Dpoly.drop 30) x
    rw [List.take_append_drop, peval_zero_list _ _ htake, List.length_take,
      min_eq_left hlen] at this
    simpa using this
  have hsc : ∀ (l : List ℤ) (c : ℝ), (sc 2000 (absL l) : ℝ) ≤ c * 2000 ^ l.length →
      peval (absL l) (1 / 2000) ≤ c := by
    intro l c h
    have e := peval_sc 2000 (by norm_num) (absL l)
    simp only [absL, List.length_map] at e h ⊢
    push_cast at e
    rw [← e] at h
    have : (0 : ℝ) < 2000 ^ l.length := by positivity
    exact le_of_mul_le_mul_right h this
  have hc1' : |peval (Dpoly.drop 30) x| ≤ 4 := by
    calc |peval (Dpoly.drop 30) x| ≤ peval (absL (Dpoly.drop 30)) |x| := abs_peval_le _ _
      _ ≤ peval (absL (Dpoly.drop 30)) (1 / 2000) := by
        apply peval_absL_mono _ _ _ (abs_nonneg _); rw [abs_of_pos hx0]; exact hx1
      _ ≤ 4 := hsc _ 4 (by exact_mod_cast hDs)
  have hB : (1 / 2 : ℝ) ≤ peval Bpoly x := by
    have e : peval Bpoly x = peval (1 :: Bpoly.tail) x := congrArg (fun l => peval l x) hBc
    rw [e, peval_cons]
    have h1 : |peval Bpoly.tail x| ≤ peval (absL Bpoly.tail) (1 / 2000) :=
      (abs_peval_le _ _).trans (by
        apply peval_absL_mono _ _ _ (abs_nonneg _); rw [abs_of_pos hx0]; exact hx1)
    have h4 : peval (absL Bpoly.tail) (1 / 2000) ≤ 1000 :=
      hsc _ 1000 (by exact_mod_cast hBs.le)
    have h3 := neg_abs_le (peval Bpoly.tail x)
    have h5 : x * |peval Bpoly.tail x| ≤ (1 / 2000) * 1000 := by
      apply mul_le_mul hx1 (h1.trans h4) (abs_nonneg _) (by norm_num)
    have h6 : -(x * |peval Bpoly.tail x|) ≤ x * peval Bpoly.tail x := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left h3 hx0.le
    push_cast
    linarith
  have hBpos : 0 < peval Bpoly x := by linarith
  set δ : ℝ := 8 * x ^ 30 with hδ
  have hδ2 : δ ≤ 1 / 2 := by
    have : x ^ 30 ≤ x := pow_le_of_le_one hx0.le (by linarith) (by norm_num)
    rw [hδ]; linarith
  have hA : peval Apoly x = peval Dpoly x + peval Bpoly x := by rw [peval_D]; ring
  have hE : |peval Apoly x / peval Bpoly x - 1| ≤ δ := by
    rw [hA, add_div, div_self hBpos.ne', add_sub_cancel_right, abs_div, abs_of_pos hBpos, hD,
      abs_mul, abs_of_pos (pow_pos hx0 30), div_le_iff₀ hBpos, hδ]
    have hx30 : 0 < x ^ 30 := pow_pos hx0 30
    calc x ^ 30 * |peval (Dpoly.drop 30) x| ≤ x ^ 30 * 4 := by gcongr
      _ = 8 * x ^ 30 * (1 / 2) := by ring
      _ ≤ _ := by gcongr
  have hApos : 0 < peval Apoly x / peval Bpoly x := by
    have := abs_le.mp (hE.trans hδ2); linarith
  have := log_bound hApos hE hδ2
  calc _ ≤ 2 * δ := this
    _ = 16 * ((p : ℝ) ^ 30)⁻¹ := by
      rw [hδ, hxdef, one_div_pow, one_div]; ring

lemma key_log (p : Nat.Primes) : Real.log (Fp p * prodZ bs (1 / (p : ℕ))) =
    Real.log (Fp p) - (bs.map (fun q => (q.2 : ℝ) *
      -Real.log (1 - (((p : ℕ) : ℝ) ^ q.1)⁻¹))).sum := by
  have h2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.two_le
  have hx0 : (0 : ℝ) ≤ 1 / (p : ℕ) := by positivity
  have hx1 : (1 : ℝ) / (p : ℕ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  rw [Real.log_mul (Fp_pos p.prop).ne' (prodZ_pos hx0 hx1 bs bs_ge1).ne',
    log_prodZ hx0 hx1 bs bs_ge1]
  simp only [mul_neg]
  rw [list_neg]
  simp only [one_div, inv_pow]
  ring

lemma tsum_h_bounds :
    (((prodUpTo lB 10 * zpL Lf Uf bs * (1 - tauQ) : ℚ)) : ℝ) ≤ ∑' n, h n ∧
      ∑' n, h n ≤ (((prodUpTo uB 10 * zpH Lf Uf bs / (1 - tauQ) : ℚ)) : ℝ) := by
  obtain ⟨htau, -, -⟩ := fchk
  set O := ∑' n, h n with hOdef
  have hO : 0 < O := lt_of_lt_of_le (by norm_num) tsum_h_ge
  have hL := hasSum_log_of_hasProd (fun p => Fp_pos p.prop) hO hasProd_h
  have hW := hasSum_W bs bs_ge
  set W := (bs.map (fun q => (q.2 : ℝ) * Real.log (zeta q.1))).sum with hWdef
  have hr : HasSum (fun p : Nat.Primes => Real.log (Fp p * prodZ bs (1 / (p : ℕ))))
      (Real.log O - W) := by
    have hfun : (fun p : Nat.Primes => Real.log (Fp p * prodZ bs (1 / (p : ℕ)))) =
        fun p : Nat.Primes => Real.log (Fp p) - (bs.map (fun q => (q.2 : ℝ) *
          -Real.log (1 - (((p : ℕ) : ℝ) ^ q.1)⁻¹))).sum := funext key_log
    rw [hfun]
    exact hL.sub hW
  have hrt : HasSum rt (Real.log O - W) := by
    have := (hasSum_subtype_iff_indicator (s := {n : ℕ | n.Prime})
      (f := fun n => Real.log (Fp n * prodZ bs (1 / n)))).mp (by exact hr)
    convert this using 1
    funext n
    simp [rt, Set.indicator]
  have hsplit := (hrt.summable.sum_add_tsum_nat_add 2000)
  rw [hrt.tsum_eq] at hsplit
  set T := ∑' n, rt (n + 2000) with hT
  have hfin : Real.exp (∑ m ∈ range 2000, rt m) = ∏ m ∈ range 2000, fr m := by
    rw [Real.exp_sum]
    apply Finset.prod_congr rfl
    intro m _
    unfold rt fr
    split_ifs with hm
    · have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm.two_le
      have hx0 : (0 : ℝ) ≤ 1 / m := by positivity
      have hx1 : (1 : ℝ) / m < 1 := by rw [div_lt_one (by linarith)]; linarith
      exact Real.exp_log (mul_pos (Fp_pos hm) (prodZ_pos hx0 hx1 bs bs_ge1))
    · simp
  obtain ⟨hs30, -, ht30⟩ := tailI_spec 2000 60 SC 30 (by norm_num) (by norm_num) SC_pos (by norm_num)
  have hbnd : ∀ n : ℕ, |rt (n + 2000)| ≤ 16 * (((n : ℝ) + (2000 : ℕ)) ^ 30)⁻¹ := by
    intro n
    unfold rt
    split_ifs with hp
    · have := r_bound (n + 2000) (by omega)
      calc _ ≤ _ := this
        _ = _ := by rw [Nat.cast_add]
    · simp only [abs_zero]
      exact mul_nonneg (by norm_num) (inv_nonneg.mpr (pow_nonneg
        (add_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg 2000)) 30))
  have hsT : Summable (fun n => rt (n + 2000)) := (summable_nat_add_iff 2000).mpr hrt.summable
  have hsB : Summable (fun n : ℕ => (16 : ℝ) * (((n : ℝ) + (2000 : ℕ)) ^ 30)⁻¹) := hs30.mul_left _
  have hT30 : ((tailI 2000 60 SC 30).2 : ℝ) / SC ≤ (T30 : ℝ) / SC := by
    have hS : (0 : ℝ) < SC := Nat.cast_pos.mpr SC_pos
    have : ((tailI 2000 60 SC 30).2 : ℝ) ≤ T30 := Nat.cast_le.mpr tchk
    exact div_le_div_of_nonneg_right this hS.le
  have hTB : ∑' n : ℕ, (16 : ℝ) * (((n : ℝ) + (2000 : ℕ)) ^ 30)⁻¹ ≤ (tauQ : ℝ) := by
    rw [tsum_mul_left]
    have e : ((tauQ : ℚ) : ℝ) = 16 * ((T30 : ℝ) / SC) := by
      unfold tauQ; push_cast; rfl
    rw [e]
    gcongr
    exact ht30.trans hT30
  have hT1 : T ≤ (tauQ : ℝ) := by
    calc T ≤ _ := hsT.tsum_le_tsum (fun n => (abs_le.mp (hbnd n)).2) hsB
      _ ≤ _ := hTB
  have hT2 : -((tauQ : ℝ)) ≤ T := by
    have : -T ≤ (tauQ : ℝ) := by
      rw [← tsum_neg]
      calc ∑' n, -rt (n + 2000) ≤ _ := hsT.neg.tsum_le_tsum
            (fun n => by have := (abs_le.mp (hbnd n)).1; linarith) hsB
        _ ≤ _ := hTB
    linarith
  have hzpos : ∀ q ∈ bs, 0 < zeta q.1 := by
    intro q hq
    obtain ⟨hz, h1, -⟩ := zfacts q hq
    have : (0 : ℝ) < ((Lf q.1 : ℚ) : ℝ) := hz
    linarith
  obtain ⟨zp0, zp1, zp2⟩ := zp_bounds Lf Uf bs zfacts
  obtain ⟨R1, R2⟩ := chain 10 le_rfl
  have hEW := exp_W bs hzpos
  have hOe : O = zprodR bs * (∏ m ∈ range 2000, fr m) * Real.exp T := by
    rw [← Real.exp_log hO]
    have : Real.log O = W + (∑ m ∈ range 2000, rt m) + T := by linarith
    rw [this, Real.exp_add, Real.exp_add, hEW, hfin]
  have htau' : (tauQ : ℝ) < 1 := by
    have := (Rat.cast_lt (K := ℝ)).mpr htau
    rwa [Rat.cast_one] at this
  have hexp1 : 1 - (tauQ : ℝ) ≤ Real.exp T := by
    have := Real.add_one_le_exp T; linarith
  have hexp2 : Real.exp T ≤ 1 / (1 - (tauQ : ℝ)) := by
    rw [le_div_iff₀ (by linarith)]
    have h1 := Real.add_one_le_exp (-T)
    have h2 : Real.exp T * Real.exp (-T) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos T]
  have hP0 : 0 ≤ ∏ m ∈ range 2000, fr m := Finset.prod_nonneg (fun m _ => fr_nonneg m)
  have hz0 : 0 < zprodR bs := lt_of_lt_of_le zp0 zp1
  rw [show 200 * 10 = 2000 by norm_num] at R1 R2
  have hPL0 : (0 : ℝ) ≤ ((prodUpTo lB 10 : ℚ) : ℝ) :=
    Rat.cast_nonneg.mpr (prodUpTo_nonneg lB (fun j => by unfold lB; positivity) 10)
  rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_mul,
    Rat.cast_sub, Rat.cast_one]
  generalize ((prodUpTo lB 10 : ℚ) : ℝ) = PL at R1 hPL0 ⊢
  generalize ((prodUpTo uB 10 : ℚ) : ℝ) = PU at R2 ⊢
  generalize ((zpL Lf Uf bs : ℚ) : ℝ) = ZL at zp0 zp1 ⊢
  generalize ((zpH Lf Uf bs : ℚ) : ℝ) = ZH at zp2 ⊢
  generalize ((tauQ : ℚ) : ℝ) = tq at htau' hexp1 hexp2 ⊢
  have hZH : 0 ≤ ZH := le_trans hz0.le zp2
  have hPU : 0 ≤ PU := le_trans hP0 R2
  constructor
  · rw [hOe]
    calc PL * ZL * (1 - tq) = ZL * PL * (1 - tq) := by ring
      _ ≤ zprodR bs * (∏ m ∈ range 2000, fr m) * Real.exp T :=
        mul_le_mul (mul_le_mul zp1 R1 hPL0 hz0.le) hexp1 (by linarith) (mul_nonneg hz0.le hP0)
  · rw [hOe]
    calc zprodR bs * (∏ m ∈ range 2000, fr m) * Real.exp T
        ≤ ZH * PU * (1 / (1 - tq)) :=
          mul_le_mul (mul_le_mul zp2 R2 hP0 hZH) hexp2 (Real.exp_pos T).le (mul_nonneg hZH hPU)
      _ = PU * ZH / (1 - tq) := by ring

end OMA.Aux335319



theorem OMA.solution : type_of% @OMA.S_oeis_a335319.main := by
  open OMA.Aux335319 in
  have hfh : OMA.S_oeis_a335319.f = fun n => -h n + (if n = 1 then 1 else 0) := by
    funext n
    unfold OMA.S_oeis_a335319.f h g
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n <;> simp
    · rw [if_neg (show ¬ n < 2 by omega), if_neg (show ¬ n = 1 by omega)]
      rcases Nat.even_or_odd n with he | ho
      · rw [if_pos he, he.neg_one_pow]; ring
      · rw [if_neg (Nat.not_even_iff_odd.mpr ho), ho.neg_one_pow]; ring
  have hsh : Summable h := by
    apply Summable.of_norm
    simp_rw [norm_h]; exact summable_g
  have hsum : HasSum OMA.S_oeis_a335319.f (-(∑' n, h n) + 1) := by
    rw [hfh]
    exact hsh.hasSum.neg.add (hasSum_ite_eq 1 (1 : ℝ))
  refine ⟨hsum.summable, ?_⟩
  rw [hsum.tsum_eq]
  have hlen : OMA.S_oeis_a335319.digitsList.length = 87 := by decide
  have hval : Nat.ofDigits 10 OMA.S_oeis_a335319.digitsList.reverse = Xn := by decide +kernel
  rw [hlen, hval, Int.floor_eq_iff]
  obtain ⟨b1, b2⟩ := tsum_h_bounds
  obtain ⟨-, c1', c2'⟩ := fchk
  have c1r := (Rat.cast_le (K := ℝ)).mpr c1'
  have c2r := (Rat.cast_lt (K := ℝ)).mpr c2'
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_add,
    Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] at b1 b2 c1r c2r
  generalize ((prodUpTo lB 10 : ℚ) : ℝ) = PL at b1 c2r
  generalize ((prodUpTo uB 10 : ℚ) : ℝ) = PU at b2 c1r
  generalize ((zpL Lf Uf bs : ℚ) : ℝ) = ZL at b1 c2r
  generalize ((zpH Lf Uf bs : ℚ) : ℝ) = ZH at b2 c1r
  generalize ((tauQ : ℚ) : ℝ) = tq at b1 b2 c1r c2r
  generalize Xn = X at c1r c2r ⊢
  push_cast
  have h87 : (0 : ℝ) < 10 ^ 87 := by positivity
  constructor
  · have : (X : ℝ) / 10 ^ 87 ≤ 1 - ∑' n, h n := by linarith
    rw [div_le_iff₀ h87] at this
    linarith
  · have : 1 - ∑' n, h n < ((X : ℝ) + 1) / 10 ^ 87 := by linarith
    rw [lt_div_iff₀ h87] at this
    linarith
