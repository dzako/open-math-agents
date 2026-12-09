import OMAReductions.R_oeis_a046160_R1
import Mathlib

/-!
# oeis-a046160.R1.H1: every admissible bend occurs in Soddy's bowl

Write `N x y = x^2 - x*y + y^2` (the Eisenstein norm). For `b > 0` with `b % 3 ∈ {0, 2}` put
`n = b - 1`, so `3 ∤ n`. Then:
* `n ∣ N x y + 1` is solvable (`a046160_lemmaA`): a pigeonhole root modulo each prime `p ≠ 3`
  (`FiniteField.exists_root_sum_quadratic`), Hensel lifting to prime powers, and CRT.
* With `n * m = N x y + 1` the integer quintuple `(-1, n+1, m+1, n+m+1+2x-y, n+m+1+x-2y)`
  satisfies the Descartes relation and has positive entries after the first.
* Every such quintuple is reached from `bends` up to a relabelling of positions
  (`a046160_descent`): reflecting an entry larger than a third of the total sum lowers the sum
  and keeps the entries positive; when no entry can be lowered the quintuple is a permutation of
  `(-1, 2, 2, 3, 3)`.
* The length bound comes from the depth argument of the reduction (`a046160_short_word`, copied
  here because the original is private).
-/

open OMA.S_oeis_a046160

def a046160_unitRow (a : Fin 5) : Column := fun j => if j=a then 1 else 0
def a046160_fire (u : Column) (i : Fin 5) : Column := fun j =>
  if j=i then -u i else u j + u i

theorem a046160_fire_twice (u : Column) (i : Fin 5) : a046160_fire (a046160_fire u i) i = u := by
  funext j
  by_cases h : j=i <;> simp [a046160_fire,h]

theorem a046160_fire_zero (u : Column) {i : Fin 5} (h : u i=0) : a046160_fire u i = u := by
  funext j
  by_cases e : j=i <;> simp [a046160_fire,e,h]

theorem a046160_braid (u : Column) {i j : Fin 5} (h : i≠j) :
    a046160_fire (a046160_fire (a046160_fire u i) j) i = a046160_fire (a046160_fire (a046160_fire u j) i) j := by
  funext k
  have hj : j ≠ i := Ne.symm h
  by_cases a:k=i <;> by_cases b:k=j
  all_goals simp_all [a046160_fire]
  all_goals ring

inductive a046160_Asc (a : Fin 5) : ℕ → Column → Prop
  | base : a046160_Asc a 0 (a046160_unitRow a)
  | step {n u} (i : Fin 5) : a046160_Asc a n u → 0 < u i → a046160_Asc a (n+1) (a046160_fire u i)

/-- A negative firing from an ascending path can be reached by a shorter ascending path. -/
theorem a046160_exchange (a : Fin 5) (n : ℕ) : ∀ (u : Column), a046160_Asc a n u →
    ∀ i, u i < 0 → ∃ t < n, a046160_Asc a t (a046160_fire u i) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hu i hi
    cases hu with
    | base => by_cases e:i=a <;> simp [a046160_unitRow,e] at hi
    | @step k v j hv hj =>
      by_cases he : j=i
      · subst j
        exact ⟨k,by omega,by simpa [a046160_fire_twice] using hv⟩
      · have neg : v i + v j < 0 := by simpa [a046160_fire, Ne.symm he] using hi
        have hvi : v i < 0 := by omega
        obtain ⟨t,ht,htv⟩ := ih k (by omega) v hv i hvi
        have hj' : a046160_fire v i j < 0 := by simpa [a046160_fire,he,add_comm] using neg
        obtain ⟨s,hs,hsv⟩ := ih t (by omega) (a046160_fire v i) htv j hj'
        have hpos : 0 < a046160_fire (a046160_fire v i) j i := by
          simp [a046160_fire,he,Ne.symm he]; omega
        have hpos' : 0 < a046160_fire (a046160_fire (a046160_fire v i) j) i j := by
          simp [a046160_fire,he,Ne.symm he]; omega
        refine ⟨s+2,by omega,?_⟩
        have hr := a046160_Asc.step j (a046160_Asc.step i hsv hpos) hpos'
        rw [a046160_braid v (Ne.symm he),a046160_fire_twice] at hr
        exact hr

def a046160_rowAfter (a : Fin 5) : List (Fin 5) → Column
  | [] => a046160_unitRow a
  | i :: w => a046160_fire (a046160_rowAfter a w) i

theorem a046160_accessible (a : Fin 5) (w : List (Fin 5)) : ∃ n, a046160_Asc a n (a046160_rowAfter a w) := by
  induction w with
  | nil => exact ⟨0,.base⟩
  | cons i w ih =>
    obtain ⟨n,hn⟩ := ih
    rcases lt_trichotomy (a046160_rowAfter a w i) 0 with h|h|h
    · obtain ⟨t,_,ht⟩ := a046160_exchange a n _ hn i h
      exact ⟨t,ht⟩
    · exact ⟨n,by simpa [a046160_rowAfter,a046160_fire_zero _ h] using hn⟩
    · exact ⟨n+1,.step i hn h⟩

def a046160_pair (u c : Column) : ℤ := u 0*c 0 + u 1*c 1 + u 2*c 2 + u 3*c 3 + u 4*c 4
def a046160_total (c : Column) : ℤ := c 0 + c 1 + c 2 + c 3 + c 4

theorem a046160_pair_fire (u c : Column) (i : Fin 5) :
    a046160_pair (a046160_fire u i) c = a046160_pair u c + u i*(a046160_total c-3*c i) := by
  fin_cases i <;> simp +decide [a046160_pair,a046160_fire,a046160_total] <;> ring

theorem a046160_dual (u c : Column) (i : Fin 5) : a046160_pair (a046160_fire u i) c = a046160_pair u (reflect c i) := by
  fin_cases i <;> simp +decide [a046160_pair,a046160_fire,reflect,Function.update] <;> ring

theorem a046160_pair_unit (a : Fin 5) (c : Column) : a046160_pair (a046160_unitRow a) c = c a := by
  fin_cases a <;> simp +decide [a046160_unitRow,a046160_pair]

theorem a046160_col_append (c : Column) (a b : List (Fin 5)) :
    columnAfter c (a++b) = columnAfter (columnAfter c b) a := by
  induction a with
  | nil => rfl
  | cons i a ih => simp only [List.cons_append,columnAfter,ih]

theorem a046160_pair_after (a : Fin 5) (w : List (Fin 5)) (c : Column) :
    a046160_pair (a046160_rowAfter a w) c = columnAfter c w.reverse a := by
  induction w generalizing c with
  | nil => exact a046160_pair_unit a c
  | cons i w ih =>
    rw [a046160_rowAfter, a046160_dual, ih]
    rw [List.reverse_cons,a046160_col_append]
    rfl



def a046160_debt (u : Column) : ℤ :=
  (if u 3 < 0 then 1 else 0) + (if u 4 < 0 then 1 else 0) +
  (if u 3 + u 4 < 0 then 1 else 0)

theorem a046160_debt_bounds (u : Column) : 0 ≤ a046160_debt u ∧ a046160_debt u ≤ 3 := by
  unfold a046160_debt
  split_ifs <;> omega

theorem a046160_debt_at_zero_cost (u : Column) (i : Fin 5) (hi : i=3 ∨ i=4) (h : 0<u i) :
    a046160_debt (a046160_fire u i) = a046160_debt u + 1 := by
  rcases hi with rfl|rfl <;>
    simp +decide [a046160_debt,a046160_fire] <;> split_ifs <;> omega

theorem a046160_depth_bound (a : Fin 5) {n : ℕ} {u : Column} (path : a046160_Asc a n u) :
    3*(n:ℤ) ≤ 4*(a046160_pair u bends - bends a) + 3*a046160_debt u := by
  induction path with
  | base =>
    rw [a046160_pair_unit]
    have := a046160_debt_bounds (a046160_unitRow a)
    omega
  | @step n u i path h ih =>
    rw [Nat.cast_succ,a046160_pair_fire]
    by_cases hi : i=3 ∨ i=4
    · rw [a046160_debt_at_zero_cost u i hi h]
      have hz : a046160_total bends - 3*bends i = 0 := by rcases hi with rfl|rfl <;> decide
      rw [hz]; omega
    · have b1 := a046160_debt_bounds u
      have b2 := a046160_debt_bounds (a046160_fire u i)
      fin_cases i <;> norm_num +decide [a046160_total,bends] at * <;> omega

theorem a046160_word_of_asc {a : Fin 5} {n : ℕ} {u : Column} (h : a046160_Asc a n u) :
    ∃ w : List (Fin 5), w.length=n ∧ a046160_rowAfter a w=u := by
  induction h with
  | base => exact ⟨[],rfl,rfl⟩
  | step i _ _ ih =>
    obtain ⟨w,hw,rfl⟩ := ih
    exact ⟨i::w,by simp [hw],rfl⟩

theorem a046160_short_word (w : List (Fin 5)) (a : Fin 5) :
    ∃ v : List (Fin 5), 3*(v.length:ℤ) ≤ 4*(columnAfter bends w a+1)+9 ∧
      ∀ c, columnAfter c v a = columnAfter c w a := by
  obtain ⟨n,path⟩ := a046160_accessible a w.reverse
  obtain ⟨v,hv,he⟩ := a046160_word_of_asc path
  have hb := a046160_depth_bound a path
  have hd := (a046160_debt_bounds (a046160_rowAfter a w.reverse)).2
  have low : -1 ≤ bends a := by fin_cases a <;> decide
  simp only [a046160_pair_after,List.reverse_reverse] at hb
  refine ⟨v.reverse,by rw [List.length_reverse,hv]; omega,?_⟩
  intro c
  rw [← a046160_pair_after,he,a046160_pair_after,List.reverse_reverse]



/-! ## Descent on Descartes quintuples containing the outer sphere -/

def a046160_S (c : Column) : ℤ := c 0 + c 1 + c 2 + c 3 + c 4

def a046160_D (u v : Column) : ℤ :=
  a046160_S u * a046160_S v - 3 * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4)

theorem a046160_D_reflect (u v : Column) (i : Fin 5) :
    a046160_D (reflect u i) (reflect v i) = a046160_D u v := by
  fin_cases i <;> simp +decide [a046160_D, a046160_S, reflect, Function.update] <;> ring

theorem a046160_reflect_self (c : Column) (i : Fin 5) :
    reflect c i i = a046160_S c - 2 * c i := by
  simp [reflect, a046160_S]

theorem a046160_reflect_ne (c : Column) {i j : Fin 5} (h : j ≠ i) : reflect c i j = c j := by
  simp [reflect, Function.update_of_ne h]

theorem a046160_S_reflect (c : Column) (i : Fin 5) :
    a046160_S (reflect c i) = 2 * a046160_S c - 3 * c i := by
  fin_cases i <;> simp +decide [a046160_S, reflect, Function.update] <;> ring

theorem a046160_reflect_reflect (c : Column) (i : Fin 5) : reflect (reflect c i) i = c := by
  funext j
  by_cases h : j = i
  · subst h
    rw [a046160_reflect_self, a046160_S_reflect, a046160_reflect_self]
    ring
  · rw [a046160_reflect_ne _ h, a046160_reflect_ne _ h]

theorem a046160_S_comp (d : Column) (σ : Fin 5 → Fin 5) (hσ : Function.Bijective σ) :
    a046160_S (fun j => d (σ j)) = a046160_S d := by
  have h := (Equiv.ofBijective σ hσ).sum_comp d
  simp only [Fin.sum_univ_five, Equiv.ofBijective_apply] at h
  simpa [a046160_S] using h

theorem a046160_pos_aux (x p q r : ℤ) (hx : 1 ≤ x) (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (h : (-1 + x + p + q + r) * (-1 + x + p + q + r) -
      3 * (1 + x * x + p * p + q * q + r * r) = 0) :
    1 ≤ -1 + p + q + r - x := by
  have key : x * (-1 + p + q + r - x) ≥ 4 := by
    nlinarith [sq_nonneg (p - q), sq_nonneg (q - r), sq_nonneg (p - r)]
  by_contra hc
  have hc2 : -1 + p + q + r - x ≤ 0 := by omega
  nlinarith

def a046160_Valid (c : Column) : Prop :=
  c 0 = -1 ∧ a046160_D c c = 0 ∧ 1 ≤ c 1 ∧ 1 ≤ c 2 ∧ 1 ≤ c 3 ∧ 1 ≤ c 4

theorem a046160_valid_reflect (c : Column) (hc : a046160_Valid c) (i : Fin 5) (hi : i ≠ 0) :
    a046160_Valid (reflect c i) := by
  obtain ⟨h0, hD, h1, h2, h3, h4⟩ := hc
  have hD' := hD
  simp only [a046160_D, a046160_S, h0] at hD'
  refine ⟨?_, by rw [a046160_D_reflect]; exact hD, ?_⟩
  · rw [a046160_reflect_ne _ (Ne.symm hi)]; exact h0
  · fin_cases i
    · exact absurd rfl hi
    · simp +decide [reflect, Function.update, h0]
      exact ⟨by linarith [a046160_pos_aux (c 1) (c 2) (c 3) (c 4) h1 h2 h3 h4 (by linear_combination hD')], h2, h3, h4⟩
    · simp +decide [reflect, Function.update, h0]
      exact ⟨h1, by linarith [a046160_pos_aux (c 2) (c 1) (c 3) (c 4) h2 h1 h3 h4 (by linear_combination hD')], h3, h4⟩
    · simp +decide [reflect, Function.update, h0]
      exact ⟨h1, h2, by linarith [a046160_pos_aux (c 3) (c 1) (c 2) (c 4) h3 h1 h2 h4 (by linear_combination hD')], h4⟩
    · simp +decide [reflect, Function.update, h0]
      exact ⟨h1, h2, h3, by linarith [a046160_pos_aux (c 4) (c 1) (c 2) (c 3) h4 h1 h2 h3 (by linear_combination hD')]⟩

theorem a046160_not_one (x p q r : ℤ)
    (h : (-1 + x + p + q + r) * (-1 + x + p + q + r) -
      3 * (1 + x * x + p * p + q * q + r * r) = 0) : x ≠ 1 := by
  intro e
  subst e
  nlinarith [sq_nonneg (p - q), sq_nonneg (q - r), sq_nonneg (p - r)]


/-! ## Descent for the bend column -/

def a046160_Real (c : Column) : Prop :=
  ∃ (w : List (Fin 5)) (σ : Fin 5 → Fin 5), Function.Bijective σ ∧
    ∀ j, columnAfter bends w (σ j) = c j

theorem a046160_real_step (c : Column) (i : Fin 5) (h : a046160_Real (reflect c i)) :
    a046160_Real c := by
  obtain ⟨w, σ, hσ, hw⟩ := h
  refine ⟨σ i :: w, σ, hσ, fun j => ?_⟩
  show reflect (columnAfter bends w) (σ i) (σ j) = c j
  have hS : a046160_S (columnAfter bends w) = a046160_S (reflect c i) := by
    rw [← a046160_S_comp _ σ hσ]
    exact congrArg a046160_S (funext hw)
  by_cases hj : j = i
  · subst hj
    rw [a046160_reflect_self, hS, hw j, ← a046160_reflect_self, a046160_reflect_reflect]
  · have hne : σ j ≠ σ i := fun e => hj (hσ.1 e)
    rw [a046160_reflect_ne _ hne, hw j, a046160_reflect_ne _ hj]

theorem a046160_root (c : Column) (hc : a046160_Valid c)
    (hr : 3 * c 1 ≤ a046160_S c ∧ 3 * c 2 ≤ a046160_S c ∧ 3 * c 3 ≤ a046160_S c ∧
      3 * c 4 ≤ a046160_S c) :
    a046160_Real c := by
  obtain ⟨h0, hD, h1, h2, h3, h4⟩ := hc
  obtain ⟨r1, r2, r3, r4⟩ := hr
  simp only [a046160_D, a046160_S, h0] at hD r1 r2 r3 r4
  have n1 := a046160_not_one (c 1) (c 2) (c 3) (c 4) (by linear_combination hD)
  have n2 := a046160_not_one (c 2) (c 1) (c 3) (c 4) (by linear_combination hD)
  have n3 := a046160_not_one (c 3) (c 1) (c 2) (c 4) (by linear_combination hD)
  have n4 := a046160_not_one (c 4) (c 1) (c 2) (c 3) (by linear_combination hD)
  have g1 : 2 ≤ c 1 := by omega
  have g2 : 2 ≤ c 2 := by omega
  have g3 : 2 ≤ c 3 := by omega
  have g4 : 2 ≤ c 4 := by omega
  have hT : -1 + c 1 + c 2 + c 3 + c 4 ≤ 9 := by
    nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 r1), mul_nonneg (sub_nonneg.2 g2) (sub_nonneg.2 r2),
      mul_nonneg (sub_nonneg.2 g3) (sub_nonneg.2 r3), mul_nonneg (sub_nonneg.2 g4) (sub_nonneg.2 r4)]
  obtain ⟨a, ha⟩ : ∃ a, c 1 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, c 2 = b := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, c 3 = d := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, c 4 = e := ⟨_, rfl⟩
  simp only [ha, hb, hd, he] at hD hT g1 g2 g3 g4 r1 r2 r3 r4
  have a3 : a ≤ 3 := by omega
  have b3 : b ≤ 3 := by omega
  have d3 : d ≤ 3 := by omega
  have e3 : e ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases d <;> interval_cases e <;>
    norm_num at hD
  · exact ⟨[], ![0, 1, 2, 3, 4], by decide, fun j => by
      fin_cases j <;> simp [columnAfter, bends, h0, ha, hb, hd, he]⟩
  · exact ⟨[], ![0, 1, 3, 2, 4], by decide, fun j => by
      fin_cases j <;> simp [columnAfter, bends, h0, ha, hb, hd, he]⟩
  · exact ⟨[], ![0, 1, 3, 4, 2], by decide, fun j => by
      fin_cases j <;> simp [columnAfter, bends, h0, ha, hb, hd, he]⟩
  · exact ⟨[], ![0, 3, 1, 2, 4], by decide, fun j => by
      fin_cases j <;> simp [columnAfter, bends, h0, ha, hb, hd, he]⟩
  · exact ⟨[], ![0, 3, 1, 4, 2], by decide, fun j => by
      fin_cases j <;> simp [columnAfter, bends, h0, ha, hb, hd, he]⟩
  · exact ⟨[], ![0, 3, 4, 1, 2], by decide, fun j => by
      fin_cases j <;> simp [columnAfter, bends, h0, ha, hb, hd, he]⟩

theorem a046160_descent : ∀ (k : ℕ) (c : Column), a046160_Valid c → a046160_S c ≤ k →
    a046160_Real c := by
  intro k
  induction k with
  | zero =>
    intro c hc hS
    obtain ⟨h0, -, h1, h2, h3, h4⟩ := hc
    simp only [a046160_S, h0] at hS
    omega
  | succ k ih =>
    intro c hc hS
    have key : ∀ i : Fin 5, i ≠ 0 → a046160_S c < 3 * c i → a046160_Real c := by
      intro i hi hlt
      apply a046160_real_step c i
      apply ih _ (a046160_valid_reflect c hc i hi)
      rw [a046160_S_reflect]
      push_cast at hS
      omega
    by_cases q1 : a046160_S c < 3 * c 1
    · exact key 1 (by decide) q1
    by_cases q2 : a046160_S c < 3 * c 2
    · exact key 2 (by decide) q2
    by_cases q3 : a046160_S c < 3 * c 3
    · exact key 3 (by decide) q3
    by_cases q4 : a046160_S c < 3 * c 4
    · exact key 4 (by decide) q4
    exact a046160_root c hc ⟨by omega, by omega, by omega, by omega⟩

/-! ## The congruence `n ∣ x^2 - x*y + y^2 + 1` for every `n` prime to `3` -/

theorem a046160_zmod (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ∃ a b : ZMod p, a ^ 2 + 3 * b ^ 2 + 4 = 0 := by
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_three).1 h')
  have hodd : Fintype.card (ZMod p) % 2 = 1 := by
    rw [ZMod.card]
    exact hp.1.eq_two_or_odd.resolve_left hp2
  have hg : (Polynomial.C (3 : ZMod p) * Polynomial.X ^ 2 + Polynomial.C 4).degree = 2 := by
    rw [Polynomial.degree_add_C] <;> rw [Polynomial.degree_C_mul_X_pow 2 h3]
    · rfl
    · norm_num
  obtain ⟨a, b, hab⟩ := FiniteField.exists_root_sum_quadratic (Polynomial.degree_X_pow 2) hg hodd
  refine ⟨a, b, ?_⟩
  simpa [add_assoc] using hab

theorem a046160_prime (p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) :
    ∃ x y : ℤ, (p : ℤ) ∣ x ^ 2 - x * y + y ^ 2 + 1 := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact ⟨1, 0, by norm_num⟩
  have := Fact.mk hp
  obtain ⟨a, b, hab⟩ := a046160_zmod p hp2 hp3
  have huv : (p : ℤ) ∣ (a.val : ℤ) ^ 2 + 3 * (b.val : ℤ) ^ 2 + 4 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simpa [ZMod.natCast_val, ZMod.cast_id] using hab
  set u : ℤ := (a.val : ℤ)
  set v : ℤ := (b.val : ℤ)
  obtain ⟨h, hh⟩ : ∃ h : ℤ, 2 * h = p + 1 := by
    have := hp.eq_two_or_odd.resolve_left hp2
    exact ⟨((p + 1) / 2 : ℕ), by omega⟩
  refine ⟨(u + v) * h, v, ?_⟩
  have h4 : (p : ℤ) ∣ 4 * (((u + v) * h) ^ 2 - (u + v) * h * v + v ^ 2 + 1) := by
    have e : 4 * (((u + v) * h) ^ 2 - (u + v) * h * v + v ^ 2 + 1) =
        (u ^ 2 + 3 * v ^ 2 + 4) + p * ((u + v) * (2 * u + p * (u + v))) := by
      linear_combination ((u + v) * ((u + v) * 2 * h - v + u + p * (u + v))) * hh
    rw [e]
    exact dvd_add huv (dvd_mul_right _ _)
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpz.dvd_or_dvd h4 with h4' | h4'
  · exfalso
    have hle : (p : ℤ) ≤ 4 := Int.le_of_dvd (by norm_num) h4'
    have hle' : p ≤ 4 := by exact_mod_cast hle
    have h4p : p = 4 := by have := hp.two_le; omega
    rw [h4p] at hp
    norm_num at hp
  · exact h4'

theorem a046160_lift (p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) (k : ℕ) (x y : ℤ)
    (h : (p : ℤ) ^ (k + 1) ∣ x ^ 2 - x * y + y ^ 2 + 1) :
    ∃ x' y' : ℤ, (p : ℤ) ^ (k + 2) ∣ x' ^ 2 - x' * y' + y' ^ 2 + 1 := by
  obtain ⟨c, hc⟩ := h
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpdvd : (p : ℤ) ∣ x ^ 2 - x * y + y ^ 2 + 1 := by
    rw [hc]
    exact Dvd.dvd.mul_right (dvd_pow_self _ (Nat.succ_ne_zero k)) _
  by_cases hA : (p : ℤ) ∣ 2 * x - y
  · by_cases hB : (p : ℤ) ∣ 2 * y - x
    · exfalso
      have h3x : (p : ℤ) ∣ 3 * x := by
        have e : 3 * x = 2 * (2 * x - y) + (2 * y - x) := by ring
        rw [e]
        exact dvd_add (dvd_mul_of_dvd_right hA 2) hB
      have h3y : (p : ℤ) ∣ 3 * y := by
        have e : 3 * y = (2 * x - y) + 2 * (2 * y - x) := by ring
        rw [e]
        exact dvd_add hA (dvd_mul_of_dvd_right hB 2)
      have hn3 : ¬ (p : ℤ) ∣ 3 := by
        intro h3
        have : p ∣ 3 := by exact_mod_cast h3
        exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 this)
      have hx := (hpz.dvd_or_dvd h3x).resolve_left hn3
      have hy := (hpz.dvd_or_dvd h3y).resolve_left hn3
      have hN : (p : ℤ) ∣ x ^ 2 - x * y + y ^ 2 := by
        have e : x ^ 2 - x * y + y ^ 2 = x * x - x * y + y * y := by ring
        rw [e]
        exact dvd_add (dvd_sub (dvd_mul_of_dvd_left hx x) (dvd_mul_of_dvd_left hx y))
          (dvd_mul_of_dvd_left hy y)
      have h1 : (p : ℤ) ∣ 1 := by
        have := dvd_sub hpdvd hN
        simpa using this
      exact hpz.not_dvd_one h1
    · obtain ⟨u, v, huv⟩ := (hpz.coprime_iff_not_dvd).2 hB
      refine ⟨x, y + (p : ℤ) ^ (k + 1) * (-c * v), c * u + (p : ℤ) ^ k * (c * v) ^ 2, ?_⟩
      linear_combination hc - ((p : ℤ) ^ (k + 1) * c) * huv
  · obtain ⟨u, v, huv⟩ := (hpz.coprime_iff_not_dvd).2 hA
    refine ⟨x + (p : ℤ) ^ (k + 1) * (-c * v), y, c * u + (p : ℤ) ^ k * (c * v) ^ 2, ?_⟩
    linear_combination hc - ((p : ℤ) ^ (k + 1) * c) * huv

theorem a046160_ppow (p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) :
    ∀ k : ℕ, ∃ x y : ℤ, (p : ℤ) ^ (k + 1) ∣ x ^ 2 - x * y + y ^ 2 + 1
  | 0 => by simpa using a046160_prime p hp hp3
  | k + 1 => by
    obtain ⟨x, y, h⟩ := a046160_ppow p hp hp3 k
    exact a046160_lift p hp hp3 k x y h

theorem a046160_shift (a x y s t : ℤ) (h : a ∣ x ^ 2 - x * y + y ^ 2 + 1) :
    a ∣ (x + a * s) ^ 2 - (x + a * s) * (y + a * t) + (y + a * t) ^ 2 + 1 := by
  have e : (x + a * s) ^ 2 - (x + a * s) * (y + a * t) + (y + a * t) ^ 2 + 1 =
      (x ^ 2 - x * y + y ^ 2 + 1) +
        a * (s * (2 * x - y) + t * (2 * y - x) + a * (s ^ 2 - s * t + t ^ 2)) := by ring
  rw [e]
  exact dvd_add h (dvd_mul_right _ _)

theorem a046160_comb (a b : ℕ) (hab : Nat.Coprime a b)
    (ha : ∃ x y : ℤ, (a : ℤ) ∣ x ^ 2 - x * y + y ^ 2 + 1)
    (hb : ∃ x y : ℤ, (b : ℤ) ∣ x ^ 2 - x * y + y ^ 2 + 1) :
    ∃ x y : ℤ, ((a * b : ℕ) : ℤ) ∣ x ^ 2 - x * y + y ^ 2 + 1 := by
  obtain ⟨x1, y1, h1⟩ := ha
  obtain ⟨x2, y2, h2⟩ := hb
  have hc : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
  obtain ⟨u, v, huv⟩ := hc
  refine ⟨x1 * (v * b) + x2 * (u * a), y1 * (v * b) + y2 * (u * a), ?_⟩
  push_cast
  apply IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.mpr hab)
  · have hX : x1 * (v * b) + x2 * (u * a) = x1 + a * (u * (x2 - x1)) := by
      linear_combination x1 * huv
    have hY : y1 * (v * b) + y2 * (u * a) = y1 + a * (u * (y2 - y1)) := by
      linear_combination y1 * huv
    rw [hX, hY]
    exact a046160_shift _ _ _ _ _ h1
  · have hX : x1 * (v * b) + x2 * (u * a) = x2 + b * (v * (x1 - x2)) := by
      linear_combination x2 * huv
    have hY : y1 * (v * b) + y2 * (u * a) = y2 + b * (v * (y1 - y2)) := by
      linear_combination y2 * huv
    rw [hX, hY]
    exact a046160_shift _ _ _ _ _ h2

theorem a046160_lemmaA (n : ℕ) (hn : n % 3 ≠ 0) :
    ∃ x y : ℤ, (n : ℤ) ∣ x ^ 2 - x * y + y ^ 2 + 1 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hp3 : p ≠ 3 := by
      rintro rfl
      apply hn
      simp [pow_succ, Nat.mul_mod_left]
    obtain ⟨x, y, h⟩ := a046160_ppow p hp hp3 j
    exact ⟨x, y, by push_cast; exact h⟩
  | zero => simp at hn
  | one => exact ⟨0, 0, by simp⟩
  | coprime a b ha hb hab iha ihb =>
    have h3a : a % 3 ≠ 0 := by
      intro h
      apply hn
      rw [Nat.mul_mod, h, zero_mul, Nat.zero_mod]
    have h3b : b % 3 ≠ 0 := by
      intro h
      apply hn
      rw [Nat.mul_mod, h, mul_zero, Nat.zero_mod]
    exact a046160_comb a b hab (iha h3a) (ihb h3b)

/-! ## The configuration attached to a solution of `n * m = x^2 - x*y + y^2 + 1` -/

def a046160_cfg (n m x y : ℤ) : Column :=
  ![-1, n + 1, m + 1, n + m + 1 + 2 * x - y, n + m + 1 + x - 2 * y]

theorem a046160_cfg_valid (n m x y : ℤ) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (h : n * m = x ^ 2 - x * y + y ^ 2 + 1) : a046160_Valid (a046160_cfg n m x y) := by
  have q1 : (2 * x - y) ^ 2 + 3 * y ^ 2 = 4 * (n * m - 1) := by linear_combination (-4 : ℤ) * h
  have q2 : (x - 2 * y) ^ 2 + 3 * x ^ 2 = 4 * (n * m - 1) := by linear_combination (-4 : ℤ) * h
  have q3 : 4 * (n * m) ≤ (n + m) ^ 2 := by nlinarith [sq_nonneg (n - m)]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [a046160_D, a046160_S, a046160_cfg]
    linear_combination (6 : ℤ) * h
  · simp [a046160_cfg]
    linarith
  · simp [a046160_cfg]
    linarith
  · simp [a046160_cfg]
    by_contra hc
    have hc' : 2 * x - y + (n + m) < 0 := by linarith
    nlinarith [sq_nonneg y]
  · simp [a046160_cfg]
    by_contra hc
    have hc' : x - 2 * y + (n + m) < 0 := by linarith
    nlinarith [sq_nonneg x]

theorem OMA.solution : OMA.R_oeis_a046160_R1.H1 := by
  intro b hb h3 hm3
  have hb2 : 2 ≤ b := by omega
  obtain ⟨x, y, hxy⟩ := a046160_lemmaA (b - 1).toNat (by omega)
  have hcast : (((b - 1).toNat : ℕ) : ℤ) = b - 1 := Int.toNat_of_nonneg (by omega)
  rw [hcast] at hxy
  obtain ⟨m, hm⟩ := hxy
  have hN : 0 ≤ x ^ 2 - x * y + y ^ 2 := by nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]
  have hm0 : 0 ≤ m := by
    by_contra hc
    have : (b - 1) * m < 0 := mul_neg_of_pos_of_neg (by omega) (by omega)
    linarith
  have hv := a046160_cfg_valid (b - 1) m x y (by omega) hm0 (by linarith)
  obtain ⟨w, σ, -, hw⟩ := a046160_descent _ _ hv (Int.self_le_toNat _)
  obtain ⟨v, hv1, hv2⟩ := a046160_short_word w (σ 1)
  have hval : columnAfter bends w (σ 1) = b := by
    rw [hw 1]
    simp [a046160_cfg]
  refine ⟨v, σ 1, ?_, ?_⟩
  · rw [hval] at hv1
    exact hv1
  · rw [hv2, hval]
