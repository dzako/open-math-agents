import OMAReductions.R_oeis_a046160_R1
import Mathlib

/-!
# oeis-a046160.R1.H2: equatorial bends also occur off the equator

Write `N x y = x^2 - x*y + y^2`. A matrix `M = [[α, γ], [β, δ]]` over `ℤ[ω]` with `det M = 1`
gives a configuration of the outer sphere and four spheres tangent to it: bends
`N α + N β + 1, ...` and weighted heights `N α - N β, ...` (`a046160_cM`, `a046160_hM`). These
pairs satisfy the Descartes relations, and a descent on pairs of columns (reflect an entry larger
than a third of the sum; the minimal pairs are relabellings of `(bends, weightedHeights)`) shows
that they are reached by words (`a046160_descent2`). So a bend `b` occurs off the equator as soon
as `b - 1 = N α + N β` with `det M = 1` and `N α ≠ N β`.
* `M` exists when `n ∣ N z + 1` (`a046160_lemmaA`: pigeonhole mod primes, Hensel, CRT), by
  reduction of the Hermitian form `[[n, z], [conj z, m]]` (`a046160_herm`).
* For `b ≡ 2 (mod 3)` one has `N α ≢ N β (mod 3)`.
* For `b ≡ 3 (mod 12)`, `n = 2q`: if `N α = N β` then `conj z ≡ ζ z (mod n)` for a unit `ζ`
  (`a046160_mirror`). Taking `z ≡ z₀ (mod q)` and `z ≡ 1` or `ω (mod 2)`, both choices cannot be
  symmetric, since that would force `q ∣ z₀` (`a046160_final`).
* Bends `b ≡ 1 (mod 3)` never occur (`a046160_bend_residue`), and the length bound is the depth
  argument of the reduction (`a046160_short_word`, copied because the original is private).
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


theorem a046160_pair_gain (a : Fin 5) {n : ℕ} {u : Column} (path : a046160_Asc a n u) :
    (a046160_pair u bends) % 3 = (bends a) % 3 ∧
    a046160_pair u weightedHeights - weightedHeights a ≤ a046160_pair u bends - bends a ∧
    weightedHeights a - a046160_pair u weightedHeights ≤ a046160_pair u bends - bends a := by
  induction path with
  | base => simp only [a046160_pair_unit,sub_self,le_refl,and_self]
  | @step n u i path h ih =>
    obtain ⟨hm,h1,h2⟩ := ih
    rw [a046160_pair_fire,a046160_pair_fire]
    fin_cases i <;>
      norm_num +decide [a046160_total,bends,weightedHeights] at * <;> omega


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


/-! ## Descent for the pair (bend column, weighted-height column) -/

def a046160_Real2 (c h : Column) : Prop :=
  ∃ (w : List (Fin 5)) (σ : Fin 5 → Fin 5), Function.Bijective σ ∧
    ∀ j, columnAfter bends w (σ j) = c j ∧ columnAfter weightedHeights w (σ j) = h j

theorem a046160_real2_step (c h : Column) (i : Fin 5) (hr : a046160_Real2 (reflect c i) (reflect h i)) :
    a046160_Real2 c h := by
  obtain ⟨w, σ, hσ, hw⟩ := hr
  refine ⟨σ i :: w, σ, hσ, fun j => ?_⟩
  show reflect (columnAfter bends w) (σ i) (σ j) = c j ∧
    reflect (columnAfter weightedHeights w) (σ i) (σ j) = h j
  have hS : a046160_S (columnAfter bends w) = a046160_S (reflect c i) := by
    rw [← a046160_S_comp _ σ hσ]
    exact congrArg a046160_S (funext fun k => (hw k).1)
  have hT : a046160_S (columnAfter weightedHeights w) = a046160_S (reflect h i) := by
    rw [← a046160_S_comp _ σ hσ]
    exact congrArg a046160_S (funext fun k => (hw k).2)
  by_cases hj : j = i
  · subst hj
    constructor
    · rw [a046160_reflect_self, hS, (hw j).1, ← a046160_reflect_self, a046160_reflect_reflect]
    · rw [a046160_reflect_self, hT, (hw j).2, ← a046160_reflect_self, a046160_reflect_reflect]
  · have hne : σ j ≠ σ i := fun e => hj (hσ.1 e)
    rw [a046160_reflect_ne _ hne, (hw j).1, a046160_reflect_ne _ hj,
      a046160_reflect_ne _ hne, (hw j).2, a046160_reflect_ne _ hj]
    exact ⟨rfl, rfl⟩

def a046160_Valid2 (c h : Column) : Prop :=
  c 0 = -1 ∧ h 0 = 0 ∧ a046160_D c c = 0 ∧ a046160_D c h = 0 ∧ a046160_D h h = -6 ∧
    1 ≤ c 1 ∧ 1 ≤ c 2 ∧ 1 ≤ c 3 ∧ 1 ≤ c 4 ∧ ∀ i, c i % 3 = 0 → h i % 3 = 0

theorem a046160_three_dvd_S (c : Column) (k : ℤ) (h : a046160_D c c = 3 * k) :
    (3 : ℤ) ∣ a046160_S c := by
  have h1 : (3 : ℤ) ∣ a046160_S c * a046160_S c :=
    ⟨k + (c 0 * c 0 + c 1 * c 1 + c 2 * c 2 + c 3 * c 3 + c 4 * c 4), by
      simp only [a046160_D] at h
      linear_combination h⟩
  rcases Int.prime_three.dvd_or_dvd h1 with h2 | h2 <;> exact h2

theorem a046160_valid2_reflect (c h : Column) (hc : a046160_Valid2 c h) (i : Fin 5) (hi : i ≠ 0) :
    a046160_Valid2 (reflect c i) (reflect h i) := by
  obtain ⟨h0, hh0, hD, hDch, hDhh, h1, h2, h3, h4, hres⟩ := hc
  have hv : a046160_Valid (reflect c i) :=
    a046160_valid_reflect c ⟨h0, hD, h1, h2, h3, h4⟩ i hi
  obtain ⟨g0, gD, g1, g2, g3, g4⟩ := hv
  have hSc : (3 : ℤ) ∣ a046160_S c := a046160_three_dvd_S c 0 (by rw [hD]; ring)
  have hSh : (3 : ℤ) ∣ a046160_S h := a046160_three_dvd_S h (-2) (by rw [hDhh]; ring)
  refine ⟨g0, ?_, gD, by rw [a046160_D_reflect]; exact hDch, by rw [a046160_D_reflect]; exact hDhh,
    g1, g2, g3, g4, ?_⟩
  · rw [a046160_reflect_ne _ (Ne.symm hi)]
    exact hh0
  · intro j hj
    by_cases hji : j = i
    · subst hji
      rw [a046160_reflect_self] at hj ⊢
      have := hres j (by omega)
      omega
    · rw [a046160_reflect_ne _ hji] at hj ⊢
      exact hres j hj

theorem a046160_hsolve (u u' v v' : ℤ) (h1 : u + u' = 0) (hv : v % 3 = 0) (hv' : v' % 3 = 0)
    (hq : (u + u' + v + v') * (u + u' + v + v') - 3 * (u * u + u' * u' + v * v + v' * v') = -6) :
    (u = 1 ∨ u = -1) ∧ u' = -u ∧ v = 0 ∧ v' = 0 := by
  obtain ⟨s, rfl⟩ : ∃ s, v = 3 * s := ⟨v / 3, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, v' = 3 * t := ⟨v' / 3, by omega⟩
  have hu' : u' = -u := by linarith
  subst hu'
  have e6 : 6 * (u * u + 3 * (s * s - s * t + t * t)) = 6 := by linear_combination -hq
  have hB : 0 ≤ s * s - s * t + t * t := by nlinarith [sq_nonneg (s - t), sq_nonneg s, sq_nonneg t]
  have hA : 0 ≤ u * u := mul_self_nonneg u
  generalize hAd : u * u = A at e6 hA
  generalize hBd : s * s - s * t + t * t = B at e6 hB
  have hB0 : B = 0 := by omega
  have hA1 : A = 1 := by omega
  subst hB0 hA1
  have hs2 : s * s ≤ 0 := by nlinarith [sq_nonneg (s - t), sq_nonneg t]
  have ht2 : t * t ≤ 0 := by nlinarith [sq_nonneg (s - t), sq_nonneg s]
  have hs0 : s = 0 := mul_self_eq_zero.mp (le_antisymm hs2 (mul_self_nonneg s))
  have ht0 : t = 0 := mul_self_eq_zero.mp (le_antisymm ht2 (mul_self_nonneg t))
  have hu : (u - 1) * (u + 1) = 0 := by linear_combination hAd
  rcases mul_eq_zero.1 hu with hu1 | hu1
  · exact ⟨Or.inl (by linarith), rfl, by simp [hs0], by simp [ht0]⟩
  · exact ⟨Or.inr (by linarith), rfl, by simp [hs0], by simp [ht0]⟩

theorem a046160_root2 (c h : Column) (hc : a046160_Valid2 c h)
    (hr : 3 * c 1 ≤ a046160_S c ∧ 3 * c 2 ≤ a046160_S c ∧ 3 * c 3 ≤ a046160_S c ∧
      3 * c 4 ≤ a046160_S c) :
    a046160_Real2 c h := by
  obtain ⟨h0, hh0, hD, hDch, hDhh, h1, h2, h3, h4, hres⟩ := hc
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
  · have hs : h 1 + h 2 = 0 := by
      simp only [a046160_D, a046160_S, h0, hh0, ha, hb, hd, he] at hDch
      linarith
    obtain ⟨hu | hu, hu', hv, hv'⟩ := a046160_hsolve (h 1) (h 2) (h 3) (h 4) hs
      (hres 3 (by simp [hd])) (hres 4 (by simp [he]))
      (by simp only [a046160_D, a046160_S, hh0] at hDhh; linear_combination hDhh)
    · exact ⟨[], ![0, 1, 2, 3, 4], by decide, fun j => by
        fin_cases j <;> simp [columnAfter, bends, weightedHeights, h0, hh0, ha, hb, hd, he, hu, hu', hv, hv']⟩
    · exact ⟨[], ![0, 2, 1, 3, 4], by decide, fun j => by
        fin_cases j <;> simp [columnAfter, bends, weightedHeights, h0, hh0, ha, hb, hd, he, hu, hu', hv, hv']⟩
  · have hs : h 1 + h 3 = 0 := by
      simp only [a046160_D, a046160_S, h0, hh0, ha, hb, hd, he] at hDch
      linarith
    obtain ⟨hu | hu, hu', hv, hv'⟩ := a046160_hsolve (h 1) (h 3) (h 2) (h 4) hs
      (hres 2 (by simp [hb])) (hres 4 (by simp [he]))
      (by simp only [a046160_D, a046160_S, hh0] at hDhh; linear_combination hDhh)
    · exact ⟨[], ![0, 1, 3, 2, 4], by decide, fun j => by
        fin_cases j <;> simp [columnAfter, bends, weightedHeights, h0, hh0, ha, hb, hd, he, hu, hu', hv, hv']⟩
    · exact ⟨[], ![0, 2, 3, 1, 4], by decide, fun j => by
        fin_cases j <;> simp [columnAfter, bends, weightedHeights, h0, hh0, ha, hb, hd, he, hu, hu', hv, hv']⟩
  · have hs : h 1 + h 4 = 0 := by
      simp only [a046160_D, a046160_S, h0, hh0, ha, hb, hd, he] at hDch
      linarith
    obtain ⟨hu | hu, hu', hv, hv'⟩ := a046160_hsolve (h 1) (h 4) (h 2) (h 3) hs
      (hres 2 (by simp [hb])) (hres 3 (by simp [hd]))
      (by simp only [a046160_D, a046160_S, hh0] at hDhh; linear_combination hDhh)
    · exact ⟨[], ![0, 1, 3, 4, 2], by decide, fun j => by
        fin_cases j <;> simp [columnAfter, bends, weightedHeights, h0, hh0, ha, hb, hd, he, hu, hu', hv, hv']⟩
    · exact ⟨[], ![0, 2, 3, 4, 1], by decide, fun j => by
        fin_cases j <;> simp [columnAfter, bends, weightedHeights, h0, hh0, ha, hb, hd, he, hu, hu', hv, hv']⟩
  · have hs : h 2 + h 3 = 0 := by
      simp only [a046160_D, a046160_S, h0, hh0, ha, hb, hd, he] at hDch
      linarith
    obtain ⟨hu | hu, hu', hv, hv'⟩ := a046160_hsolve (h 2) (h 3) (h 1) (h 4) hs
      (hres 1 (by simp [ha])) (hres 4 (by simp [he]))
      (by simp only [a046160_D, a046160_S, hh0] at hDhh; linear_combination hDhh)
    · exact ⟨[], ![0, 3, 1, 2, 4], by decide, fun j => by
        fin_cases j <;> simp [columnAfter, bends, weightedHeights, h0, hh0, ha, hb, hd, he, hu, hu', hv, hv']⟩
    · exact ⟨[], ![0, 3, 2, 1, 4], by decide, fun j => by
        fin_cases j <;> simp [columnAfter, bends, weightedHeights, h0, hh0, ha, hb, hd, he, hu, hu', hv, hv']⟩
  · have hs : h 2 + h 4 = 0 := by
      simp only [a046160_D, a046160_S, h0, hh0, ha, hb, hd, he] at hDch
      linarith
    obtain ⟨hu | hu, hu', hv, hv'⟩ := a046160_hsolve (h 2) (h 4) (h 1) (h 3) hs
      (hres 1 (by simp [ha])) (hres 3 (by simp [hd]))
      (by simp only [a046160_D, a046160_S, hh0] at hDhh; linear_combination hDhh)
    · exact ⟨[], ![0, 3, 1, 4, 2], by decide, fun j => by
        fin_cases j <;> simp [columnAfter, bends, weightedHeights, h0, hh0, ha, hb, hd, he, hu, hu', hv, hv']⟩
    · exact ⟨[], ![0, 3, 2, 4, 1], by decide, fun j => by
        fin_cases j <;> simp [columnAfter, bends, weightedHeights, h0, hh0, ha, hb, hd, he, hu, hu', hv, hv']⟩
  · have hs : h 3 + h 4 = 0 := by
      simp only [a046160_D, a046160_S, h0, hh0, ha, hb, hd, he] at hDch
      linarith
    obtain ⟨hu | hu, hu', hv, hv'⟩ := a046160_hsolve (h 3) (h 4) (h 1) (h 2) hs
      (hres 1 (by simp [ha])) (hres 2 (by simp [hb]))
      (by simp only [a046160_D, a046160_S, hh0] at hDhh; linear_combination hDhh)
    · exact ⟨[], ![0, 3, 4, 1, 2], by decide, fun j => by
        fin_cases j <;> simp [columnAfter, bends, weightedHeights, h0, hh0, ha, hb, hd, he, hu, hu', hv, hv']⟩
    · exact ⟨[], ![0, 3, 4, 2, 1], by decide, fun j => by
        fin_cases j <;> simp [columnAfter, bends, weightedHeights, h0, hh0, ha, hb, hd, he, hu, hu', hv, hv']⟩

theorem a046160_descent2 : ∀ (k : ℕ) (c h : Column), a046160_Valid2 c h → a046160_S c ≤ k →
    a046160_Real2 c h := by
  intro k
  induction k with
  | zero =>
    intro c h hc hS
    obtain ⟨h0, -, -, -, -, h1, h2, h3, h4, -⟩ := hc
    simp only [a046160_S, h0] at hS
    omega
  | succ k ih =>
    intro c h hc hS
    have key : ∀ i : Fin 5, i ≠ 0 → a046160_S c < 3 * c i → a046160_Real2 c h := by
      intro i hi hlt
      apply a046160_real2_step c h i
      apply ih _ _ (a046160_valid2_reflect c h hc i hi)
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
    exact a046160_root2 c h hc ⟨by omega, by omega, by omega, by omega⟩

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

/-! ## Eisenstein integers as pairs `x + y ω` (`ω^2 = -1 - ω`)

A matrix `[[α, γ], [β, δ]]` of Eisenstein integers is given by the eight integers
`a1 a2 b1 b2 c1 c2 d1 d2` (`α = a1 + a2 ω` and so on). -/

def a046160_N (x y : ℤ) : ℤ := x ^ 2 - x * y + y ^ 2

theorem a046160_N_nonneg (x y : ℤ) : 0 ≤ a046160_N x y := by
  unfold a046160_N
  nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]

theorem a046160_N_mod3 (x y : ℤ) : a046160_N x y % 3 = 0 ∨ a046160_N x y % 3 = 1 := by
  obtain ⟨k, hk⟩ : ∃ k, x + y = 3 * k ∨ x + y = 3 * k + 1 ∨ x + y = 3 * k + 2 :=
    ⟨(x + y) / 3, by omega⟩
  have e : a046160_N x y = (x + y) ^ 2 - 3 * (x * y) := by unfold a046160_N; ring
  rcases hk with hk | hk | hk
  · have e2 : a046160_N x y = 3 * (3 * k ^ 2 - x * y) := by rw [e, hk]; ring
    generalize 3 * k ^ 2 - x * y = r at e2
    omega
  · have e2 : a046160_N x y = 3 * (3 * k ^ 2 + 2 * k - x * y) + 1 := by rw [e, hk]; ring
    generalize 3 * k ^ 2 + 2 * k - x * y = r at e2
    omega
  · have e2 : a046160_N x y = 3 * (3 * k ^ 2 + 4 * k + 1 - x * y) + 1 := by rw [e, hk]; ring
    generalize 3 * k ^ 2 + 4 * k + 1 - x * y = r at e2
    omega

/-- Real part and `ω`-part of a product of Eisenstein integers. -/
def a046160_mr (p1 p2 q1 q2 : ℤ) : ℤ := p1 * q1 - p2 * q2
def a046160_mi (p1 p2 q1 q2 : ℤ) : ℤ := p1 * q2 + p2 * q1 - p2 * q2

/-- `det M = α δ - β γ`. -/
def a046160_dre (a1 a2 b1 b2 c1 c2 d1 d2 : ℤ) : ℤ := a1 * d1 - a2 * d2 - b1 * c1 + b2 * c2
def a046160_dim (a1 a2 b1 b2 c1 c2 d1 d2 : ℤ) : ℤ := a1 * d2 + a2 * d1 - a2 * d2 - b1 * c2 - b2 * c1 + b2 * c2
/-- `z = conj α * γ + conj β * δ`, the off-diagonal entry of `M^* M`. -/
def a046160_zre (a1 a2 b1 b2 c1 c2 d1 d2 : ℤ) : ℤ := a1 * c1 - a2 * c1 + a2 * c2 + b1 * d1 - b2 * d1 + b2 * d2
def a046160_zim (a1 a2 b1 b2 c1 c2 d1 d2 : ℤ) : ℤ := a1 * c2 - a2 * c1 + b1 * d2 - b2 * d1

theorem a046160_lagrange (a1 a2 b1 b2 c1 c2 d1 d2 : ℤ) :
    ((a046160_N a1 a2) + (a046160_N b1 b2)) * ((a046160_N c1 c2) + (a046160_N d1 d2)) = a046160_N (a046160_zre a1 a2 b1 b2 c1 c2 d1 d2) (a046160_zim a1 a2 b1 b2 c1 c2 d1 d2) + a046160_N (a046160_dre a1 a2 b1 b2 c1 c2 d1 d2) (a046160_dim a1 a2 b1 b2 c1 c2 d1 d2) := by
  simp only [a046160_N, a046160_zre, a046160_zim, a046160_dre, a046160_dim]
  ring

/-- Bend column of the configuration: the outer sphere and the spheres tangent to it at the
cusps `α/β`, `γ/δ`, `(α+γ)/(β+δ)`, `(α+εγ)/(β+εδ)` with `ε = 1 + ω`. -/
def a046160_cM (a1 a2 b1 b2 c1 c2 d1 d2 : ℤ) : Column :=
  ![-1, a046160_N a1 a2 + a046160_N b1 b2 + 1, a046160_N c1 c2 + a046160_N d1 d2 + 1,
    a046160_N (a1 + c1) (a2 + c2) + a046160_N (b1 + d1) (b2 + d2) + 1,
    a046160_N (a1 + c1 - c2) (a2 + c1) + a046160_N (b1 + d1 - d2) (b2 + d1) + 1]

/-- Weighted-height column of the same configuration. -/
def a046160_hM (a1 a2 b1 b2 c1 c2 d1 d2 : ℤ) : Column :=
  ![0, a046160_N a1 a2 - a046160_N b1 b2, a046160_N c1 c2 - a046160_N d1 d2,
    a046160_N (a1 + c1) (a2 + c2) - a046160_N (b1 + d1) (b2 + d2),
    a046160_N (a1 + c1 - c2) (a2 + c1) - a046160_N (b1 + d1 - d2) (b2 + d1)]

theorem a046160_Dcc (a1 a2 b1 b2 c1 c2 d1 d2 : ℤ) :
    a046160_D (a046160_cM a1 a2 b1 b2 c1 c2 d1 d2) (a046160_cM a1 a2 b1 b2 c1 c2 d1 d2) = 6 * (a046160_N (a046160_dre a1 a2 b1 b2 c1 c2 d1 d2) (a046160_dim a1 a2 b1 b2 c1 c2 d1 d2) - 1) := by
  simp [a046160_D, a046160_S, a046160_cM, a046160_N, a046160_dre, a046160_dim]
  ring

theorem a046160_Dch (a1 a2 b1 b2 c1 c2 d1 d2 : ℤ) : a046160_D (a046160_cM a1 a2 b1 b2 c1 c2 d1 d2) (a046160_hM a1 a2 b1 b2 c1 c2 d1 d2) = 0 := by
  simp [a046160_D, a046160_S, a046160_cM, a046160_hM, a046160_N]
  ring

theorem a046160_Dhh (a1 a2 b1 b2 c1 c2 d1 d2 : ℤ) :
    a046160_D (a046160_hM a1 a2 b1 b2 c1 c2 d1 d2) (a046160_hM a1 a2 b1 b2 c1 c2 d1 d2) = -6 * (a046160_N (a046160_dre a1 a2 b1 b2 c1 c2 d1 d2) (a046160_dim a1 a2 b1 b2 c1 c2 d1 d2) - 1) - 6 := by
  simp [a046160_D, a046160_S, a046160_hM, a046160_N, a046160_dre, a046160_dim]
  ring

theorem a046160_cM_valid (a1 a2 b1 b2 c1 c2 d1 d2 : ℤ) (g1 : (a046160_dre a1 a2 b1 b2 c1 c2 d1 d2) = 1) (g2 : (a046160_dim a1 a2 b1 b2 c1 c2 d1 d2) = 0) :
    a046160_Valid2 (a046160_cM a1 a2 b1 b2 c1 c2 d1 d2) (a046160_hM a1 a2 b1 b2 c1 c2 d1 d2) := by
  have hN1 : a046160_N (a046160_dre a1 a2 b1 b2 c1 c2 d1 d2) (a046160_dim a1 a2 b1 b2 c1 c2 d1 d2) = 1 := by rw [g1, g2]; norm_num [a046160_N]
  have p1 := a046160_N_nonneg a1 a2
  have p2 := a046160_N_nonneg b1 b2
  have p3 := a046160_N_nonneg c1 c2
  have p4 := a046160_N_nonneg d1 d2
  have p5 := a046160_N_nonneg (a1 + c1) (a2 + c2)
  have p6 := a046160_N_nonneg (b1 + d1) (b2 + d2)
  have p7 := a046160_N_nonneg (a1 + c1 - c2) (a2 + c1)
  have p8 := a046160_N_nonneg (b1 + d1 - d2) (b2 + d1)
  refine ⟨rfl, rfl, by rw [a046160_Dcc, hN1]; ring, a046160_Dch a1 a2 b1 b2 c1 c2 d1 d2, by rw [a046160_Dhh, hN1]; ring,
    ?_, ?_, ?_, ?_, ?_⟩
  · simp [a046160_cM]; linarith
  · simp [a046160_cM]; linarith
  · simp [a046160_cM]; linarith
  · simp [a046160_cM]; linarith
  · intro i hi
    have r1 := a046160_N_mod3 a1 a2
    have r2 := a046160_N_mod3 b1 b2
    have r3 := a046160_N_mod3 c1 c2
    have r4 := a046160_N_mod3 d1 d2
    have r5 := a046160_N_mod3 (a1 + c1) (a2 + c2)
    have r6 := a046160_N_mod3 (b1 + d1) (b2 + d2)
    have r7 := a046160_N_mod3 (a1 + c1 - c2) (a2 + c1)
    have r8 := a046160_N_mod3 (b1 + d1 - d2) (b2 + d1)
    fin_cases i <;> simp [a046160_cM, a046160_hM] at hi ⊢ <;> omega

/-! ## Reduction of unimodular binary Hermitian forms over `ℤ[ω]` -/

theorem a046160_round (a n : ℤ) (hn : 0 < n) : ∃ s : ℤ, -n ≤ a + 2 * n * s ∧ a + 2 * n * s ≤ n := by
  refine ⟨-((a + n) / (2 * n)), ?_⟩
  have h1 := Int.emod_add_mul_ediv (a + n) (2 * n)
  have h2 := Int.emod_nonneg (a + n) (by omega : (2 * n) ≠ 0)
  have h3 := Int.emod_lt_of_pos (a + n) (by omega : 0 < 2 * n)
  constructor <;> linarith

theorem a046160_near (n x y : ℤ) (hn : 0 < n) :
    ∃ s r : ℤ, 16 * a046160_N (x + n * s) (y + n * r) ≤ 7 * n ^ 2 := by
  obtain ⟨r, hr1, hr2⟩ := a046160_round (2 * y) n hn
  obtain ⟨s, hs1, hs2⟩ := a046160_round (2 * x - (y + n * r)) n hn
  refine ⟨s, r, ?_⟩
  have e : 16 * a046160_N (x + n * s) (y + n * r) =
      4 * (2 * x - (y + n * r) + 2 * n * s) ^ 2 + 3 * (2 * y + 2 * n * r) ^ 2 := by
    unfold a046160_N
    ring
  rw [e]
  nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs2),
    mul_nonneg (sub_nonneg.2 hr1) (sub_nonneg.2 hr2)]

/-- `M` has determinant `1`, its first column has norm `n` and `conj α * γ + conj β * δ = x + y ω`. -/
def a046160_Good (n x y : ℤ) (a1 a2 b1 b2 c1 c2 d1 d2 : ℤ) : Prop :=
  (a046160_dre a1 a2 b1 b2 c1 c2 d1 d2) = 1 ∧ (a046160_dim a1 a2 b1 b2 c1 c2 d1 d2) = 0 ∧ (a046160_N a1 a2) + (a046160_N b1 b2) = n ∧ (a046160_zre a1 a2 b1 b2 c1 c2 d1 d2) = x ∧ (a046160_zim a1 a2 b1 b2 c1 c2 d1 d2) = y

theorem a046160_herm_step (n m x y : ℤ) (hn : 1 ≤ n) (hm : 2 ≤ m) (hnm : n ≤ m)
    (h : n * m = a046160_N x y + 1)
    (IH : ∀ m' x' y' : ℤ, 1 ≤ m' → m' < m → n * m' = a046160_N x' y' + 1 →
      ∃ a1 a2 b1 b2 c1 c2 d1 d2 : ℤ, a046160_Good n x' y' a1 a2 b1 b2 c1 c2 d1 d2) :
    ∃ a1 a2 b1 b2 c1 c2 d1 d2 : ℤ, a046160_Good n x y a1 a2 b1 b2 c1 c2 d1 d2 := by
  obtain ⟨s, r, hsr⟩ := a046160_near n x y (by omega)
  have hm' : n * (m + s * (2 * x - y) + r * (2 * y - x) + n * (s ^ 2 - s * r + r ^ 2)) =
      a046160_N (x + n * s) (y + n * r) + 1 := by
    unfold a046160_N at h ⊢
    linear_combination h
  have hN := a046160_N_nonneg (x + n * s) (y + n * r)
  have hpos : 1 ≤ m + s * (2 * x - y) + r * (2 * y - x) + n * (s ^ 2 - s * r + r ^ 2) := by
    by_contra hc
    have : n * (m + s * (2 * x - y) + r * (2 * y - x) + n * (s ^ 2 - s * r + r ^ 2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    linarith
  have hlt : m + s * (2 * x - y) + r * (2 * y - x) + n * (s ^ 2 - s * r + r ^ 2) < m := by
    by_contra hc
    have h1 : n * m ≤ n * (m + s * (2 * x - y) + r * (2 * y - x) + n * (s ^ 2 - s * r + r ^ 2)) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h2 : n * n ≤ n * m := mul_le_mul_of_nonneg_left hnm (by omega)
    nlinarith
  obtain ⟨a1, a2, b1, b2, c1, c2, d1, d2, g1, g2, g3, g4, g5⟩ := IH _ _ _ hpos hlt hm'
  refine ⟨a1, a2, b1, b2, c1 - (s * a1 - r * a2), c2 - (s * a2 + r * a1 - r * a2),
    d1 - (s * b1 - r * b2), d2 - (s * b2 + r * b1 - r * b2), ?_, ?_, g3, ?_, ?_⟩
  · unfold a046160_dre at g1 ⊢
    linear_combination g1
  · unfold a046160_dim at g2 ⊢
    linear_combination g2
  · unfold a046160_zre at g4 ⊢
    unfold a046160_N at g3
    linear_combination g4 - s * g3
  · unfold a046160_zim at g5 ⊢
    unfold a046160_N at g3
    linear_combination g5 - r * g3

theorem a046160_herm : ∀ (k : ℕ) (n m x y : ℤ), n + m ≤ k → 1 ≤ n → 1 ≤ m →
    n * m = a046160_N x y + 1 → ∃ a1 a2 b1 b2 c1 c2 d1 d2 : ℤ, a046160_Good n x y a1 a2 b1 b2 c1 c2 d1 d2 := by
  intro k
  induction k with
  | zero =>
    intro n m x y hk hn hm _
    omega
  | succ k ih =>
    intro n m x y hk hn hm h
    by_cases h11 : n = 1 ∧ m = 1
    · obtain ⟨rfl, rfl⟩ := h11
      have hN : x ^ 2 - x * y + y ^ 2 = 0 := by
        unfold a046160_N at h
        linarith
      have hx : x = 0 := by nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]
      subst hx
      have hy : y = 0 := by nlinarith
      subst hy
      exact ⟨1, 0, 0, 0, 0, 0, 1, 0, by
        norm_num [a046160_Good, a046160_dre, a046160_dim, a046160_N, a046160_zre, a046160_zim]⟩
    · by_cases hnm : n ≤ m
      · exact a046160_herm_step n m x y hn (by omega) hnm h
          (fun m' x' y' h1 h2 h3 => ih n m' x' y' (by omega) hn h1 h3)
      · have h' : m * n = a046160_N (y - x) y + 1 := by
          unfold a046160_N at h ⊢
          linear_combination h
        obtain ⟨a1, a2, b1, b2, c1, c2, d1, d2, g1, g2, g3, g4, g5⟩ :=
          a046160_herm_step m n (y - x) y hm (by omega) (by omega) h'
            (fun n' x' y' h1 h2 h3 => ih m n' x' y' (by omega) hm h1 h3)
        have lag := a046160_lagrange a1 a2 b1 b2 c1 c2 d1 d2
        rw [g3, g4, g5, g1, g2] at lag
        have e : m * ((a046160_N c1 c2) + (a046160_N d1 d2)) = m * n := by
          rw [lag]
          unfold a046160_N at h ⊢
          linear_combination (-1 : ℤ) * h
        refine ⟨c1, c2, d1, d2, -a1, -a2, -b1, -b2, ?_, ?_, mul_left_cancel₀ (by omega) e, ?_, ?_⟩
        · unfold a046160_dre at g1 ⊢
          linear_combination g1
        · unfold a046160_dim at g2 ⊢
          linear_combination g2
        · simp only [a046160_zre, a046160_zim] at g4 g5 ⊢
          linear_combination g5 - g4
        · unfold a046160_zim at g5 ⊢
          linear_combination g5

theorem a046160_build (n x y : ℤ) (hn : 1 ≤ n) (hd : n ∣ a046160_N x y + 1) :
    ∃ a1 a2 b1 b2 c1 c2 d1 d2 : ℤ, a046160_Good n x y a1 a2 b1 b2 c1 c2 d1 d2 := by
  obtain ⟨m, hm⟩ := hd
  have hN := a046160_N_nonneg x y
  have hm1 : 1 ≤ m := by
    by_contra hc
    have : n * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    linarith
  exact a046160_herm _ n m x y (Int.self_le_toNat _) hn hm1 (by linarith)

/-! ## Spheres on the equator: the mirror symmetry -/

def a046160_l1 (a1 a2 b1 b2 c1 c2 d1 d2 : ℤ) : ℤ := a046160_mr d1 d2 (b1 - b2) (-b2) - a046160_mr c1 c2 (a1 - a2) (-a2)
def a046160_l2 (a1 a2 b1 b2 c1 c2 d1 d2 : ℤ) : ℤ := a046160_mi d1 d2 (b1 - b2) (-b2) - a046160_mi c1 c2 (a1 - a2) (-a2)
def a046160_m1 (a1 a2 b1 b2 c1 c2 d1 d2 : ℤ) : ℤ := a046160_mr a1 a2 (c1 - c2) (-c2) - a046160_mr b1 b2 (d1 - d2) (-d2)
def a046160_m2 (a1 a2 b1 b2 c1 c2 d1 d2 : ℤ) : ℤ := a046160_mi a1 a2 (c1 - c2) (-c2) - a046160_mi b1 b2 (d1 - d2) (-d2)
def a046160_t (_a1 _a2 _b1 _b2 c1 c2 d1 d2 : ℤ) : ℤ := a046160_N d1 d2 - a046160_N c1 c2
def a046160_u (a1 a2 b1 b2 c1 c2 d1 d2 : ℤ) : ℤ :=
  a046160_mr ((a046160_l1 a1 a2 b1 b2 c1 c2 d1 d2) - (a046160_l2 a1 a2 b1 b2 c1 c2 d1 d2)) (-(a046160_l2 a1 a2 b1 b2 c1 c2 d1 d2)) (a046160_m1 a1 a2 b1 b2 c1 c2 d1 d2) (a046160_m2 a1 a2 b1 b2 c1 c2 d1 d2)
def a046160_v (a1 a2 b1 b2 c1 c2 d1 d2 : ℤ) : ℤ :=
  a046160_mi ((a046160_l1 a1 a2 b1 b2 c1 c2 d1 d2) - (a046160_l2 a1 a2 b1 b2 c1 c2 d1 d2)) (-(a046160_l2 a1 a2 b1 b2 c1 c2 d1 d2)) (a046160_m1 a1 a2 b1 b2 c1 c2 d1 d2) (a046160_m2 a1 a2 b1 b2 c1 c2 d1 d2)

theorem a046160_mirror_id1 (a1 a2 b1 b2 c1 c2 d1 d2 : ℤ) :
    ((a046160_zre a1 a2 b1 b2 c1 c2 d1 d2) - (a046160_zim a1 a2 b1 b2 c1 c2 d1 d2)) - ((a046160_u a1 a2 b1 b2 c1 c2 d1 d2) * (a046160_zre a1 a2 b1 b2 c1 c2 d1 d2) - (a046160_v a1 a2 b1 b2 c1 c2 d1 d2) * (a046160_zim a1 a2 b1 b2 c1 c2 d1 d2)) - ((a046160_N a1 a2) + (a046160_N b1 b2)) * (((a046160_l1 a1 a2 b1 b2 c1 c2 d1 d2) - (a046160_l2 a1 a2 b1 b2 c1 c2 d1 d2)) * (a046160_t a1 a2 b1 b2 c1 c2 d1 d2)) =
      (1 - (a046160_N (a046160_dre a1 a2 b1 b2 c1 c2 d1 d2) (a046160_dim a1 a2 b1 b2 c1 c2 d1 d2))) * ((a046160_zre a1 a2 b1 b2 c1 c2 d1 d2) - (a046160_zim a1 a2 b1 b2 c1 c2 d1 d2)) + ((a046160_N a1 a2) - (a046160_N b1 b2)) * (((a046160_zre a1 a2 b1 b2 c1 c2 d1 d2) - (a046160_zim a1 a2 b1 b2 c1 c2 d1 d2)) * (a046160_t a1 a2 b1 b2 c1 c2 d1 d2) + ((a046160_N c1 c2) + (a046160_N d1 d2)) * (a046160_m1 a1 a2 b1 b2 c1 c2 d1 d2)) := by
  simp only [a046160_N, a046160_dre, a046160_dim, a046160_zre, a046160_zim, a046160_l1, a046160_l2, a046160_m1, a046160_m2, a046160_t, a046160_u, a046160_v, a046160_mr, a046160_mi]
  ring

theorem a046160_mirror_id2 (a1 a2 b1 b2 c1 c2 d1 d2 : ℤ) :
    -(a046160_zim a1 a2 b1 b2 c1 c2 d1 d2) - ((a046160_u a1 a2 b1 b2 c1 c2 d1 d2) * (a046160_zim a1 a2 b1 b2 c1 c2 d1 d2) + (a046160_v a1 a2 b1 b2 c1 c2 d1 d2) * (a046160_zre a1 a2 b1 b2 c1 c2 d1 d2) - (a046160_v a1 a2 b1 b2 c1 c2 d1 d2) * (a046160_zim a1 a2 b1 b2 c1 c2 d1 d2)) - ((a046160_N a1 a2) + (a046160_N b1 b2)) * (-(a046160_l2 a1 a2 b1 b2 c1 c2 d1 d2) * (a046160_t a1 a2 b1 b2 c1 c2 d1 d2)) =
      (1 - (a046160_N (a046160_dre a1 a2 b1 b2 c1 c2 d1 d2) (a046160_dim a1 a2 b1 b2 c1 c2 d1 d2))) * -(a046160_zim a1 a2 b1 b2 c1 c2 d1 d2) + ((a046160_N a1 a2) - (a046160_N b1 b2)) * (-(a046160_zim a1 a2 b1 b2 c1 c2 d1 d2) * (a046160_t a1 a2 b1 b2 c1 c2 d1 d2) + ((a046160_N c1 c2) + (a046160_N d1 d2)) * (a046160_m2 a1 a2 b1 b2 c1 c2 d1 d2)) := by
  simp only [a046160_N, a046160_dre, a046160_dim, a046160_zre, a046160_zim, a046160_l1, a046160_l2, a046160_m1, a046160_m2, a046160_t, a046160_u, a046160_v, a046160_mr, a046160_mi]
  ring

theorem a046160_mirror_id3 (a1 a2 b1 b2 c1 c2 d1 d2 : ℤ) :
    a046160_N (a046160_u a1 a2 b1 b2 c1 c2 d1 d2) (a046160_v a1 a2 b1 b2 c1 c2 d1 d2) = ((a046160_t a1 a2 b1 b2 c1 c2 d1 d2) * ((a046160_N a1 a2) - (a046160_N b1 b2)) - (a046160_N (a046160_dre a1 a2 b1 b2 c1 c2 d1 d2) (a046160_dim a1 a2 b1 b2 c1 c2 d1 d2))) ^ 2 := by
  simp only [a046160_N, a046160_dre, a046160_dim, a046160_l1, a046160_l2, a046160_m1, a046160_m2, a046160_t, a046160_u, a046160_v, a046160_mr, a046160_mi]
  ring

/-- If the first column has `N α = N β` (the sphere lies on the equator), then
`conj z ≡ ζ z (mod n)` for a unit `ζ`. -/
theorem a046160_mirror (a1 a2 b1 b2 c1 c2 d1 d2 : ℤ) (g1 : (a046160_dre a1 a2 b1 b2 c1 c2 d1 d2) = 1) (g2 : (a046160_dim a1 a2 b1 b2 c1 c2 d1 d2) = 0) (hbal : (a046160_N a1 a2) = (a046160_N b1 b2)) :
    ∃ u v : ℤ, a046160_N u v = 1 ∧
      ((a046160_N a1 a2) + (a046160_N b1 b2)) ∣ ((a046160_zre a1 a2 b1 b2 c1 c2 d1 d2) - (a046160_zim a1 a2 b1 b2 c1 c2 d1 d2)) - (u * (a046160_zre a1 a2 b1 b2 c1 c2 d1 d2) - v * (a046160_zim a1 a2 b1 b2 c1 c2 d1 d2)) ∧
      ((a046160_N a1 a2) + (a046160_N b1 b2)) ∣ -(a046160_zim a1 a2 b1 b2 c1 c2 d1 d2) - (u * (a046160_zim a1 a2 b1 b2 c1 c2 d1 d2) + v * (a046160_zre a1 a2 b1 b2 c1 c2 d1 d2) - v * (a046160_zim a1 a2 b1 b2 c1 c2 d1 d2)) := by
  have hND : (a046160_N (a046160_dre a1 a2 b1 b2 c1 c2 d1 d2) (a046160_dim a1 a2 b1 b2 c1 c2 d1 d2)) = 1 := by
    rw [g1, g2]
    norm_num [a046160_N]
  refine ⟨(a046160_u a1 a2 b1 b2 c1 c2 d1 d2), (a046160_v a1 a2 b1 b2 c1 c2 d1 d2), ?_, ⟨((a046160_l1 a1 a2 b1 b2 c1 c2 d1 d2) - (a046160_l2 a1 a2 b1 b2 c1 c2 d1 d2)) * (a046160_t a1 a2 b1 b2 c1 c2 d1 d2), ?_⟩, ⟨-(a046160_l2 a1 a2 b1 b2 c1 c2 d1 d2) * (a046160_t a1 a2 b1 b2 c1 c2 d1 d2), ?_⟩⟩
  · rw [a046160_mirror_id3, hND, hbal]
    ring
  · linear_combination a046160_mirror_id1 a1 a2 b1 b2 c1 c2 d1 d2 - ((a046160_zre a1 a2 b1 b2 c1 c2 d1 d2) - (a046160_zim a1 a2 b1 b2 c1 c2 d1 d2)) * hND +
      (((a046160_zre a1 a2 b1 b2 c1 c2 d1 d2) - (a046160_zim a1 a2 b1 b2 c1 c2 d1 d2)) * (a046160_t a1 a2 b1 b2 c1 c2 d1 d2) + ((a046160_N c1 c2) + (a046160_N d1 d2)) * (a046160_m1 a1 a2 b1 b2 c1 c2 d1 d2)) * hbal
  · linear_combination a046160_mirror_id2 a1 a2 b1 b2 c1 c2 d1 d2 - (-(a046160_zim a1 a2 b1 b2 c1 c2 d1 d2)) * hND +
      (-(a046160_zim a1 a2 b1 b2 c1 c2 d1 d2) * (a046160_t a1 a2 b1 b2 c1 c2 d1 d2) + ((a046160_N c1 c2) + (a046160_N d1 d2)) * (a046160_m2 a1 a2 b1 b2 c1 c2 d1 d2)) * hbal

theorem a046160_offplane (a1 a2 b1 b2 c1 c2 d1 d2 : ℤ) (g1 : (a046160_dre a1 a2 b1 b2 c1 c2 d1 d2) = 1) (g2 : (a046160_dim a1 a2 b1 b2 c1 c2 d1 d2) = 0) (hne : (a046160_N a1 a2) ≠ (a046160_N b1 b2)) :
    ∃ (w : List (Fin 5)) (j : Fin 5), columnAfter bends w j = (a046160_N a1 a2) + (a046160_N b1 b2) + 1 ∧
      columnAfter weightedHeights w j ≠ 0 := by
  obtain ⟨w, σ, -, hw⟩ := a046160_descent2 _ _ _ (a046160_cM_valid a1 a2 b1 b2 c1 c2 d1 d2 g1 g2) (Int.self_le_toNat _)
  refine ⟨w, σ 1, ?_, ?_⟩
  · rw [(hw 1).1]
    simp [a046160_cM]
  · rw [(hw 1).2]
    simp only [a046160_hM]
    intro h
    exact hne (by simpa [sub_eq_zero] using h)

theorem a046160_bend_residue (w : List (Fin 5)) (a : Fin 5) :
    columnAfter bends w a % 3 = 0 ∨ columnAfter bends w a % 3 = 2 := by
  obtain ⟨n, path⟩ := a046160_accessible a w.reverse
  have hm := (a046160_pair_gain a path).1
  simp only [a046160_pair_after, List.reverse_reverse] at hm
  rw [hm]
  fin_cases a <;> decide

/-! ## Bends `b ≡ 2 (mod 3)`: every representation is off the equator -/

theorem a046160_case2 (b : ℤ) (hb : 3 < b) (h2 : b % 3 = 2) :
    ∃ (w : List (Fin 5)) (j : Fin 5), columnAfter bends w j = b ∧
      columnAfter weightedHeights w j ≠ 0 := by
  obtain ⟨x, y, hxy⟩ := a046160_lemmaA (b - 1).toNat (by omega)
  rw [Int.toNat_of_nonneg (by omega)] at hxy
  obtain ⟨a1, a2, b1, b2, c1, c2, d1, d2, g1, g2, g3, -, -⟩ :=
    a046160_build (b - 1) x y (by omega) (by unfold a046160_N; exact hxy)
  have hne : a046160_N a1 a2 ≠ a046160_N b1 b2 := by
    intro heq
    have r := a046160_N_mod3 b1 b2
    rw [heq] at g3
    omega
  obtain ⟨w, j, hw1, hw2⟩ := a046160_offplane a1 a2 b1 b2 c1 c2 d1 d2 g1 g2 hne
  exact ⟨w, j, by rw [hw1, g3]; ring, hw2⟩

/-! ## Bends `b ≡ 3 (mod 12)`: choose `z` modulo `2` to break the mirror symmetry -/

theorem a046160_attempt (q x0 y0 e1 e2 : ℤ) (hq : 1 ≤ q) (hodd : q % 2 = 1)
    (h0 : q ∣ a046160_N x0 y0 + 1) (he : a046160_N e1 e2 = 1) :
    (∃ (w : List (Fin 5)) (j : Fin 5), columnAfter bends w j = 2 * q + 1 ∧
      columnAfter weightedHeights w j ≠ 0) ∨
    (∃ u v : ℤ, a046160_N u v = 1 ∧
      2 * q ∣ ((x0 + q * (e1 - x0)) - (y0 + q * (e2 - y0))) -
        (u * (x0 + q * (e1 - x0)) - v * (y0 + q * (e2 - y0))) ∧
      2 * q ∣ -(y0 + q * (e2 - y0)) -
        (u * (y0 + q * (e2 - y0)) + v * (x0 + q * (e1 - x0)) - v * (y0 + q * (e2 - y0)))) := by
  have hdq := a046160_shift q x0 y0 (e1 - x0) (e2 - y0) (by unfold a046160_N at h0; exact h0)
  obtain ⟨r, hr⟩ : ∃ r, q = 2 * r + 1 := ⟨q / 2, by omega⟩
  have hX : x0 + q * (e1 - x0) = e1 + 2 * (r * (e1 - x0)) := by rw [hr]; ring
  have hY : y0 + q * (e2 - y0) = e2 + 2 * (r * (e2 - y0)) := by rw [hr]; ring
  have hd2 := a046160_shift 2 e1 e2 (r * (e1 - x0)) (r * (e2 - y0))
    ⟨1, by unfold a046160_N at he; linarith⟩
  rw [← hX, ← hY] at hd2
  have hcop : IsCoprime (2 : ℤ) q := (Int.prime_two.coprime_iff_not_dvd).2 (by omega)
  have hd := IsCoprime.mul_dvd hcop hd2 hdq
  obtain ⟨a1, a2, b1, b2, c1, c2, d1, d2, g1, g2, g3, g4, g5⟩ :=
    a046160_build (2 * q) (x0 + q * (e1 - x0)) (y0 + q * (e2 - y0)) (by omega)
      (by unfold a046160_N; exact hd)
  by_cases hbal : a046160_N a1 a2 = a046160_N b1 b2
  · right
    obtain ⟨u, v, hN, d1', d2'⟩ := a046160_mirror a1 a2 b1 b2 c1 c2 d1 d2 g1 g2 hbal
    rw [g3, g4, g5] at d1' d2'
    exact ⟨u, v, hN, d1', d2'⟩
  · left
    obtain ⟨w, j, hw1, hw2⟩ := a046160_offplane a1 a2 b1 b2 c1 c2 d1 d2 g1 g2 hbal
    exact ⟨w, j, by rw [hw1, g3], hw2⟩

theorem a046160_unit_bound (u v : ℤ) (hN : a046160_N u v = 1) :
    -1 ≤ u ∧ u ≤ 1 ∧ -1 ≤ v ∧ v ≤ 1 := by
  unfold a046160_N at hN
  have hu : 3 * (u * u) ≤ 4 := by nlinarith [sq_nonneg (2 * v - u)]
  have hv : 3 * (v * v) ≤ 4 := by nlinarith [sq_nonneg (2 * u - v)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem a046160_zeta_par (u v X Y : ℤ) (hN : a046160_N u v = 1)
    (h1 : 2 ∣ (X - Y) - (u * X - v * Y)) (h2 : 2 ∣ -Y - (u * Y + v * X - v * Y)) :
    (X % 2 = 1 → Y % 2 = 0 → (u = 1 ∨ u = -1) ∧ v = 0) ∧
    (X % 2 = 0 → Y % 2 = 1 → u = 0 ∧ (v = 1 ∨ v = -1)) := by
  obtain ⟨hu1, hu2, hv1, hv2⟩ := a046160_unit_bound u v hN
  interval_cases u <;> interval_cases v <;> norm_num [a046160_N] at hN <;> omega

theorem a046160_conjdiv (q x y X Y u v : ℤ) (hX : q ∣ X - x) (hY : q ∣ Y - y)
    (h : q ∣ (X - Y) - (u * X - v * Y)) : q ∣ (x - y) - (u * x - v * y) := by
  have e : (x - y) - (u * x - v * y) =
      ((X - Y) - (u * X - v * Y)) - (1 - u) * (X - x) + (1 - v) * (Y - y) := by ring
  rw [e]
  exact dvd_add (dvd_sub h (dvd_mul_of_dvd_right hX _)) (dvd_mul_of_dvd_right hY _)

theorem a046160_dvd_lin (q a b c : ℤ) (ha : q ∣ a) (hb : q ∣ b) (m n : ℤ)
    (e : m * a + n * b = c) : q ∣ c := by
  rw [← e]
  exact dvd_add (dvd_mul_of_dvd_right ha m) (dvd_mul_of_dvd_right hb n)

theorem a046160_final (q x0 y0 u1 v2 : ℤ) (hq : 2 ≤ q) (hq3 : ¬ (3 : ℤ) ∣ q)
    (h0 : q ∣ a046160_N x0 y0 + 1) (hu1 : u1 = 1 ∨ u1 = -1) (hv2 : v2 = 1 ∨ v2 = -1)
    (h1 : q ∣ (x0 - y0) - (u1 * x0 - 0 * y0)) (h2 : q ∣ (x0 - y0) - (0 * x0 - v2 * y0)) :
    False := by
  have key : q ∣ x0 ∧ q ∣ y0 := by
    rcases hu1 with rfl | rfl <;> rcases hv2 with rfl | rfl
    · have hy := a046160_dvd_lin q _ _ y0 h1 h1 (-1) 0 (by ring)
      exact ⟨a046160_dvd_lin q _ _ x0 h2 h2 1 0 (by ring), hy⟩
    · have hy := a046160_dvd_lin q _ _ y0 h1 h1 (-1) 0 (by ring)
      exact ⟨a046160_dvd_lin q _ _ x0 h2 hy 1 2 (by ring), hy⟩
    · have hx := a046160_dvd_lin q _ _ x0 h2 h2 1 0 (by ring)
      exact ⟨hx, a046160_dvd_lin q _ _ y0 hx h1 2 (-1) (by ring)⟩
    · have h3 := a046160_dvd_lin q _ _ (x0 * 3) h1 h2 2 (-1) (by ring)
      have hcop : IsCoprime q 3 := ((Int.prime_three.coprime_iff_not_dvd).2 hq3).symm
      have hx := hcop.dvd_of_dvd_mul_right h3
      exact ⟨hx, a046160_dvd_lin q _ _ y0 hx h1 2 (-1) (by ring)⟩
  obtain ⟨hx, hy⟩ := key
  have hN : q ∣ a046160_N x0 y0 :=
    a046160_dvd_lin q _ _ _ hx hy (x0 - y0) y0 (by unfold a046160_N; ring)
  have h1' : q ∣ 1 := a046160_dvd_lin q _ _ 1 h0 hN 1 (-1) (by ring)
  have := Int.le_of_dvd one_pos h1'
  omega

theorem a046160_case3 (b : ℤ) (hb : 3 < b) (h4 : b % 4 = 3) (h0 : b % 3 = 0) :
    ∃ (w : List (Fin 5)) (j : Fin 5), columnAfter bends w j = b ∧
      columnAfter weightedHeights w j ≠ 0 := by
  obtain ⟨q, rfl⟩ : ∃ q, b = 2 * q + 1 := ⟨(b - 1) / 2, by omega⟩
  have hq2 : q % 2 = 1 := by omega
  obtain ⟨x0, y0, hxy⟩ := a046160_lemmaA q.toNat (by omega)
  rw [Int.toNat_of_nonneg (by omega)] at hxy
  have hq0 : q ∣ a046160_N x0 y0 + 1 := by unfold a046160_N; exact hxy
  rcases a046160_attempt q x0 y0 1 0 (by omega) hq2 hq0 (by norm_num [a046160_N]) with
    hA | ⟨u1, v1, hN1, d1, d1'⟩
  · exact hA
  rcases a046160_attempt q x0 y0 0 1 (by omega) hq2 hq0 (by norm_num [a046160_N]) with
    hB | ⟨u2, v2, hN2, d2, d2'⟩
  · exact hB
  exfalso
  obtain ⟨r, hr⟩ : ∃ r, q = 2 * r + 1 := ⟨q / 2, by omega⟩
  have pX1 : (x0 + q * (1 - x0)) % 2 = 1 := by
    have e : x0 + q * (1 - x0) = 1 + 2 * (r * (1 - x0)) := by rw [hr]; ring
    rw [e]; omega
  have pY1 : (y0 + q * (0 - y0)) % 2 = 0 := by
    have e : y0 + q * (0 - y0) = 2 * (r * (0 - y0)) := by rw [hr]; ring
    rw [e]; omega
  have pX2 : (x0 + q * (0 - x0)) % 2 = 0 := by
    have e : x0 + q * (0 - x0) = 2 * (r * (0 - x0)) := by rw [hr]; ring
    rw [e]; omega
  have pY2 : (y0 + q * (1 - y0)) % 2 = 1 := by
    have e : y0 + q * (1 - y0) = 1 + 2 * (r * (1 - y0)) := by rw [hr]; ring
    rw [e]; omega
  have two : (2 : ℤ) ∣ 2 * q := dvd_mul_right 2 q
  have qq : q ∣ 2 * q := dvd_mul_left q 2
  obtain ⟨hu1, hv1⟩ := (a046160_zeta_par u1 v1 _ _ hN1 (two.trans d1) (two.trans d1')).1 pX1 pY1
  obtain ⟨hu2, hv2⟩ := (a046160_zeta_par u2 v2 _ _ hN2 (two.trans d2) (two.trans d2')).2 pX2 pY2
  subst hv1 hu2
  have m1 := a046160_conjdiv q x0 y0 _ _ u1 0 ⟨1 - x0, by ring⟩ ⟨0 - y0, by ring⟩ (qq.trans d1)
  have m2 := a046160_conjdiv q x0 y0 _ _ 0 v2 ⟨0 - x0, by ring⟩ ⟨1 - y0, by ring⟩ (qq.trans d2)
  exact a046160_final q x0 y0 u1 v2 (by omega) (by omega) hq0 hu1 hv2 m1 m2

theorem OMA.solution : OMA.R_oeis_a046160_R1.H2 := by
  intro w i _ hb3 hb4
  have hres := a046160_bend_residue w i
  generalize columnAfter bends w i = b at hb3 hb4 hres ⊢
  suffices hs : ∃ (w' : List (Fin 5)) (j : Fin 5), columnAfter bends w' j = b ∧
      columnAfter weightedHeights w' j ≠ 0 by
    obtain ⟨w', j, h1, h2⟩ := hs
    obtain ⟨v, hv1, hv2⟩ := a046160_short_word w' j
    refine ⟨v, j, ?_, ?_, ?_⟩
    · rw [h1] at hv1
      exact hv1
    · rw [hv2, h1]
    · rw [hv2]
      exact h2
  rcases hres with h0 | h2
  · exact a046160_case3 b hb3 hb4 h0
  · exact a046160_case2 b hb3 h2
