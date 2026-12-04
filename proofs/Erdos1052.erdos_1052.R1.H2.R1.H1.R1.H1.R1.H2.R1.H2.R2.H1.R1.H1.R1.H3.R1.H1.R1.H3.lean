import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1

-- Credit: @maxkrut

/-!
The frontier checker is adapted from AlfredMelson's PR 65066, which builds on
aroth01's frontier method in PR 42246 and the prime graph of PR 1834.
The three initial support profiles and saturated ternary budget follow the
earlier desk computations by defvs and drdedge. For this branch the even
exponent is divisible by 2^20, so an unused binary prime must be 1 modulo 2^21.
The certificate below checks one of the profiles in the reduction from PR #79909.
-/

namespace OMA.Thirteen773Frontier

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

/-- The cap on successor factors of three, the base primes that can still divide a successor,
and a finite test refuting impossible states. -/
class Cfg where
  cap : ℕ
  keep : ℕ → Bool
  reject : List ℕ → ℕ → Bool

def uniformCfg : Cfg where
  cap := 13
  keep := fun q => q != 398581
  reject := fun X S => S % (3^13) == 0 &&
    !(X.any fun q => q % 3 == 2 && q % 2097152 == 1 && X.all (fun x => (x+1)%q != 0))

variable [F : Cfg]

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list that are at most `N`. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

/-- `powMod v f b e` is `b ^ e % v` when `e < 256 ^ f` (eight bits of the exponent at a time, so that the kernel
does the arithmetic on numerals). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

/-- A certificate that the number `v` is not prime: a small proper factor, or the failure of Fermat's test to the
base 2 or 3. -/
def comp (v : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
    (Nat.blt v (2 ^ 64) &&
      (powMod v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && powMod v 8 3 (v - 1) != 1 % v)))

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => F.keep c && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if F.keep y && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- Seven fixed factors of three leave at most six further factors when the total cap is thirteen. -/
def scanCap (S : ℕ) : ℕ :=
  if F.cap = 13 ∧ S % 2187 = 0 then 6 else F.cap

theorem le_scanCap {S j : ℕ} (h : ¬ 3^(F.cap+1) ∣ 3^j*S) : j ≤ scanCap S := by
  by_cases ht : F.cap = 13 ∧ S % 2187 = 0
  · rw [scanCap, if_pos ht]
    have hcap := ht.1
    have hpaid : (3 : ℕ)^7 ∣ S := Nat.dvd_of_mod_eq_zero ht.2
    by_contra hj
    have ha : (3 : ℕ)^7 ∣ 3^j := pow_dvd_pow 3 (by omega)
    rw [hcap] at h
    have hd : (3 : ℕ)^7 * 3^7 ∣ 3^j*S := Nat.mul_dvd_mul ha hpaid
    rw [show (3 : ℕ)^(13+1) = 3^7 * 3^7 by decide] at h
    exact h hd
  · rw [scanCap, if_neg ht]
    by_contra hj
    exact h ((pow_dvd_pow 3 (Nat.succ_le_of_lt (Nat.lt_of_not_ge hj))).trans (dvd_mul_right _ _))

/-- The candidates of the window `[N, 2 * N - 1)`: for `3 ^ j` allowed by the ledger and `d` a product of
distinct open members of `X` with `3 ^ j * d ≤ N`, the only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)`. -/
def candsA (O : List ℕ) (S N : ℕ) : List ℕ :=
  (((List.range (scanCap S + 1)).filter (fun j => (3 ^ j * S) % 3 ^ (F.cap + 1) != 0)).flatMap (fun j =>
    (subProdsLe (N / 3 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
def cands (X : List ℕ) (N : ℕ) : List ℕ := candsA (opens X) (succProd X) N

/-- Membership in a list, as a computation on numerals. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

/-- A candidate that needs no attention: zero, certainly not prime, known, or excluded. -/
def dead (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || comp v || memB v X || memB v Y

/-- The least member of a list, if any. -/
def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (min v u)

/-- The least member of `l` that is not dead, with the members of `l` above it (the candidates are looked at in
increasing order, so that the expensive test `comp` is run on few of them). -/
def firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ => none
  | f + 1, l => match minOpt l with
    | none => none
    | some v => if dead X Y v then firstLive X Y f (l.filter (fun u => u != v))
      else some (v, l.filter (fun u => u != v))

/-- The weight of `X` alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 1594323 * Pi) (1594324 * S)

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def remaining (M S : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if (3^(k+1)*S) % M == 0 then remaining M S k else k+1

theorem le_remaining {M S j k : ℕ} (hj : j ≤ k) (h : ¬ M ∣ 3^j*S) :
    j ≤ remaining M S k := by
  induction k with
  | zero => simpa [remaining] using hj
  | succ k ih =>
    unfold remaining
    split
    next hval =>
      have ne : j ≠ k + 1 := by
        rintro rfl
        exact h (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hval))
      exact ih (by omega)
    next => exact hj

def ledgerLeftA (S : ℕ) : ℕ := remaining (3^(F.cap+1)) S (scanCap S)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOkA (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 512 + 1) * 1594324 * S * (N + 1) ^ (O.length + ledgerLeftA S + 1))
      (2 * 2 ^ 512 * 1594323 * Pi * (N - 1) ^ (O.length + ledgerLeftA S) * (N - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool := lowOkA (opens X) (succProd X) X.prod N

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 1594324 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 1594323 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  keep : ∀ c p : ℕ, p ∈ P → c ∣ p + 1 → F.keep c = true
  seed : ∀ X : List ℕ, (∀ x ∈ X, x ∈ P) → X.Nodup → F.reject X (succProd X) = false
  led : ¬ 3 ^ (F.cap + 1) ∣ ∏ p ∈ P, (p + 1)
  hm : 512 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    unfold powMod
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem not_comp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : comp p = false := by
  have hfermat : ∀ b : ℕ, b.Prime → b ≠ p → b ^ (p - 1) % p = 1 % p := fun b hb hbp => by
    have hcop : Nat.Coprime b p := (Nat.coprime_primes hb hp).mpr hbp
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    exact h
  have hsm : ∀ q ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], 1 < q := by decide
  unfold comp
  rw [Bool.or_eq_false_iff]
  refine ⟨?_, ?_⟩
  · rw [List.any_eq_false]
    intro q hq hc
    rw [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    have hq1 : 1 < q := hsm q hq
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.1) with h | h <;> omega
  · rw [Bool.and_eq_false_iff]
    by_cases hlt : p < 2 ^ 64
    · right
      have hfuel : p - 1 < 256 ^ 8 := by
        norm_num at hlt ⊢
        omega
      rw [Bool.or_eq_false_iff, powMod_eq p 8 2 (p - 1) hfuel, hfermat 2 Nat.prime_two (Ne.symm hp2)]
      refine ⟨bne_self_eq_false' .., ?_⟩
      rw [Bool.and_eq_false_iff]
      by_cases h3 : 3 < p
      · right
        rw [powMod_eq p 8 3 (p - 1) hfuel, hfermat 3 Nat.prime_three (by omega)]
        exact bne_self_eq_false' ..
      · left
        by_contra hb
        rw [Bool.not_eq_false, Nat.blt_eq] at hb
        exact h3 hb
    · left
      by_contra hb
      rw [Bool.not_eq_false, Nat.blt_eq] at hb
      exact hlt hb

theorem minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold minOpt at h
    split at h <;> exact absurd h (by simp)

theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [minOpt] at h
  | v :: t, y, h => by
    unfold minOpt at h
    split at h
    · rename_i hn
      have ht := minOpt_none t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := minOpt_some t u hu
      rw [Option.some.injEq] at h
      subst h
      refine ⟨?_, fun w hw => ?_⟩
      · rcases Nat.le_total v u with hvu | huv
        · rw [Nat.min_eq_left hvu]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right huv]
          exact List.mem_cons_of_mem _ hut
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.min_le_left _ _
        · exact (Nat.min_le_right _ _).trans (hmin w hw)

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false) : dead X Y v = false ∧ v ≠ y := by
  unfold dead at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

theorem firstLive_some (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive X Y f l = some (y, r) →
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l
  | 0, _, _, _, h => by simp [firstLive] at h
  | f + 1, l, y, r, h => by
    unfold firstLive at h
    split at h
    · exact absurd h (by simp)
    · rename_i v hv
      obtain ⟨hvl, hvmin⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · obtain ⟨hy, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y f _ y r h
        have hne : ∀ w ∈ l, dead X Y w = false → (w != v) = true := fun w _ hwd => by
          rw [bne_iff_ne]
          rintro rfl
          rw [hd] at hwd
          exact absurd hwd (by simp)
        exact ⟨(List.mem_filter.mp hy).1, hyd,
          fun w hw hwd => hymin w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd,
          fun w hw hwd hwy => hrest w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd hwy,
          fun w hw => (List.mem_filter.mp (hsub w hw)).1⟩
      · rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hvl, by simpa using hd, fun w hw _ => hvmin w hw,
          fun w hw _ hwy => List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwy⟩,
          fun w hw => (List.mem_filter.mp hw).1⟩

theorem firstLive_none (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ), l.length < f → firstLive X Y f l = none →
    ∀ v ∈ l, dead X Y v = true
  | 0, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, l, hf, h => by
    unfold firstLive at h
    split at h
    · rename_i hn
      rw [minOpt_none l hn]
      intro v hv
      exact absurd hv List.not_mem_nil
    · rename_i v hv
      obtain ⟨hvl, -⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · have hlen : (l.filter (fun u => u != v)).length < l.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨v, hvl, by simp⟩
        have ih := firstLive_none X Y f _ (by omega) h
        intro w hw
        by_cases hwv : w = v
        · rw [hwv]
          exact hd
        · exact ih w (List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwv⟩)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : F.keep c = true)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h61, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => F.keep c && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (F.keep c && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ (F.cap + 1) ∣ 3 ^ a * s) : 3 ^ (F.cap + 1) ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.

theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) : p ∈ cands X N ∧ dead X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (C.keep c p hp hcp) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < 3 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hmem : d ∈ subProdsLe (N / 3 ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hled : ¬ 3 ^ (F.cap + 1) ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le (le_scanCap hled)), ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [bne_iff_ne]
    exact fun h0 => hled (Nat.dvd_of_mod_eq_zero h0)
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands X N, dead X Y v = false → N' ≤ v) :
    St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 1594323 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 1594324 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 1594323 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 1594323 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (1594324 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (1594324 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 1594324 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (1594324 / 1594323) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 1594324 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 1594323 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 512 + 1) * 1594324 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 512 * 1594323 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 512) * (1594324 / 1594323) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 512) * (1594324 / 1594323) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 512 + 1) * 1594324 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 512 * 1594323 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

set_option maxRecDepth 8192 in
theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  change (2 ^ 512 + 1) * 1594324 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
    2 * 2 ^ 512 * 1594323 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3) at hnum
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (C.keep _ q hqP (hg q).1)
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ (F.cap + 1) ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    exact le_remaining (le_scanCap hledB) hledB
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 512 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (1594324 / 1594323) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 512) * (1594324 / 1594323) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (1594324 / 1594323) ≤ (1 + 1 / (2 : ℚ) ^ 512) * (1594324 / 1594323) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (1594324 / 1594323) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 512) * (1594324 / 1594323) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 6. The search, run by the kernel.

/-- The search with fuel `f` from the state `X`, `Y`, `N`. `O`, `S`, `Pi` are the open members of `X`, the product of
the `x + 1` and the product of `X`, kept up to date; `l` holds the candidates of the window `[N, 2 * N - 1)` that
are still to be looked at. A step is a contradiction of one of the two kinds, a hole (a state proved in another
evaluation), the next window when `l` has no live member, or a split on the least live member `y` of `l`: with `y` the
closure moves to `y`, without `y` the search goes on in the same window. -/
theorem uniform_reject_false {X : List ℕ}
    (h : 3^13 ∣ succProd X →
      ∃ q ∈ X, q % 3 = 2 ∧ q % 2097152 = 1 ∧ ∀ x ∈ X, ¬q ∣ x+1) :
    uniformCfg.reject X (succProd X) = false := by
  change ((succProd X % (3^13) == 0) && !(X.any fun q =>
    q % 3 == 2 && q % 2097152 == 1 && X.all (fun x => (x+1)%q != 0))) = false
  by_cases hd : 3^13 ∣ succProd X
  · obtain ⟨q,hq,h3,h256,hc⟩ := h hd
    have ha : (X.any fun r => r % 3 == 2 && r % 2097152 == 1 && X.all (fun x => (x+1)%r != 0)) = true := by
      refine List.any_eq_true.mpr ⟨q,hq,?_⟩
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne]
      exact ⟨⟨h3,h256⟩, fun x hx hx0 => hc x hx (Nat.dvd_of_mod_eq_zero hx0)⟩
    simp [ha]
  · have hz : succProd X % (3^13) ≠ 0 := fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)
    rw [show (succProd X % (3^13) == 0) = false from beq_eq_false_iff_ne.mpr hz]
    rfl

end OMA.Thirteen773Frontier

/-! A saturated ternary ledger forces an unused binary prime. -/
namespace Thirteen773Seed

theorem dyadic_order {p k : ℕ} [Fact p.Prime] {w : ZMod p}
    (hp : p ≠ 2) (hw : w ^ (2^k) = -1) : 2^(k+1) ∣ p-1 := by
  have hp' : p.Prime := Fact.out
  have htwo : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    intro h
    exact hp ((Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hne : (-1 : ZMod p) ≠ 1 := fun h => htwo (by linear_combination -h)
  have horder : orderOf w = 2^(k+1) := orderOf_eq_prime_pow (p := 2) (n := k)
    (by rw [hw]; exact hne) (by rw [pow_succ,pow_mul,hw]; norm_num)
  have h0 : w ≠ 0 := by
    intro h; rw [h,zero_pow (pow_ne_zero k (by decide : (2:ℕ) ≠ 0))] at hw
    exact one_ne_zero (neg_eq_zero.mp hw.symm)
  rw [←horder]; exact ZMod.orderOf_dvd_card_sub_one h0

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow exists_prime_mod3 three_dvd_two_pow_add_one)

set_option maxHeartbeats 2000000 in
theorem forced {P : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2^m+1)*(1+3^13)*(∏p∈P,(p+1))=2^(m+1)*3^13*(∏p∈P,p))
    (hshape : Odd m ∨ 2^20 ∣ m)
    (hfull : 3^13 ∣ ∏p∈P,(p+1)) :
    ∃ q∈P, q%3=2 ∧ q%2097152=1 ∧ ∀ p∈P, ¬q∣p+1 := by
  have no3 : ¬3∣2^(m+1)*(∏p∈P,p) := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with ht|ht
    · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow ht)
    · obtain ⟨p,hp,ht⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp ht
      exact h3P ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp ht ▸ hp)
  have ev : m%2=0 := by
    by_contra odd
    have ht := three_dvd_two_pow_add_one (m:=m) (by omega)
    have hbad : 3^13*3 ∣ 3^13*(2^(m+1)*(∏p∈P,p)) := by
      rw [show 3^13*(2^(m+1)*(∏p∈P,p))=2^(m+1)*3^13*(∏p∈P,p) by ring, ←E]
      rw [show (2^m+1)*(1+3^13)*(∏p∈P,(p+1))= (1+3^13)*((∏p∈P,(p+1))*(2^m+1)) by ring]
      exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul hfull ht) _
    exact no3 (Nat.dvd_of_mul_dvd_mul_left (by positivity) hbad)
  obtain ⟨_,sin,_,sout,_,_,_,_⟩ := facts hP (prime_dvd_prime_pow (z:=3) (e:=13) (by norm_num)) E
  have hi : 2^20 ∣ m := by
    rcases hshape with hodd | hdiv
    · have hOdd := Nat.odd_iff.mp hodd
      omega
    · exact hdiv
  have mm : (2^m+1)%3=2 := by
    have eq : m=2*(m/2) := by omega
    rw [eq,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  obtain ⟨q,hq,hb,hmod⟩ := exists_prime_mod3 _ mm
  have hq2 : q≠2 := by
    rintro rfl
    exact (by decide : ¬2∣1) ((Nat.dvd_add_right (dvd_pow_self 2 hm.ne')).mp hb)
  have hn3 : q∉({3}:Finset ℕ) := by simpa using (show q≠3 by omega)
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨t,ht⟩ := hi
  have zz := (ZMod.natCast_eq_zero_iff (2^m+1) q).mpr hb
  push_cast at zz
  have hz : ((2:ZMod q)^t)^(2^20) = -1 := by
    rw [← pow_mul, Nat.mul_comm t (2^20), ← ht]
    exact eq_neg_of_add_eq_zero_left zz
  have dv : 2097152∣q-1 := @dyadic_order q 20 _ _ hq2 hz
  have hCongruence : Nat.ModEq 2097152 1 q :=
    (Nat.modEq_iff_dvd' (Nat.le_of_lt hq.one_lt)).mpr dv
  have hResidue : q % 2097152 = 1 := by
    change q % 2097152 = 1 % 2097152
    exact hCongruence.symm
  exact ⟨q, sin q hq hq2 hn3 hb, hmod, hResidue, sout q hq hq2 hn3 hb⟩

set_option maxHeartbeats 2000000 in
theorem state {P : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2^m+1)*(1+3^13)*(∏p∈P,(p+1))=2^(m+1)*3^13*(∏p∈P,p))
    (hshape : Odd m ∨ 2^20 ∣ m) (hcap : ¬3^14 ∣ ∏p∈P,(p+1))
    (X : List ℕ) (hX : ∀q∈X,q∈P) (hn : X.Nodup)
    (hfull : 3^13 ∣ (X.map (fun p => p+1)).prod) :
    ∃ q∈X, q%3=2 ∧ q%2097152=1 ∧ ∀ p∈X, ¬q∣p+1 := by
  have sub : X.toFinset ⊆ P := fun q h => hX q (List.mem_toFinset.mp h)
  have hpart : 3^13 ∣ ∏p∈X.toFinset,(p+1) := by
    rw [List.prod_toFinset (fun p : ℕ => p+1) hn]; exact hfull
  have htotal := hpart.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p:ℕ => p+1) sub)
  obtain ⟨q,hq,hr3,hDyadic,unused⟩ := forced hm hP h3P E hshape htotal
  have hx : q∈X := by
    by_contra hout
    have hrest : 3∣∏p∈P\X.toFinset,(p+1) := (show 3∣q+1 by omega).trans
      (Finset.dvd_prod_of_mem (fun p : ℕ => p+1)
        (Finset.mem_sdiff.mpr ⟨hq,fun h => hout (List.mem_toFinset.mp h)⟩))
    apply hcap
    rw [← Finset.prod_sdiff sub, show (3:ℕ)^14=3*3^13 by decide]
    exact Nat.mul_dvd_mul hrest hpart
  exact ⟨q,hx,hr3,hDyadic,fun p hp => unused p (hX p hp)⟩

end Thirteen773Seed


namespace OMA.Thirteen773Frontier

local instance : Cfg := uniformCfg

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

set_option maxHeartbeats 2000000 in
theorem makeContext {P : Finset ℕ} {m : ℕ} (hm : 512 ≤ m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2^m+1)*(1+3^13)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^13*(∏ p ∈ P, p))
    (parity : Odd m ∨ 2^20 ∣ m) : Ctx P m := by
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, _, S3, _, _, S6, _, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 13) Nat.prime_three) E
  have hled : ¬ 3 ^ 14 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 ^ 14 ∣ (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) := Dvd.dvd.mul_left hd _
    rw [E] at h1
    have h2 : 3 ^ 13 * 3 ∣ 3 ^ 13 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      rw [show 3 ^ 13 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p by ring]
      exact h1
    have h3 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < (3:ℕ)^13) h2
    rcases Nat.prime_three.dvd_mul.mp h3 with h4 | h4
    · exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h4)
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h4
      exact h3P (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp hpd) ▸ hp)
  have C : Ctx P m :=
    { hP := hP
      E := E
      s1 := fun c hc hc2 hcz => S1 c hc hc2 (hn3 hcz)
      s3 := fun c hc hc2 hcz => S3 c hc hc2 (hn3 hcz)
      s6 := fun c hc hc2 hcz => S6 c hc hc2 (hn3 hcz)
      keep := by
        intro c p hp hd
        change (c != 398581) = true
        apply bne_iff_ne.mpr
        rintro rfl
        exact S8 398581 (by norm_num) (by decide) (by decide) (by decide) p hp hd
      seed := fun X hX hN => uniform_reject_false (Thirteen773Seed.state (by omega) hP h3P E
        parity hled X hX hN)
      led := hled
      hm := hm }
  exact C

theorem initialState {P : Finset ℕ} {X Y : List ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (incl : ∀ p ∈ X, p ∈ P) (distinct : X.Nodup) (excl : ∀ p ∈ Y, p ∉ P) :
    St P X Y 5 := by
  refine ⟨incl, distinct, excl, ?_⟩
  intro p hp hlt
  have prime := (hP p hp).1
  have htwo := prime.two_le
  have hne2 := (hP p hp).2
  have hne3 : p ≠ 3 := by rintro rfl; exact h3P hp
  have hfour : p = 4 := by omega
  subst p
  norm_num at prime

end OMA.Thirteen773Frontier
namespace OMA.Thirteen773Frontier
section

variable [K : Cfg]

/-- In each window a child treats its prime as the least support member missing
from the prefix. The empty-window branch keeps the prefix and moves the floor. -/
def multi (holes : List (List ℕ × ℕ)) (Y : List ℕ) :
    ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | f + 1, X, N, O, S, Pi =>
    K.reject X S || upOkA Pi S || lowOkA O S Pi N ||
      holes.any (fun h => h.1 == X && h.2 == N) ||
      ((candsA O S N).all (fun q =>
        dead X Y q || lowOkA O S Pi q ||
          multi holes Y f (q :: X) (q+1) (opensCons q X O) ((q+1)*S) (q*Pi)) &&
        multi holes Y f X (2*N-1) O S Pi)

theorem multi_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (List ℕ × ℕ)) (Y : List ℕ)
    (hh : ∀ X N, (X,N) ∈ holes → St P X Y N → False) :
    ∀ f X N O S Pi, O = opens X → S = succProd X → Pi = X.prod →
      multi holes Y f X N O S Pi = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, chk, _ => by simp [multi] at chk
  | f+1, X, N, O, S, Pi, hO, hS, hPi, chk, h => by
    classical
    subst hO hS hPi
    unfold multi at chk
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at chk
    rcases chk with (((hf|hu)|hl)|hhole)|both
    · exact Bool.noConfusion ((C.seed X h.1 h.2.1).symm.trans hf)
    · exact up_kill C h hu
    · exact low_kill C h hl
    · rw [List.any_eq_true] at hhole
      obtain ⟨⟨x,n⟩, hm, he⟩ := hhole
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact hh _ _ hm h
    rw [Bool.and_eq_true] at both
    by_cases noMissing : ∀ p ∈ P, p < 2*N-1 → p ∈ X
    · exact multi_sound C holes Y hh f X (2*N-1) _ _ _ rfl rfl rfl both.2
        ⟨h.1,h.2.1,h.2.2.1,noMissing⟩
    push Not at noMissing
    obtain ⟨w,hwP,hwLess,hwX⟩ := noMissing
    have existsMissing : ∃ q : ℕ, q ∈ P ∧ q ∉ X := ⟨w,hwP,hwX⟩
    let q := Nat.find existsMissing
    have spec : q ∈ P ∧ q ∉ X := Nat.find_spec existsMissing
    have minimal : ∀ p ∈ P, p ∉ X → q ≤ p := fun p hp hx =>
      Nat.find_min' existsMissing (show p ∈ P ∧ p ∉ X from ⟨hp,hx⟩)
    have hqFloor : ¬ q < N := fun lt => spec.2 (h.2.2.2 _ spec.1 lt)
    have hqw := minimal w hwP hwX
    have hqSt : St P X Y q := by
      refine ⟨h.1,h.2.1,h.2.2.1,fun p hp hlt => ?_⟩
      by_contra hn
      exact (Nat.not_le_of_lt hlt) (minimal p hp hn)
    obtain ⟨mCand,live⟩ := cand_mem C h spec.1 hqFloor (by omega) spec.2
    have hcase := List.all_eq_true.mp both.1 q mCand
    rw [Bool.or_eq_true, Bool.or_eq_true] at hcase
    rcases hcase with (no|low)|next
    · simp [live] at no
    · exact low_kill C hqSt low
    · have hi := incl hqSt spec.1 spec.2
      refine multi_sound C holes Y hh f (q::X) (q+1) _ _ _ (opens_cons q X).symm
        rfl rfl next ⟨hi.1,hi.2.1,hi.2.2.1,fun p hp hlt => ?_⟩
      by_cases he : p=q
      · simp [he]
      · exact List.mem_cons_of_mem _ (hqSt.2.2.2 p hp (by omega))

theorem multi_chunk {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (List ℕ × ℕ)) (Y : List ℕ)
    (hh : ∀ X N, (X,N) ∈ holes → St P X Y N → False)
    (f : ℕ) (X : List ℕ) (N : ℕ)
    (chk : multi holes Y f X N (opens X) (succProd X) X.prod = true) : St P X Y N → False :=
  multi_sound C holes Y hh f X N _ _ _ rfl rfl rfl chk


end


end OMA.Thirteen773Frontier

namespace OMA.Thirteen773Frontier

namespace With31With61

local instance : Cfg := uniformCfg

def excluded : List ℕ := [3, 23, 47, 53, 71, 257]

def prefix1 : List ℕ := [487, 383, 191, 127, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified1 : multi [] excluded 1024 prefix1 488
    (opens prefix1) (succProd prefix1) prefix1.prod = true := by decide +kernel
theorem excluded1 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix1 excluded 488 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified1

def prefix2 : List ℕ := [383, 191, 127, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified2 : multi [(prefix1, 488)] excluded 1024 prefix2 384
    (opens prefix2) (succProd prefix2) prefix2.prod = true := by decide +kernel
theorem excluded2 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix2 excluded 384 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded1 context
  ) _ _ _ verified2

def prefix3 : List ℕ := [127, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified3 : multi [] excluded 1024 prefix3 255
    (opens prefix3) (succProd prefix3) prefix3.prod = true := by decide +kernel
theorem excluded3 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix3 excluded 255 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified3

def prefix4 : List ℕ := [197887, 41023, 15493, 8191, 641, 191, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified4 : multi [] excluded 1024 prefix4 197888
    (opens prefix4) (succProd prefix4) prefix4.prod = true := by decide +kernel
theorem excluded4 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix4 excluded 197888 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified4

def prefix5 : List ℕ := [131071, 41023, 15493, 8191, 641, 191, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified5 : multi [] excluded 1024 prefix5 131072
    (opens prefix5) (succProd prefix5) prefix5.prod = true := by decide +kernel
theorem excluded5 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix5 excluded 131072 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified5

def prefix6 : List ℕ := [15493, 8191, 641, 191, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified6 : multi [] excluded 1024 prefix6 61973
    (opens prefix6) (succProd prefix6) prefix6.prod = true := by decide +kernel
theorem excluded6 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix6 excluded 61973 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified6

def prefix7 : List ℕ := [31231, 16381, 8191, 641, 191, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified7 : multi [] excluded 1024 prefix7 249849
    (opens prefix7) (succProd prefix7) prefix7.prod = true := by decide +kernel
theorem excluded7 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix7 excluded 249849 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified7

def prefix8 : List ℕ := [15990781, 7995391, 4194271, 197887, 131071, 41023, 16381, 8191, 641, 191, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified8 : multi [] excluded 1024 prefix8 15990782
    (opens prefix8) (succProd prefix8) prefix8.prod = true := by decide +kernel
theorem excluded8 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix8 excluded 15990782 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified8

def prefix9 : List ℕ := [197887, 131071, 41023, 16381, 8191, 641, 191, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified9 : multi [(prefix8, 15990782)] excluded 1024 prefix9 3166193
    (opens prefix9) (succProd prefix9) prefix9.prod = true := by decide +kernel
theorem excluded9 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix9 excluded 3166193 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded8 context
  ) _ _ _ verified9

def prefix10 : List ℕ := [15990781, 7995391, 1048573, 524287, 388111, 131071, 41023, 16381, 8191, 641, 191, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified10 : multi [] excluded 1024 prefix10 127926249
    (opens prefix10) (succProd prefix10) prefix10.prod = true := by decide +kernel
theorem excluded10 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix10 excluded 127926249 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified10

def prefix11 : List ℕ := [255852511, 202637311, 198712831, 84015103, 67108351, 33548287, 7995391, 1048573, 524287, 388111, 131071, 41023, 16381, 8191, 641, 191, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified11 : multi [] excluded 1024 prefix11 255852512
    (opens prefix11) (succProd prefix11) prefix11.prod = true := by decide +kernel
theorem excluded11 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix11 excluded 255852512 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified11

def prefix12 : List ℕ := [198712831, 84015103, 67108351, 33548287, 7995391, 1048573, 524287, 388111, 131071, 41023, 16381, 8191, 641, 191, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified12 : multi [(prefix11, 255852512)] excluded 1024 prefix12 198712832
    (opens prefix12) (succProd prefix12) prefix12.prod = true := by decide +kernel
theorem excluded12 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix12 excluded 198712832 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded11 context
  ) _ _ _ verified12

def prefix13 : List ℕ := [84015103, 67108351, 33548287, 7995391, 1048573, 524287, 388111, 131071, 41023, 16381, 8191, 641, 191, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified13 : multi [(prefix12, 198712832)] excluded 1024 prefix13 84015104
    (opens prefix13) (succProd prefix13) prefix13.prod = true := by decide +kernel
theorem excluded13 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix13 excluded 84015104 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded12 context
  ) _ _ _ verified13

def prefix14 : List ℕ := [67108351, 33548287, 7995391, 1048573, 524287, 388111, 131071, 41023, 16381, 8191, 641, 191, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified14 : multi [(prefix13, 84015104)] excluded 1024 prefix14 67108352
    (opens prefix14) (succProd prefix14) prefix14.prod = true := by decide +kernel
theorem excluded14 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix14 excluded 67108352 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded13 context
  ) _ _ _ verified14

def prefix15 : List ℕ := [7995391, 1048573, 524287, 388111, 131071, 41023, 16381, 8191, 641, 191, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified15 : multi [] excluded 1024 prefix15 63963129
    (opens prefix15) (succProd prefix15) prefix15.prod = true := by decide +kernel
theorem excluded15 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix15 excluded 63963129 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified15

def prefix16 : List ℕ := [15990781, 7995391, 1048573, 524287, 388111, 131071, 41023, 16381, 8191, 641, 191, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified16 : multi [(prefix10, 127926249)] excluded 1024 prefix16 15990782
    (opens prefix16) (succProd prefix16) prefix16.prod = true := by decide +kernel
theorem excluded16 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix16 excluded 15990782 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded10 context
  ) _ _ _ verified16

def prefix17 : List ℕ := [7995391, 1048573, 524287, 388111, 131071, 41023, 16381, 8191, 641, 191, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified17 : multi [(prefix16, 15990782), (prefix15, 63963129), (prefix14, 67108352)] excluded 1024 prefix17 7995392
    (opens prefix17) (succProd prefix17) prefix17.prod = true := by decide +kernel
theorem excluded17 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix17 excluded 7995392 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded16 context
    · exact excluded15 context
    · exact excluded14 context
  ) _ _ _ verified17

def prefix18 : List ℕ := [6209773, 4194271, 3104887, 524287, 388111, 131071, 41023, 16381, 8191, 641, 191, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified18 : multi [] excluded 1024 prefix18 6209774
    (opens prefix18) (succProd prefix18) prefix18.prod = true := by decide +kernel
theorem excluded18 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix18 excluded 6209774 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified18

def prefix19 : List ℕ := [524287, 388111, 131071, 41023, 16381, 8191, 641, 191, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified19 : multi [(prefix18, 6209774)] excluded 1024 prefix19 1048575
    (opens prefix19) (succProd prefix19) prefix19.prod = true := by decide +kernel
theorem excluded19 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix19 excluded 1048575 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded18 context
  ) _ _ _ verified19

def prefix20 : List ℕ := [388111, 131071, 41023, 16381, 8191, 641, 191, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified20 : multi [(prefix19, 1048575), (prefix17, 7995392)] excluded 1024 prefix20 388112
    (opens prefix20) (succProd prefix20) prefix20.prod = true := by decide +kernel
theorem excluded20 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix20 excluded 388112 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded19 context
    · exact excluded17 context
  ) _ _ _ verified20

def prefix21 : List ℕ := [197887, 41023, 16381, 8191, 641, 191, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified21 : multi [] excluded 1024 prefix21 197888
    (opens prefix21) (succProd prefix21) prefix21.prod = true := by decide +kernel
theorem excluded21 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix21 excluded 197888 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified21

def prefix22 : List ℕ := [131071, 41023, 16381, 8191, 641, 191, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified22 : multi [(prefix20, 388112), (prefix9, 3166193)] excluded 1024 prefix22 131072
    (opens prefix22) (succProd prefix22) prefix22.prod = true := by decide +kernel
theorem excluded22 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix22 excluded 131072 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded20 context
    · exact excluded9 context
  ) _ _ _ verified22

def prefix23 : List ℕ := [131071, 16381, 8191, 641, 191, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified23 : multi [] excluded 1024 prefix23 131072
    (opens prefix23) (succProd prefix23) prefix23.prod = true := by decide +kernel
theorem excluded23 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix23 excluded 131072 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified23

def prefix24 : List ℕ := [16381, 8191, 641, 191, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified24 : multi [(prefix22, 131072), (prefix21, 197888), (prefix23, 131072)] excluded 1024 prefix24 32763
    (opens prefix24) (succProd prefix24) prefix24.prod = true := by decide +kernel
theorem excluded24 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix24 excluded 32763 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded22 context
    · exact excluded21 context
    · exact excluded23 context
  ) _ _ _ verified24

def prefix25 : List ℕ := [31231, 8191, 641, 191, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified25 : multi [] excluded 1024 prefix25 31232
    (opens prefix25) (succProd prefix25) prefix25.prod = true := by decide +kernel
theorem excluded25 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix25 excluded 31232 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified25

def prefix26 : List ℕ := [15493, 8191, 641, 191, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified26 : multi [(prefix6, 61973), (prefix5, 131072), (prefix4, 197888)] excluded 1024 prefix26 15494
    (opens prefix26) (succProd prefix26) prefix26.prod = true := by decide +kernel
theorem excluded26 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix26 excluded 15494 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded6 context
    · exact excluded5 context
    · exact excluded4 context
  ) _ _ _ verified26

def prefix27 : List ℕ := [191, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified27 : multi [] excluded 1024 prefix27 1529
    (opens prefix27) (succProd prefix27) prefix27.prod = true := by decide +kernel
theorem excluded27 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix27 excluded 1529 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified27

def prefix28 : List ℕ := [191, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified28 : multi [(prefix27, 1529)] excluded 1024 prefix28 765
    (opens prefix28) (succProd prefix28) prefix28.prod = true := by decide +kernel
theorem excluded28 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix28 excluded 765 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded27 context
  ) _ _ _ verified28

def prefix29 : List ℕ := [4194271, 1048447, 131071, 8191, 1531, 641, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified29 : multi [] excluded 1024 prefix29 4194272
    (opens prefix29) (succProd prefix29) prefix29.prod = true := by decide +kernel
theorem excluded29 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix29 excluded 4194272 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified29

def prefix30 : List ℕ := [1048447, 131071, 8191, 1531, 641, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified30 : multi [(prefix29, 4194272)] excluded 1024 prefix30 1048448
    (opens prefix30) (succProd prefix30) prefix30.prod = true := by decide +kernel
theorem excluded30 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix30 excluded 1048448 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded29 context
  ) _ _ _ verified30

def prefix31 : List ℕ := [2096893, 1048447, 524287, 197887, 8191, 1531, 641, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified31 : multi [] excluded 1024 prefix31 2096894
    (opens prefix31) (succProd prefix31) prefix31.prod = true := by decide +kernel
theorem excluded31 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix31 excluded 2096894 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified31

def prefix32 : List ℕ := [524221, 262111, 8191, 1531, 641, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified32 : multi [] excluded 1024 prefix32 524222
    (opens prefix32) (succProd prefix32) prefix32.prod = true := by decide +kernel
theorem excluded32 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix32 excluded 524222 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified32

def prefix33 : List ℕ := [195967, 8191, 1531, 641, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified33 : multi [] excluded 1024 prefix33 195968
    (opens prefix33) (succProd prefix33) prefix33.prod = true := by decide +kernel
theorem excluded33 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix33 excluded 195968 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified33

def prefix34 : List ℕ := [197887, 8191, 1531, 641, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified34 : multi [(prefix31, 2096894)] excluded 1024 prefix34 197888
    (opens prefix34) (succProd prefix34) prefix34.prod = true := by decide +kernel
theorem excluded34 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix34 excluded 197888 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded31 context
  ) _ _ _ verified34

def prefix35 : List ℕ := [8191, 1531, 641, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified35 : multi [] excluded 1024 prefix35 262113
    (opens prefix35) (succProd prefix35) prefix35.prod = true := by decide +kernel
theorem excluded35 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix35 excluded 262113 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified35

def prefix36 : List ℕ := [131071, 8191, 1531, 641, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified36 : multi [(prefix30, 1048448)] excluded 1024 prefix36 131072
    (opens prefix36) (succProd prefix36) prefix36.prod = true := by decide +kernel
theorem excluded36 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix36 excluded 131072 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded30 context
  ) _ _ _ verified36

def prefix37 : List ℕ := [1531, 641, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified37 : multi [] excluded 1024 prefix37 12249
    (opens prefix37) (succProd prefix37) prefix37.prod = true := by decide +kernel
theorem excluded37 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix37 excluded 12249 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified37

def prefix38 : List ℕ := [641, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified38 : multi [(prefix37, 12249), (prefix33, 195968), (prefix34, 197888), (prefix35, 262113), (prefix36, 131072), (prefix32, 524222)] excluded 1024 prefix38 1283
    (opens prefix38) (succProd prefix38) prefix38.prod = true := by decide +kernel
theorem excluded38 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix38 excluded 1283 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded37 context
    · exact excluded33 context
    · exact excluded34 context
    · exact excluded35 context
    · exact excluded36 context
    · exact excluded32 context
  ) _ _ _ verified38

def prefix39 : List ℕ := [6121, 3061, 1531, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified39 : multi [] excluded 1024 prefix39 6122
    (opens prefix39) (succProd prefix39) prefix39.prod = true := by decide +kernel
theorem excluded39 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix39 excluded 6122 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified39

def prefix40 : List ℕ := [798355423, 112197373, 56098687, 24948607, 524287, 438271, 194911, 24481, 16381, 15583, 12241, 8191, 6121, 6091, 3061, 1531, 1523, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified40 : multi [] excluded 1024 prefix40 798355424
    (opens prefix40) (succProd prefix40) prefix40.prod = true := by decide +kernel
theorem excluded40 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix40 excluded 798355424 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified40

def prefix41 : List ℕ := [202600207, 56098687, 24948607, 524287, 438271, 194911, 24481, 16381, 15583, 12241, 8191, 6121, 6091, 3061, 1531, 1523, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified41 : multi [] excluded 1024 prefix41 202600208
    (opens prefix41) (succProd prefix41) prefix41.prod = true := by decide +kernel
theorem excluded41 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix41 excluded 202600208 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified41

def prefix42 : List ℕ := [56098687, 24948607, 524287, 438271, 194911, 24481, 16381, 15583, 12241, 8191, 6121, 6091, 3061, 1531, 1523, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified42 : multi [(prefix41, 202600208)] excluded 1024 prefix42 112197375
    (opens prefix42) (succProd prefix42) prefix42.prod = true := by decide +kernel
theorem excluded42 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix42 excluded 112197375 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded41 context
  ) _ _ _ verified42

def prefix43 : List ℕ := [24948607, 524287, 438271, 194911, 24481, 16381, 15583, 12241, 8191, 6121, 6091, 3061, 1531, 1523, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified43 : multi [(prefix42, 112197375), (prefix40, 798355424)] excluded 1024 prefix43 24948608
    (opens prefix43) (succProd prefix43) prefix43.prod = true := by decide +kernel
theorem excluded43 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix43 excluded 24948608 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded42 context
    · exact excluded40 context
  ) _ _ _ verified43

def prefix44 : List ℕ := [524287, 438271, 194911, 24481, 16381, 15583, 12241, 8191, 6121, 6091, 3061, 1531, 1523, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified44 : multi [(prefix43, 24948608)] excluded 1024 prefix44 16777185
    (opens prefix44) (succProd prefix44) prefix44.prod = true := by decide +kernel
theorem excluded44 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix44 excluded 16777185 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded43 context
  ) _ _ _ verified44

def prefix45 : List ℕ := [438271, 194911, 24481, 16381, 15583, 12241, 8191, 6121, 6091, 3061, 1531, 1523, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified45 : multi [(prefix44, 16777185)] excluded 1024 prefix45 438272
    (opens prefix45) (succProd prefix45) prefix45.prod = true := by decide +kernel
theorem excluded45 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix45 excluded 438272 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded44 context
  ) _ _ _ verified45

def prefix46 : List ℕ := [12474367, 524287, 438271, 197887, 24481, 16381, 15583, 12241, 8191, 6121, 6091, 3061, 1531, 1523, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified46 : multi [] excluded 1024 prefix46 24948735
    (opens prefix46) (succProd prefix46) prefix46.prod = true := by decide +kernel
theorem excluded46 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix46 excluded 24948735 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified46

def prefix47 : List ℕ := [112197367, 16777183, 14024671, 524287, 438271, 197887, 24481, 16381, 15583, 12241, 8191, 6121, 6091, 3061, 1531, 1523, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified47 : multi [] excluded 1024 prefix47 112197368
    (opens prefix47) (succProd prefix47) prefix47.prod = true := by decide +kernel
theorem excluded47 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix47 excluded 112197368 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified47

def prefix48 : List ℕ := [16777183, 14024671, 524287, 438271, 197887, 24481, 16381, 15583, 12241, 8191, 6121, 6091, 3061, 1531, 1523, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified48 : multi [(prefix47, 112197368)] excluded 1024 prefix48 16777184
    (opens prefix48) (succProd prefix48) prefix48.prod = true := by decide +kernel
theorem excluded48 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix48 excluded 16777184 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded47 context
  ) _ _ _ verified48

def prefix49 : List ℕ := [14024671, 524287, 438271, 197887, 24481, 16381, 15583, 12241, 8191, 6121, 6091, 3061, 1531, 1523, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified49 : multi [(prefix48, 16777184)] excluded 1024 prefix49 14024672
    (opens prefix49) (succProd prefix49) prefix49.prod = true := by decide +kernel
theorem excluded49 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix49 excluded 14024672 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded48 context
  ) _ _ _ verified49

def prefix50 : List ℕ := [12534271, 524287, 438271, 197887, 24481, 16381, 15583, 12241, 8191, 6121, 6091, 3061, 1531, 1523, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified50 : multi [] excluded 1024 prefix50 12534272
    (opens prefix50) (succProd prefix50) prefix50.prod = true := by decide +kernel
theorem excluded50 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix50 excluded 12534272 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified50

def prefix51 : List ℕ := [16777183, 524287, 438271, 197887, 24481, 16381, 15583, 12241, 8191, 6121, 6091, 3061, 1531, 1523, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified51 : multi [] excluded 1024 prefix51 16777184
    (opens prefix51) (succProd prefix51) prefix51.prod = true := by decide +kernel
theorem excluded51 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix51 excluded 16777184 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified51

def prefix52 : List ℕ := [438271, 197887, 24481, 16381, 15583, 12241, 8191, 6121, 6091, 3061, 1531, 1523, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified52 : multi [(prefix49, 14024672), (prefix50, 12534272), (prefix51, 16777184), (prefix46, 24948735)] excluded 1024 prefix52 438272
    (opens prefix52) (succProd prefix52) prefix52.prod = true := by decide +kernel
theorem excluded52 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix52 excluded 438272 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded49 context
    · exact excluded50 context
    · exact excluded51 context
    · exact excluded46 context
  ) _ _ _ verified52

def prefix53 : List ℕ := [24481, 16381, 15583, 12241, 8191, 6121, 6091, 3061, 1531, 1523, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified53 : multi [(prefix52, 438272)] excluded 1024 prefix53 195849
    (opens prefix53) (succProd prefix53) prefix53.prod = true := by decide +kernel
theorem excluded53 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix53 excluded 195849 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded52 context
  ) _ _ _ verified53

def prefix54 : List ℕ := [24481, 16381, 15583, 12241, 8191, 6121, 6091, 3061, 1531, 1523, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified54 : multi [(prefix53, 195849), (prefix45, 438272)] excluded 1024 prefix54 97925
    (opens prefix54) (succProd prefix54) prefix54.prod = true := by decide +kernel
theorem excluded54 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix54 excluded 97925 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded53 context
    · exact excluded45 context
  ) _ _ _ verified54

def prefix55 : List ℕ := [131071, 109567, 16381, 15583, 12241, 8191, 6121, 6091, 3061, 1531, 1523, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified55 : multi [] excluded 1024 prefix55 131072
    (opens prefix55) (succProd prefix55) prefix55.prod = true := by decide +kernel
theorem excluded55 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix55 excluded 131072 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified55

def prefix56 : List ℕ := [109567, 97927, 16381, 15583, 12241, 8191, 6121, 6091, 3061, 1531, 1523, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified56 : multi [] excluded 1024 prefix56 109568
    (opens prefix56) (succProd prefix56) prefix56.prod = true := by decide +kernel
theorem excluded56 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix56 excluded 109568 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified56

def prefix57 : List ℕ := [16381, 15583, 12241, 8191, 6121, 6091, 3061, 1531, 1523, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified57 : multi [] excluded 1024 prefix57 131049
    (opens prefix57) (succProd prefix57) prefix57.prod = true := by decide +kernel
theorem excluded57 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix57 excluded 131049 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified57

def prefix58 : List ℕ := [16381, 15583, 12241, 8191, 6121, 6091, 3061, 1531, 1523, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified58 : multi [(prefix57, 131049), (prefix56, 109568), (prefix55, 131072), (prefix54, 97925)] excluded 1024 prefix58 16382
    (opens prefix58) (succProd prefix58) prefix58.prod = true := by decide +kernel
theorem excluded58 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix58 excluded 16382 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded57 context
    · exact excluded56 context
    · exact excluded55 context
    · exact excluded54 context
  ) _ _ _ verified58

def prefix59 : List ℕ := [24481, 15583, 12241, 8191, 6121, 6091, 3061, 1531, 1523, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified59 : multi [] excluded 1024 prefix59 24482
    (opens prefix59) (succProd prefix59) prefix59.prod = true := by decide +kernel
theorem excluded59 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix59 excluded 24482 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified59

def prefix60 : List ℕ := [16381, 12241, 8191, 6121, 6091, 3061, 1531, 1523, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified60 : multi [] excluded 1024 prefix60 16382
    (opens prefix60) (succProd prefix60) prefix60.prod = true := by decide +kernel
theorem excluded60 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix60 excluded 16382 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified60

def prefix61 : List ℕ := [6091, 3061, 1531, 1523, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified61 : multi [(prefix60, 16382), (prefix58, 16382), (prefix59, 24482)] excluded 1024 prefix61 6092
    (opens prefix61) (succProd prefix61) prefix61.prod = true := by decide +kernel
theorem excluded61 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix61 excluded 6092 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded60 context
    · exact excluded58 context
    · exact excluded59 context
  ) _ _ _ verified61

def prefix62 : List ℕ := [1283, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified62 : multi [] excluded 1024 prefix62 1284
    (opens prefix62) (succProd prefix62) prefix62.prod = true := by decide +kernel
theorem excluded62 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix62 excluded 1284 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified62

def prefix63 : List ℕ := [1523, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified63 : multi [(prefix61, 6092)] excluded 1024 prefix63 1524
    (opens prefix63) (succProd prefix63) prefix63.prod = true := by decide +kernel
theorem excluded63 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix63 excluded 1524 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded61 context
  ) _ _ _ verified63

def prefix64 : List ℕ := [761, 487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified64 : multi [] excluded 1024 prefix64 762
    (opens prefix64) (succProd prefix64) prefix64.prod = true := by decide +kernel
theorem excluded64 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix64 excluded 762 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified64

def prefix65 : List ℕ := [487, 383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified65 : multi [(prefix64, 762), (prefix62, 1284), (prefix63, 1524), (prefix39, 6122), (prefix38, 1283)] excluded 1024 prefix65 488
    (opens prefix65) (succProd prefix65) prefix65.prod = true := by decide +kernel
theorem excluded65 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix65 excluded 488 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded64 context
    · exact excluded62 context
    · exact excluded63 context
    · exact excluded39 context
    · exact excluded38 context
  ) _ _ _ verified65

def prefix66 : List ℕ := [383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified66 : multi [] excluded 1024 prefix66 767
    (opens prefix66) (succProd prefix66) prefix66.prod = true := by decide +kernel
theorem excluded66 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix66 excluded 767 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified66

def prefix67 : List ℕ := [383, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified67 : multi [(prefix65, 488), (prefix66, 767)] excluded 1024 prefix67 384
    (opens prefix67) (succProd prefix67) prefix67.prod = true := by decide +kernel
theorem excluded67 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix67 excluded 384 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded65 context
    · exact excluded66 context
  ) _ _ _ verified67

def prefix68 : List ℕ := [191, 127, 107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified68 : multi [(prefix28, 765), (prefix26, 15494), (prefix24, 32763), (prefix7, 249849), (prefix25, 31232)] excluded 1024 prefix68 192
    (opens prefix68) (succProd prefix68) prefix68.prod = true := by decide +kernel
theorem excluded68 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix68 excluded 192 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded28 context
    · exact excluded26 context
    · exact excluded24 context
    · exact excluded7 context
    · exact excluded25 context
  ) _ _ _ verified68

def prefix69 : List ℕ := [107, 31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified69 : multi [(prefix68, 192), (prefix67, 384)] excluded 1024 prefix69 108
    (opens prefix69) (succProd prefix69) prefix69.prod = true := by decide +kernel
theorem excluded69 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix69 excluded 108 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded68 context
    · exact excluded67 context
  ) _ _ _ verified69

def prefix70 : List ℕ := [31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified70 : multi [(prefix69, 108), (prefix3, 255), (prefix2, 384)] excluded 1024 prefix70 5
    (opens prefix70) (succProd prefix70) prefix70.prod = true := by decide +kernel
theorem excluded70 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix70 excluded 5 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded69 context
    · exact excluded3 context
    · exact excluded2 context
  ) _ _ _ verified70

theorem impossible {P : Finset ℕ} {m : ℕ} (context : Ctx P m)
    (state : St P [31, 61, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581] [3, 23, 47, 53, 71, 257] 5) : False :=
  excluded70 context state

end With31With61

end OMA.Thirteen773Frontier

namespace OMA.Thirteen773Frontier

local instance : Cfg := uniformCfg

private def fixedPrimes : List ℕ := [5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]

theorem solveProfile : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
  classical
  intro a P large primes fixed no3 no257 parity balance has31 no23 no47 has61 no53 no71
  have context := makeContext large primes no3 balance parity
  have base : ∀ p ∈ fixedPrimes, p ∈ P := by
    intro p h
    change p ∈ [5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact fixed (by decide)
  apply With31With61.impossible context
  refine initialState primes no3 ?_ (by decide) ?_
  · intro p h
    change p ∈ [31, 61] ++ fixedPrimes at h
    rcases List.mem_append.mp h with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> assumption
    · exact base p h
  · intro p h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

end OMA.Thirteen773Frontier

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1.H3 :=
  OMA.Thirteen773Frontier.solveProfile
