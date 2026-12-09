import OMAStatements.S_mo_429662
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Denumerable
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_429662
open GrowthInterval GrowthInterval.Answer

namespace OMA.P_mo_429662

/-! ### Part 1: OrderDescription and FiniteDescription -/

lemma affineLE_of_le {f g : ℕ → ℕ} (h : ∀ n, f n ≤ g n) (hg : Monotone g) : AffineLE f g :=
  ⟨1, Nat.one_pos, fun n => by
    have h1 : g n ≤ g (1 * n + 1) := hg (by omega)
    have h2 : f n ≤ g n := h n
    omega⟩

lemma affineLE_trans {f g h : ℕ → ℕ} (hfg : AffineLE f g) (hgh : AffineLE g h)
    (hh : Monotone h) : AffineLE f h := by
  rcases hfg with ⟨c, hc, h1⟩
  rcases hgh with ⟨d, hd, h2⟩
  refine ⟨c * d + c + d, by positivity, fun n => ?_⟩
  have h1n := h1 n
  have h2n := h2 (c * n + c)
  have hmono : h (d * (c * n + c) + d) ≤ h ((c * d + c + d) * n + (c * d + c + d)) := by
    apply hh
    nlinarith
  calc f n ≤ c * g (c * n + c) + c := h1n
    _ ≤ c * (d * h (d * (c * n + c) + d) + d) + c := by
      exact Nat.add_le_add_right (Nat.mul_le_mul_left c h2n) c
    _ ≤ c * (d * h ((c * d + c + d) * n + (c * d + c + d)) + d) + c := by
      exact Nat.add_le_add_right (Nat.mul_le_mul_left c (Nat.add_le_add_right (Nat.mul_le_mul_left d hmono) d)) c
    _ ≤ (c * d + c + d) * h ((c * d + c + d) * n + (c * d + c + d)) + (c * d + c + d) := by
      nlinarith

lemma equivalent_refl (f : Rate) : Equivalent f f :=
  ⟨affineLE_of_le (fun _ => le_rfl) f.mono, affineLE_of_le (fun _ => le_rfl) f.mono⟩

lemma equivalent_symm {f g : Rate} (h : Equivalent f g) : Equivalent g f :=
  ⟨h.2, h.1⟩

lemma equivalent_trans {f g h : Rate} (h1 : Equivalent f g) (h2 : Equivalent g h) :
    Equivalent f h :=
  ⟨affineLE_trans h1.1 h2.1 h.mono, affineLE_trans h2.2 h1.2 f.mono⟩

lemma below_of_affineLE {f g : Rate} (hfg : AffineLE f g) (hg : below g) : below f :=
  affineLE_trans hfg hg (fun _ _ h => Nat.pow_le_pow_right (by omega) h)

def posFun (f : Rate) (i : ℕ) : ℕ :=
  i + Nat.log 2 (f (2 ^ i) + 1)

lemma posFun_strictMono (f : Rate) : StrictMono (posFun f) := by
  intro i j hij
  unfold posFun
  have hpow : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hij.le
  have hlog : Nat.log 2 (f (2 ^ i) + 1) ≤ Nat.log 2 (f (2 ^ j) + 1) :=
    Nat.log_mono_right (Nat.add_le_add_right (f.mono hpow) 1)
  omega

lemma count_range_strictMono_apply {u : ℕ → ℕ} (hu : StrictMono u) (k : ℕ) :
    count (Set.range u) (u k) = k := by
  classical
  unfold count
  rw [Nat.count_eq_card_filter_range]
  have hset : (Finset.range (u k)).filter (fun x => x ∈ Set.range u) = (Finset.range k).image u := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Set.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hx, i, rfl⟩
      exact ⟨i, hu.lt_iff_lt.mp hx, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hu hi, i, rfl⟩
  rw [hset, Finset.card_image_of_injective _ hu.injective, Finset.card_range]

lemma lt_count_range_strictMono_iff {u : ℕ → ℕ} (hu : StrictMono u) (k t : ℕ) :
    k < count (Set.range u) t ↔ u k < t := by
  classical
  constructor
  · intro h
    by_contra hle
    push_neg at hle
    have hc : count (Set.range u) t ≤ count (Set.range u) (u k) := by
      unfold count
      exact Nat.count_monotone _ hle
    rw [count_range_strictMono_apply hu k] at hc
    omega
  · intro h
    have hsucc : count (Set.range u) (u k + 1) ≤ count (Set.range u) t := by
      unfold count
      exact Nat.count_monotone _ h
    have hval : count (Set.range u) (u k + 1) = k + 1 := by
      unfold count
      rw [Nat.count_succ, if_pos (Set.mem_range_self k)]
      have h0 := count_range_strictMono_apply hu k
      unfold count at h0
      rw [h0]
    omega

lemma deficit_range_strictMono_iff {u v : ℕ → ℕ} (hu : StrictMono u) (hv : StrictMono v) :
    deficit (Set.range u) (Set.range v) ↔ ∃ b : ℕ, ∀ i, u i ≤ v (i + b) := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, fun i => ?_⟩
    have h1 : i + b < count (Set.range v) (v (i + b) + 1) :=
      (lt_count_range_strictMono_iff hv (i + b) (v (i + b) + 1)).mpr (Nat.lt_succ_self _)
    have h2 := hb (v (i + b) + 1)
    have h3 : i < count (Set.range u) (v (i + b) + 1) := by omega
    have h4 := (lt_count_range_strictMono_iff hu i (v (i + b) + 1)).mp h3
    omega
  · rintro ⟨b, hb⟩
    refine ⟨b, fun t => ?_⟩
    by_cases hle : count (Set.range v) t ≤ b
    · omega
    · set i := count (Set.range v) t - b - 1 with hi_def
      have hi : i + b < count (Set.range v) t := by omega
      have hvt : v (i + b) < t := (lt_count_range_strictMono_iff hv (i + b) t).mp hi
      have hut : u i < t := lt_of_le_of_lt (hb i) hvt
      have hcu : i < count (Set.range u) t := (lt_count_range_strictMono_iff hu i t).mpr hut
      omega

lemma nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    omega

lemma affineLE_iff_posFun (f g : Rate) :
    AffineLE f g ↔ ∃ b : ℕ, ∀ i, posFun f i ≤ posFun g (i + b) := by
  constructor
  · rintro ⟨c, hc, hfg⟩
    refine ⟨c + 1, fun i => ?_⟩
    unfold posFun
    have hc2 : c ≤ 2 ^ c := nat_le_two_pow c
    have harg : c * 2 ^ i + c ≤ 2 ^ (i + (c + 1)) := by
      have h1 : 2 ^ (i + (c + 1)) = 2 ^ c * 2 ^ i + 2 ^ c * 2 ^ i := by
        rw [pow_add, pow_add, pow_one]; ring
      have h2 : c * 2 ^ i ≤ 2 ^ c * 2 ^ i := Nat.mul_le_mul_right _ hc2
      have h3 : c ≤ 2 ^ c * 2 ^ i := le_trans hc2 (Nat.le_mul_of_pos_right _ (by positivity))
      omega
    have hval : f (2 ^ i) + 1 ≤ 2 ^ (c + 1) * (g (2 ^ (i + (c + 1))) + 1) := by
      have hf1 := hfg (2 ^ i)
      have hgm : g (c * 2 ^ i + c) ≤ g (2 ^ (i + (c + 1))) := g.mono harg
      have h2c1 : c + 1 ≤ 2 ^ (c + 1) := nat_le_two_pow (c + 1)
      have h2c : c ≤ 2 ^ (c + 1) := by omega
      nlinarith
    have hlog_le : Nat.log 2 (f (2 ^ i) + 1) ≤ (c + 1) + Nat.log 2 (g (2 ^ (i + (c + 1))) + 1) := by
      have hlt : g (2 ^ (i + (c + 1))) + 1 < 2 ^ (Nat.log 2 (g (2 ^ (i + (c + 1))) + 1) + 1) :=
        Nat.lt_pow_succ_log_self (by omega) _
      have hlt2 : Nat.log 2 (f (2 ^ i) + 1) <
          (c + 1) + Nat.log 2 (g (2 ^ (i + (c + 1))) + 1) + 1 := by
        apply Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _)
        calc f (2 ^ i) + 1 ≤ 2 ^ (c + 1) * (g (2 ^ (i + (c + 1))) + 1) := hval
          _ < 2 ^ (c + 1) * 2 ^ (Nat.log 2 (g (2 ^ (i + (c + 1))) + 1) + 1) :=
            (Nat.mul_lt_mul_left (Nat.two_pow_pos _)).mpr hlt
          _ = 2 ^ ((c + 1) + Nat.log 2 (g (2 ^ (i + (c + 1))) + 1) + 1) := by
            rw [← pow_add]; congr 1
      omega
    omega
  · rintro ⟨b, hb⟩
    refine ⟨2 ^ (b + 1), by positivity, fun n => ?_⟩
    set i := Nat.log 2 n + 1
    have hn_le : n ≤ 2 ^ i := by
      by_cases hn0 : n = 0
      · subst hn0; positivity
      · exact (Nat.lt_pow_succ_log_self (by omega) n).le
    have hpow_le : 2 ^ (i + b) ≤ 2 ^ (b + 1) * n + 2 ^ (b + 1) := by
      have h1 : 2 ^ (i + b) = 2 ^ (b + 1) * 2 ^ (Nat.log 2 n) := by
        dsimp [i]; rw [← pow_add]; congr 1; omega
      rw [h1]
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have h2 : 2 ^ (Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 hn0
        exact le_trans (Nat.mul_le_mul_left _ h2) (Nat.le_add_right _ _)
    have hbi := hb i
    unfold posFun at hbi
    have hlog : Nat.log 2 (f (2 ^ i) + 1) ≤ b + Nat.log 2 (g (2 ^ (i + b)) + 1) := by omega
    have hf_lt : f (2 ^ i) + 1 < 2 ^ (Nat.log 2 (f (2 ^ i) + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by omega) _
    have hpow_mono : 2 ^ (Nat.log 2 (f (2 ^ i) + 1) + 1) ≤
        2 ^ (b + 1) * 2 ^ (Nat.log 2 (g (2 ^ (i + b)) + 1)) := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by omega)
      omega
    have hg_ge : 2 ^ (Nat.log 2 (g (2 ^ (i + b)) + 1)) ≤ g (2 ^ (i + b)) + 1 :=
      Nat.pow_log_le_self 2 (by omega)
    have hfn : f n ≤ f (2 ^ i) := f.mono hn_le
    have hgn : g (2 ^ (i + b)) ≤ g (2 ^ (b + 1) * n + 2 ^ (b + 1)) := g.mono hpow_le
    calc f n ≤ f (2 ^ i) := hfn
      _ ≤ 2 ^ (b + 1) * (g (2 ^ (i + b)) + 1) := by
        have : f (2 ^ i) + 1 ≤ 2 ^ (b + 1) * (g (2 ^ (i + b)) + 1) :=
          le_trans hf_lt.le (le_trans hpow_mono (Nat.mul_le_mul_left _ hg_ge))
        omega
      _ = 2 ^ (b + 1) * g (2 ^ (i + b)) + 2 ^ (b + 1) := by ring
      _ ≤ 2 ^ (b + 1) * g (2 ^ (b + 1) * n + 2 ^ (b + 1)) + 2 ^ (b + 1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hgn) _

lemma affineLE_iff_deficit (f g : Rate) :
    AffineLE f g ↔ deficit (positions f) (positions g) := by
  rw [affineLE_iff_posFun]
  change (∃ b, ∀ i, posFun f i ≤ posFun g (i + b)) ↔ deficit (Set.range (posFun f)) (Set.range (posFun g))
  exact (deficit_range_strictMono_iff (posFun_strictMono f) (posFun_strictMono g)).symm

def expRate : Rate :=
  ⟨fun n => 2 ^ n, fun _ _ h => Nat.pow_le_pow_right (by omega) h⟩

lemma two_pow_strictMono : StrictMono (fun i : ℕ => 2 ^ i) :=
  fun _ _ h => Nat.pow_lt_pow_right (by omega) h

lemma below_iff_deficit (f : Rate) :
    below f ↔ deficit (positions f) (Set.range (fun i : ℕ => 2 ^ i)) := by
  change AffineLE f expRate ↔ deficit (Set.range (posFun f)) (Set.range (fun i : ℕ => 2 ^ i))
  rw [affineLE_iff_posFun, deficit_range_strictMono_iff (posFun_strictMono f) two_pow_strictMono]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b + 1, fun i => ?_⟩
    have h1 := hb i
    unfold posFun expRate at h1
    dsimp at h1
    have hlog : Nat.log 2 (2 ^ (2 ^ (i + b)) + 1) = 2 ^ (i + b) := by
      have hone : 2 ^ 1 ≤ 2 ^ (2 ^ (i + b)) := Nat.pow_le_pow_right (by omega) Nat.one_le_two_pow
      rw [pow_one] at hone
      apply le_antisymm
      · have hlt : Nat.log 2 (2 ^ (2 ^ (i + b)) + 1) < 2 ^ (i + b) + 1 := by
          apply Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _)
          have h2 : 2 ^ (2 ^ (i + b) + 1) = 2 ^ (2 ^ (i + b)) + 2 ^ (2 ^ (i + b)) := by ring
          omega
        omega
      · exact Nat.le_log_of_pow_le (by omega) (by omega)
    rw [hlog] at h1
    have h2 : i + b ≤ 2 ^ (i + b) := nat_le_two_pow (i + b)
    have h3 : 2 ^ (i + (b + 1)) = 2 ^ (i + b) + 2 ^ (i + b) := by
      have : i + (b + 1) = (i + b) + 1 := by omega
      rw [this, pow_succ]; ring
    have hg : posFun f i = i + Nat.log 2 (f.toFun (2 ^ i) + 1) := rfl
    omega
  · rintro ⟨b, hb⟩
    refine ⟨b, fun i => ?_⟩
    have h1 := hb i
    unfold posFun expRate
    dsimp
    have hlog : 2 ^ (i + b) ≤ Nat.log 2 (2 ^ (2 ^ (i + b)) + 1) :=
      Nat.le_log_of_pow_le (by omega) (by omega)
    have hg : posFun f i = i + Nat.log 2 (f.toFun (2 ^ i) + 1) := rfl
    omega

lemma fromPositions_mono {u : ℕ → ℕ} (hu : StrictMono u) : Monotone (fromPositions u) := by
  intro a b hab
  unfold fromPositions
  have hlog : Nat.log 2 a ≤ Nat.log 2 b := Nat.log_mono_right hab
  have hdiff : u (Nat.log 2 a) - Nat.log 2 a ≤ u (Nat.log 2 b) - Nat.log 2 b := by
    have hle : u (Nat.log 2 a) + (Nat.log 2 b - Nat.log 2 a) ≤ u (Nat.log 2 b) := by
      have key : ∀ d, u (Nat.log 2 a) + d ≤ u (Nat.log 2 a + d) := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          have hlt := hu (show Nat.log 2 a + d < Nat.log 2 a + d + 1 by omega)
          have e : Nat.log 2 a + (d + 1) = Nat.log 2 a + d + 1 := by omega
          rw [e]; omega
      have := key (Nat.log 2 b - Nat.log 2 a)
      rwa [Nat.add_sub_cancel' hlog] at this
    omega
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hdiff) 1

lemma positions_fromPositions {u : ℕ → ℕ} (hu : StrictMono u) :
    positions ⟨fromPositions u, fromPositions_mono hu⟩ = Set.range u := by
  unfold positions
  congr 1
  funext i
  dsimp [fromPositions]
  rw [Nat.log_pow (by omega)]
  have hge : i ≤ u i := hu.id_le i
  have hpos : 1 ≤ 2 ^ (u i - i) := Nat.one_le_pow _ 2 (by omega)
  rw [Nat.sub_add_cancel hpos, Nat.log_pow (by omega)]
  omega

theorem prove_orderDescription : OrderDescription := by
  refine ⟨fun f g _ _ => affineLE_iff_deficit f g, ?_, below_iff_deficit⟩
  intro A hA hdef
  classical
  set u := Nat.nth (· ∈ A)
  have hu : StrictMono u := Nat.nth_strictMono hA
  have hrange : Set.range u = A := Nat.range_nth_of_infinite hA
  let f : Rate := ⟨fromPositions u, fromPositions_mono hu⟩
  have hpos : positions f = A := by rw [positions_fromPositions hu, hrange]
  refine ⟨f, ?_, hpos⟩
  rw [below_iff_deficit, hpos]
  exact hdef

theorem prove_finiteDescription : FiniteDescription := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f t _
    unfold markTest positions
    simp only [decide_eq_true_eq, Set.mem_range]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i.1, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨⟨i, by omega⟩, hi⟩
  · intro u hu hdef
    let f : Rate := ⟨fromPositions u, fromPositions_mono hu⟩
    have hpos : positions f = Set.range u := positions_fromPositions hu
    refine ⟨f, ?_, rfl, hpos⟩
    rw [below_iff_deficit, hpos]
    exact hdef
  · intro L _ q hq f g hf hg h1 h2
    have hfg : AffineLE f g := (affineLE_iff_deficit f g).mpr h1
    have hgf : AffineLE g f := (affineLE_iff_deficit g f).mpr h2
    exact le_antisymm (hq f g hf hg hfg) (hq g f hg hf hgf)
  · intro f g N _ hg
    let hfun : ℕ → ℕ := fun n => if n ≤ N then f n else max (f N) (g n)
    have hmono : Monotone hfun := by
      intro a b hab
      dsimp [hfun]
      split_ifs with ha hb hb
      · exact f.mono hab
      · exact le_trans (f.mono ha) (le_max_left _ _)
      · omega
      · exact max_le_max le_rfl (g.mono hab)
    let h : Rate := ⟨hfun, hmono⟩
    have hhg : AffineLE h g := by
      refine ⟨f N + 1, by omega, fun n => ?_⟩
      dsimp [h, hfun]
      have hgn : g n ≤ g ((f N + 1) * n + (f N + 1)) := g.mono (by nlinarith)
      split_ifs with hn
      · have hfn : f n ≤ f N := f.mono hn
        nlinarith
      · rcases le_total (f N) (g n) with hle | hle
        · rw [max_eq_right hle]; nlinarith
        · rw [max_eq_left hle]; nlinarith
    have hgh : AffineLE g h := by
      refine ⟨N + 1, by omega, fun n => ?_⟩
      dsimp [h, hfun]
      have hgt : ¬ ((N + 1) * n + (N + 1) ≤ N) := by nlinarith
      rw [if_neg hgt]
      have hgn : g n ≤ g ((N + 1) * n + (N + 1)) := g.mono (by nlinarith)
      have hmax : g ((N + 1) * n + (N + 1)) ≤ max (f N) (g ((N + 1) * n + (N + 1))) :=
        le_max_right _ _
      nlinarith
    refine ⟨h, below_of_affineLE hhg hg, fun n hn => by dsimp [h, hfun]; rw [if_pos hn], ⟨hhg, hgh⟩⟩

/-! ### Part 2: ChainDescription -/

def tower : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ tower k

lemma tower_strictMono : StrictMono tower := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  dsimp [tower]
  exact Nat.lt_two_pow_self

lemma lt_tower (k : ℕ) : k < tower k := by
  induction k with
  | zero => simp [tower]
  | succ k ih =>
    dsimp [tower]
    exact lt_of_le_of_lt ih Nat.lt_two_pow_self

lemma sq_lt_two_pow {m : ℕ} (hm : 5 ≤ m) : m * m < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
    have h2 : 2 * k + 1 < k * k := by nlinarith
    have h3 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega

def stepRate (evenFlag : Bool) : Rate where
  toFun n := ((Finset.range (n + 1)).filter (fun k => (k % 2 == 0) = evenFlag ∧ tower k ≤ n)).sup
    (fun k => 2 ^ tower k)
  mono a b hab := by
    apply Finset.sup_mono
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨by omega, hk.2.1, le_trans hk.2.2 hab⟩

lemma stepRate_below (evenFlag : Bool) : below (stepRate evenFlag) := by
  apply affineLE_of_le _ (fun _ _ h => Nat.pow_le_pow_right (by omega) h)
  intro n
  dsimp [stepRate]
  apply Finset.sup_le
  intro k hk
  simp only [Finset.mem_filter] at hk
  exact Nat.pow_le_pow_right (by omega) hk.2.2

lemma stepRate_incomparable (b1 b2 : Bool) (hne : b1 ≠ b2) :
    ¬ AffineLE (stepRate b1) (stepRate b2) := by
  rintro ⟨c, hc, hle⟩
  set k0 := max (c + 1) 5
  set m := if (k0 % 2 == 0) = b1 then k0 else k0 + 1
  have hm_flag : (m % 2 == 0) = b1 := by
    dsimp [m]
    split_ifs with h
    · exact h
    · cases b1 <;> simp_all <;> omega
  have hm_ge : max (c + 1) 5 ≤ m := by dsimp [m]; split_ifs <;> omega
  have htm_ge : max (c + 1) 5 ≤ tower m := le_trans hm_ge (lt_tower m).le
  have htm5 : 5 ≤ tower m := le_trans (le_max_right _ _) htm_ge
  have htmc : c + 1 ≤ tower m := le_trans (le_max_left _ _) htm_ge
  have hlt_next : c * tower m + c < 2 ^ tower m := by
    have hsq := sq_lt_two_pow htm5
    nlinarith
  have hlow : 2 ^ tower m ≤ stepRate b1 (tower m) := by
    dsimp [stepRate]
    apply Finset.le_sup (f := fun k => 2 ^ tower k)
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_lt (lt_tower m), hm_flag, le_rfl⟩
  have hhigh : stepRate b2 (c * tower m + c) ≤ tower m := by
    dsimp [stepRate]
    apply Finset.sup_le
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    have hjm : j < m := by
      by_contra hge
      push_neg at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · exact hne (hm_flag.symm.trans hj.2.1)
      · have hsucc : m + 1 ≤ j := hgt
        have ht : tower (m + 1) ≤ tower j := tower_strictMono.monotone hsucc
        have : tower (m + 1) = 2 ^ tower m := rfl
        omega
    have hj1 : j + 1 ≤ m := hjm
    have ht : tower (j + 1) ≤ tower m := tower_strictMono.monotone hj1
    exact ht
  have hspec := hle (tower m)
  have : 2 ^ tower m ≤ c * tower m + c :=
    le_trans hlow (le_trans hspec (Nat.add_le_add_right (Nat.mul_le_mul_left c hhigh) c))
  omega

theorem prove_chainDescription : ChainDescription := by
  constructor
  · classical
    let H : Rate → Bool := fun f => decide (∀ B : ℕ, ∃ n, B < f n)
    refine ⟨H, ?_, ?_⟩
    · intro f g _ _
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨c, hc, hfg⟩
        cases hf : H f
        · exact Bool.false_le _
        · have hunb : ∀ B, ∃ n, B < f n := of_decide_eq_true hf
          have hgunb : ∀ B, ∃ n, B < g n := by
            intro B
            rcases hunb (c * B + c) with ⟨n, hn⟩
            refine ⟨c * n + c, ?_⟩
            have := hfg n
            by_contra hle
            push_neg at hle
            nlinarith
          have hg : H g = true := decide_eq_true hgunb
          rw [hg]
      · have key : (∀ B : ℕ, ∃ n, B < (f.pointwiseMax g) n) ↔
            ((∀ B : ℕ, ∃ n, B < f n) ∨ (∀ B : ℕ, ∃ n, B < g n)) := by
          constructor
          · intro hunb
            by_contra hnot
            push_neg at hnot
            rcases hnot with ⟨⟨B1, hB1⟩, ⟨B2, hB2⟩⟩
            rcases hunb (max B1 B2) with ⟨n, hn⟩
            have hn' : max B1 B2 < max (f n) (g n) := hn
            have h1 := hB1 n
            have h2 := hB2 n
            omega
          · rintro (hf | hg) B
            · rcases hf B with ⟨n, hn⟩
              exact ⟨n, show B < max (f n) (g n) from lt_of_lt_of_le hn (le_max_left _ _)⟩
            · rcases hg B with ⟨n, hn⟩
              exact ⟨n, show B < max (f n) (g n) from lt_of_lt_of_le hn (le_max_right _ _)⟩
        by_cases h1 : ∀ B : ℕ, ∃ n, B < f n
        · have e1 : H f = true := decide_eq_true h1
          have e0 : H (f.pointwiseMax g) = true := decide_eq_true (key.mpr (Or.inl h1))
          rw [e0, e1]
          cases H g <;> first | rfl | decide
        · have e1 : H f = false := decide_eq_false h1
          by_cases h2 : ∀ B : ℕ, ∃ n, B < g n
          · have e2 : H g = true := decide_eq_true h2
            have e0 : H (f.pointwiseMax g) = true := decide_eq_true (key.mpr (Or.inr h2))
            rw [e0, e1, e2]
            first | rfl | decide
          · have e2 : H g = false := decide_eq_false h2
            have e0 : H (f.pointwiseMax g) = false :=
              decide_eq_false (fun h => (key.mp h).elim h1 h2)
            rw [e0, e1, e2]
            first | rfl | decide
      · have key : (∀ B : ℕ, ∃ n, B < (f.pointwiseMin g) n) ↔
            ((∀ B : ℕ, ∃ n, B < f n) ∧ (∀ B : ℕ, ∃ n, B < g n)) := by
          constructor
          · intro hunb
            constructor
            · intro B
              rcases hunb B with ⟨n, hn⟩
              have hn' : B < min (f n) (g n) := hn
              exact ⟨n, lt_of_lt_of_le hn' (min_le_left _ _)⟩
            · intro B
              rcases hunb B with ⟨n, hn⟩
              have hn' : B < min (f n) (g n) := hn
              exact ⟨n, lt_of_lt_of_le hn' (min_le_right _ _)⟩
          · rintro ⟨hf, hg⟩ B
            rcases hf B with ⟨n1, hn1⟩
            rcases hg B with ⟨n2, hn2⟩
            refine ⟨max n1 n2, ?_⟩
            show B < min (f (max n1 n2)) (g (max n1 n2))
            exact lt_min (lt_of_lt_of_le hn1 (f.mono (le_max_left _ _)))
              (lt_of_lt_of_le hn2 (g.mono (le_max_right _ _)))
        by_cases h1 : ∀ B : ℕ, ∃ n, B < f n
        · have e1 : H f = true := decide_eq_true h1
          by_cases h2 : ∀ B : ℕ, ∃ n, B < g n
          · have e2 : H g = true := decide_eq_true h2
            have e0 : H (f.pointwiseMin g) = true := decide_eq_true (key.mpr ⟨h1, h2⟩)
            rw [e0, e1, e2]
            first | rfl | decide
          · have e2 : H g = false := decide_eq_false h2
            have e0 : H (f.pointwiseMin g) = false :=
              decide_eq_false (fun h => h2 (key.mp h).2)
            rw [e0, e1, e2]
            first | rfl | decide
        · have e1 : H f = false := decide_eq_false h1
          have e0 : H (f.pointwiseMin g) = false :=
            decide_eq_false (fun h => h1 (key.mp h).1)
          rw [e0, e1]
          cases H g <;> first | rfl | decide
    · intro b
      cases b
      · refine ⟨⟨fun _ => 0, fun _ _ _ => le_rfl⟩,
          affineLE_of_le (fun _ => Nat.zero_le _) (fun _ _ h => Nat.pow_le_pow_right (by omega) h), ?_⟩
        simp only [H, decide_eq_false_iff_not]
        push_neg
        exact ⟨0, fun _ => le_rfl⟩
      · refine ⟨⟨fun n => n, fun _ _ h => h⟩,
          affineLE_of_le nat_le_two_pow (fun _ _ h => Nat.pow_le_pow_right (by omega) h), ?_⟩
        simp only [H, decide_eq_true_eq]
        intro B
        exact ⟨B + 1, by omega⟩
  · intro L _ H hH
    let f := stepRate true
    let g := stepRate false
    have hf : below f := stepRate_below true
    have hg : below g := stepRate_below false
    have hfg : ¬ AffineLE f g := stepRate_incomparable true false (by decide)
    have hgf : ¬ AffineLE g f := stepRate_incomparable false true (by decide)
    let m := f.pointwiseMin g
    have hmf : AffineLE m f := affineLE_of_le (fun n => min_le_left _ _) f.mono
    have hmg : AffineLE m g := affineLE_of_le (fun n => min_le_right _ _) g.mono
    have hm : below m := below_of_affineLE hmf hf
    have hmin : H m = min (H f) (H g) := (hH f g hf hg).2.2
    rcases le_total (H f) (H g) with hle | hle
    · refine ⟨m, f, hm, hf, hmf, ?_, by rw [hmin, min_eq_left hle]⟩
      intro hfm
      exact hfg (affineLE_trans hfm hmg g.mono)
    · refine ⟨m, g, hm, hg, hmg, ?_, by rw [hmin, min_eq_right hle]⟩
      intro hgm
      exact hgf (affineLE_trans hgm hmf f.mono)

/-! ### Part 4: DehnDescription -/

open GrowthInterval.Dehn GrowthInterval.Dehn.FiniteTable

lemma filling_mul {α : Type*} {R : Set (FreeGroup α)} {x y : FreeGroup α} {m n : ℕ}
    (hx : Filling R x m) (hy : Filling R y n) : Filling R (x * y) (m + n) := by
  induction hx with
  | empty => simpa using hy
  | @cons g' k' u r b hr tail ih =>
    have h1 : (u * (if b then r else r⁻¹) * u⁻¹ * g') * y =
        u * (if b then r else r⁻¹) * u⁻¹ * (g' * y) := by group
    rw [h1, Nat.succ_add]
    exact Filling.cons u r b hr ih

lemma filling_conj {α : Type*} {R : Set (FreeGroup α)} {x : FreeGroup α} {m : ℕ}
    (w : FreeGroup α) (hx : Filling R x m) : Filling R (w * x * w⁻¹) m := by
  induction hx with
  | empty => simpa using Filling.empty
  | @cons g' k' u r b hr tail ih =>
    have h1 : w * (u * (if b then r else r⁻¹) * u⁻¹ * g') * w⁻¹ =
        (w * u) * (if b then r else r⁻¹) * (w * u)⁻¹ * (w * g' * w⁻¹) := by group
    rw [h1]
    exact Filling.cons (w * u) r b hr ih

lemma filling_inv {α : Type*} {R : Set (FreeGroup α)} {x : FreeGroup α} {m : ℕ}
    (hx : Filling R x m) : Filling R x⁻¹ m := by
  induction hx with
  | empty => simpa using Filling.empty
  | @cons g' k' u r b hr tail ih =>
    have h1 : (u * (if b then r else r⁻¹) * u⁻¹ * g')⁻¹ =
        g'⁻¹ * (u * (if !b then r else r⁻¹) * u⁻¹ * 1) := by
      cases b <;> simp [mul_assoc]
    rw [h1]
    exact filling_mul ih (Filling.cons u r (!b) hr Filling.empty)

lemma presentedGroup_mk_eq_one_iff_filling {α : Type*} (R : Set (FreeGroup α)) (x : FreeGroup α) :
    PresentedGroup.mk R x = 1 ↔ ∃ m, Filling R x m := by
  constructor
  · intro hx
    have hmem : x ∈ Subgroup.normalClosure R := PresentedGroup.mk_eq_one_iff.mp hx
    let N : Subgroup (FreeGroup α) := {
      carrier := {g | ∃ m, Filling R g m}
      one_mem' := ⟨0, Filling.empty⟩
      mul_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ => ⟨m + n, filling_mul hm hn⟩
      inv_mem' := fun ⟨m, hm⟩ => ⟨m, filling_inv hm⟩
    }
    haveI hnorm : N.Normal := ⟨fun g ⟨m, hm⟩ w => ⟨m, filling_conj w hm⟩⟩
    have hsub : Subgroup.normalClosure R ≤ N := by
      apply Subgroup.normalClosure_le_normal
      intro r hr
      show ∃ m, Filling R r m
      refine ⟨1, ?_⟩
      have h1 : r = 1 * (if true then r else r⁻¹) * 1⁻¹ * 1 := by simp
      rw [h1]
      exact Filling.cons 1 r true hr Filling.empty
    exact hsub hmem
  · rintro ⟨m, hm⟩
    induction hm with
    | empty => simp
    | cons u r b hr tail ih =>
      simp only [map_mul, map_inv]
      have hrm : PresentedGroup.mk R r = 1 :=
        PresentedGroup.one_of_mem hr
      cases b <;> simp [hrm, ih]

lemma filling_map {α β : Type*} (f : α → β) {R : Set (FreeGroup α)} {x : FreeGroup α} {m : ℕ}
    (hx : Filling R x m) : Filling (FreeGroup.map f '' R) (FreeGroup.map f x) m := by
  induction hx with
  | empty => simpa using Filling.empty
  | @cons g' k' u r b hr tail ih =>
    have h1 : FreeGroup.map f (u * (if b then r else r⁻¹) * u⁻¹ * g') =
        FreeGroup.map f u * (if b then FreeGroup.map f r else (FreeGroup.map f r)⁻¹) *
          (FreeGroup.map f u)⁻¹ * FreeGroup.map f g' := by
      cases b <;> simp [map_mul, map_inv]
    rw [h1]
    exact Filling.cons (FreeGroup.map f u) (FreeGroup.map f r) b ⟨r, hr, rfl⟩ ih

def relOf {d : ℕ} (S : Word d → Bool) : Set (FreeGroup (Fin d)) :=
  {r | ∃ w, S w = true ∧ FreeGroup.mk w = r}

lemma filling_relOf_iff {d : ℕ} (S : Word d → Bool) (g : FreeGroup (Fin d)) (m : ℕ) :
    Filling (relOf S) g m ↔ ∃ cs : Certificate d, allowed S cs = true ∧ evaluate cs = g ∧ cs.length = m := by
  constructor
  · intro h
    induction h with
    | empty => exact ⟨[], rfl, rfl, rfl⟩
    | cons u r b hr tail ih =>
      rcases hr with ⟨rw, hrw, rfl⟩
      rcases ih with ⟨cs, hal, hev, hlen⟩
      refine ⟨(FreeGroup.toWord u, rw, b) :: cs, ?_, ?_, by simp [hlen]⟩
      · simp only [allowed, List.all_cons, hrw, Bool.true_and]
        exact hal
      · simp [evaluate, FreeGroup.mk_toWord, hev]
  · rintro ⟨cs, hal, hev, hlen⟩
    induction cs generalizing g m with
    | nil =>
      subst hev; subst hlen; exact Filling.empty
    | cons hd tl ih =>
      rcases hd with ⟨u, r, b⟩
      simp only [allowed, List.all_cons, Bool.and_eq_true] at hal
      subst hev; subst hlen
      exact Filling.cons (FreeGroup.mk u) (FreeGroup.mk r) b ⟨r, hal.1, rfl⟩
        (ih (evaluate tl) tl.length hal.2 rfl rfl)

lemma certified_iff_mk_eq_one {d : ℕ} (S : Word d → Bool) (g : FreeGroup (Fin d)) :
    Certified S g ↔ PresentedGroup.mk (relOf S) g = 1 := by
  rw [presentedGroup_mk_eq_one_iff_filling]
  constructor
  · rintro ⟨cs, hal, hev⟩
    exact ⟨cs.length, (filling_relOf_iff S g cs.length).mpr ⟨cs, hal, hev, rfl⟩⟩
  · rintro ⟨m, hm⟩
    rcases (filling_relOf_iff S g m).mp hm with ⟨cs, hal, hev, _⟩
    exact ⟨cs, hal, hev⟩

lemma mem_words_iff {d : ℕ} (n : ℕ) (w : Word d) : w ∈ words d n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero =>
    simp [words]
  | succ n ih =>
    simp only [words, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image]
    cases w with
    | nil => simp
    | cons a tl =>
      simp only [List.cons_ne_nil, false_or, List.cons.injEq, List.length_cons]
      constructor
      · rintro ⟨a', tl', htl', rfl, rfl⟩
        have := (ih tl').mp htl'
        omega
      · intro hlen
        exact ⟨a, tl, (ih tl).mpr (by omega), rfl, rfl⟩

lemma isDehnFunction_unique {α : Type*} {R : Set (FreeGroup α)} {g1 g2 : ℕ → ℕ}
    (h1 : IsDehnFunction R g1) (h2 : IsDehnFunction R g2) : g1 = g2 := by
  funext n
  apply le_antisymm
  · exact (h1 n (g2 n)).mpr ((h2 n (g2 n)).mp le_rfl)
  · exact (h2 n (g1 n)).mpr ((h1 n (g1 n)).mp le_rfl)

lemma mem_testCode {d : ℕ} (S : Word d → Bool) (w : Word d) (j y : ℕ) :
    y ∈ testCode S w j ↔ ∃ cs : Certificate d, Encodable.decode j = some cs ∧
      allowed S cs = true ∧ evaluate cs = FreeGroup.mk w ∧ y = cs.length := by
  unfold testCode
  cases hdec : Encodable.decode (α := Certificate d) j with
  | none => simp
  | some cs =>
    constructor
    · intro hy
      change y ∈ (if allowed S cs = true ∧ evaluate cs = FreeGroup.mk w then {cs.length} else ∅) at hy
      split_ifs at hy with hc
      · exact ⟨cs, rfl, hc.1, hc.2, Finset.mem_singleton.mp hy⟩
      · exact absurd hy (Finset.notMem_empty _)
    · rintro ⟨cs', hcs', h1, h2, h3⟩
      have e : cs' = cs := (Option.some.inj hcs').symm
      rw [e] at h1 h2 h3
      change y ∈ (if allowed S cs = true ∧ evaluate cs = FreeGroup.mk w then {cs.length} else ∅)
      rw [if_pos ⟨h1, h2⟩]
      exact Finset.mem_singleton.mpr h3

lemma table_stabilizes {d : ℕ} (S : Word d → Bool) :
    ∃ g : Rate, IsDehnFunction (relOf S) g ∧ ∀ n, ∃ T, ∀ t ≥ T, table S n t = g n := by
  classical
  let area : Word d → ℕ := fun w =>
    if h : ∃ m, Filling (relOf S) (FreeGroup.mk w) m then Nat.find h else 0
  have harea_spec : ∀ w : Word d, PresentedGroup.mk (relOf S) (FreeGroup.mk w) = 1 →
      Filling (relOf S) (FreeGroup.mk w) (area w) ∧
      ∀ m, Filling (relOf S) (FreeGroup.mk w) m → area w ≤ m := by
    intro w hw
    have hex : ∃ m, Filling (relOf S) (FreeGroup.mk w) m :=
      (presentedGroup_mk_eq_one_iff_filling _ _).mp hw
    dsimp [area]
    rw [dif_pos hex]
    exact ⟨Nat.find_spec hex, fun m hm => Nat.find_min' hex hm⟩
  let gfun : ℕ → ℕ := fun n => (words d n).sup area
  have hgmono : Monotone gfun := by
    intro a b hab
    apply Finset.sup_mono
    intro w hw
    rw [mem_words_iff] at hw ⊢
    exact le_trans hw hab
  let g : Rate := ⟨gfun, hgmono⟩
  have hdehn : IsDehnFunction (relOf S) g := by
    intro n k
    constructor
    · intro hle w hwlen hw1
      have hmem : w ∈ words d n := (mem_words_iff n w).mpr hwlen
      have ha : area w ≤ g n := Finset.le_sup (f := area) hmem
      exact ⟨area w, le_trans ha hle, (harea_spec w hw1).1⟩
    · intro hall
      dsimp [g, gfun]
      apply Finset.sup_le
      intro w hw
      have hwlen : w.length ≤ n := (mem_words_iff n w).mp hw
      by_cases hw1 : PresentedGroup.mk (relOf S) (FreeGroup.mk w) = 1
      · rcases hall w hwlen hw1 with ⟨m, hmk, hm⟩
        exact le_trans ((harea_spec w hw1).2 m hm) hmk
      · have hno : ¬ ∃ m, Filling (relOf S) (FreeGroup.mk w) m := fun h =>
          hw1 ((presentedGroup_mk_eq_one_iff_filling _ _).mpr h)
        dsimp [area]; rw [dif_neg hno]; exact Nat.zero_le k
  refine ⟨g, hdehn, fun n => ?_⟩
  have hw_stab : ∀ w : Word d, ∃ T, ∀ t ≥ T, stageCost S w t = area w := by
    intro w
    by_cases hw1 : PresentedGroup.mk (relOf S) (FreeGroup.mk w) = 1
    · have hfill := (harea_spec w hw1).1
      rcases (filling_relOf_iff S (FreeGroup.mk w) (area w)).mp hfill with ⟨cs, hal, hev, hlen⟩
      refine ⟨Encodable.encode cs + 1, fun t ht => ?_⟩
      have hmem : area w ∈ costs S w t := by
        unfold costs
        rw [Finset.mem_biUnion]
        exact ⟨Encodable.encode cs, Finset.mem_range.mpr (by omega),
          (mem_testCode S w _ _).mpr ⟨cs, Encodable.encodek cs, hal, hev, hlen.symm⟩⟩
      have hne : (costs S w t).Nonempty := ⟨area w, hmem⟩
      unfold stageCost
      rw [dif_pos hne]
      apply le_antisymm
      · exact Finset.min'_le _ _ hmem
      · rw [Finset.le_min'_iff]
        intro y hy
        unfold costs at hy
        rw [Finset.mem_biUnion] at hy
        rcases hy with ⟨j, _, hj⟩
        rcases (mem_testCode S w j y).mp hj with ⟨cs', _, hc1, hc2, rfl⟩
        exact (harea_spec w hw1).2 cs'.length
          ((filling_relOf_iff S (FreeGroup.mk w) cs'.length).mpr ⟨cs', hc1, hc2, rfl⟩)
    · refine ⟨0, fun t _ => ?_⟩
      have hemp : costs S w t = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        unfold costs at hy
        rw [Finset.mem_biUnion] at hy
        rcases hy with ⟨j, _, hj⟩
        rcases (mem_testCode S w j y).mp hj with ⟨cs', _, hc1, hc2, _⟩
        exact hw1 ((presentedGroup_mk_eq_one_iff_filling _ _).mpr
          ⟨cs'.length, (filling_relOf_iff S (FreeGroup.mk w) cs'.length).mpr ⟨cs', hc1, hc2, rfl⟩⟩)
      unfold stageCost
      have hnotne : ¬ (costs S w t).Nonempty := by simp [hemp]
      rw [dif_neg hnotne]
      have hno : ¬ ∃ m, Filling (relOf S) (FreeGroup.mk w) m := fun h =>
        hw1 ((presentedGroup_mk_eq_one_iff_filling _ _).mpr h)
      dsimp [area]; rw [dif_neg hno]
  choose Tw hTw using hw_stab
  refine ⟨(words d n).sup Tw, fun t ht => ?_⟩
  unfold table
  dsimp [g, gfun]
  apply Finset.sup_congr rfl
  intro w hw
  exact hTw w t (le_trans (Finset.le_sup (f := Tw) hw) ht)

lemma matches_table_iff {d : ℕ} (S : Word d → Bool) (f : Rate) :
    Matches f (table S) ↔ ∃ g : Rate, IsDehnFunction (relOf S) g ∧ Equivalent g f := by
  rcases table_stabilizes S with ⟨g, hdehn, hstab⟩
  constructor
  · rintro ⟨a, b, ha, hb, hM⟩
    refine ⟨g, hdehn, ⟨b, hb, fun n => ?_⟩, ⟨a, ha, fun n => ?_⟩⟩
    · rcases hM n with ⟨T1, hT1⟩
      rcases hstab n with ⟨T2, hT2⟩
      have h1 := (hT1 (max T1 T2) (le_max_left _ _)).2
      rw [hT2 (max T1 T2) (le_max_right _ _)] at h1
      exact h1
    · rcases hM n with ⟨T1, hT1⟩
      rcases hstab (a * n + a) with ⟨T2, hT2⟩
      have h1 := (hT1 (max T1 T2) (le_max_left _ _)).1
      rw [hT2 (max T1 T2) (le_max_right _ _)] at h1
      exact h1
  · rintro ⟨g', hdehn', ⟨b, hb, hgf⟩, ⟨a, ha, hfg⟩⟩
    have hgg' : g'.toFun = g.toFun := isDehnFunction_unique hdehn' hdehn
    refine ⟨a, b, ha, hb, fun n => ?_⟩
    rcases hstab (a * n + a) with ⟨T1, hT1⟩
    rcases hstab n with ⟨T2, hT2⟩
    refine ⟨max T1 T2, fun t ht => ⟨?_, ?_⟩⟩
    · rw [hT1 t (le_trans (le_max_left _ _) ht), ← hgg']
      exact hfg n
    · rw [hT2 t (le_trans (le_max_right _ _) ht), ← hgg']
      exact hgf n

lemma isFinitelyPresented_iff_finiteQuotientCode {α : Type*} (R : Set (FreeGroup α)) :
    Group.IsFinitelyPresented (PresentedGroup R) ↔
      FiniteQuotientCode (fun w : List (α × Bool) => PresentedGroup.mk R (FreeGroup.mk w) = 1) := by
  classical
  constructor
  · intro hfp
    rcases @Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (PresentedGroup R) _ hfp with
      ⟨m, s, hs, ⟨e⟩⟩
    let L : List (Word m) := hs.toFinset.toList.map FreeGroup.toWord
    have hrelL : relOf (listOracle L) = s := by
      ext r
      simp only [relOf, listOracle, decide_eq_true_eq, L, List.mem_map, Finset.mem_toList,
        Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      constructor
      · rintro ⟨w, ⟨r', hr', rfl⟩, rfl⟩
        simpa [FreeGroup.mk_toWord] using hr'
      · intro hr
        exact ⟨FreeGroup.toWord r, ⟨r, hr, rfl⟩, FreeGroup.mk_toWord⟩
    have hsurj_s : Function.Surjective (PresentedGroup.mk s) := PresentedGroup.mk_surjective s
    choose liftF hliftF using fun a : α => hsurj_s (e (PresentedGroup.mk R (FreeGroup.of a)))
    let F : α → Word m := fun a => FreeGroup.toWord (liftF a)
    have hhom : (PresentedGroup.mk s).comp (substitution F) =
        (e : PresentedGroup R →* PresentedGroup s).comp (PresentedGroup.mk R) := by
      apply FreeGroup.ext_hom
      intro a
      simp only [MonoidHom.comp_apply, substitution, FreeGroup.lift_apply_of, F, FreeGroup.mk_toWord]
      exact hliftF a
    refine ⟨m, L, F, ?_, ?_⟩
    · intro w
      rw [certified_iff_mk_eq_one, hrelL]
      have h1 : PresentedGroup.mk s (substitution F (FreeGroup.mk w)) =
          e (PresentedGroup.mk R (FreeGroup.mk w)) :=
        DFunLike.congr_fun hhom (FreeGroup.mk w)
      rw [h1]
      exact (map_eq_one_iff e e.injective).symm
    · intro z
      rcases PresentedGroup.mk_surjective R (e.symm (PresentedGroup.mk s (FreeGroup.mk z))) with ⟨g, hg⟩
      refine ⟨FreeGroup.toWord g, ?_⟩
      rw [certified_iff_mk_eq_one, hrelL, FreeGroup.mk_toWord, map_mul, map_inv]
      have h1 : PresentedGroup.mk s (substitution F g) = e (PresentedGroup.mk R g) :=
        DFunLike.congr_fun hhom g
      rw [h1, hg, MulEquiv.apply_symm_apply, mul_inv_cancel]
  · rintro ⟨m, L, F, hker, hsurj⟩
    let s : Set (FreeGroup (Fin m)) := relOf (listOracle L)
    have hs_fin : s.Finite := by
      have hsub : s ⊆ FreeGroup.mk '' (L.toFinset : Set (Word m)) := by
        rintro r ⟨w, hw, rfl⟩
        simp only [listOracle, decide_eq_true_eq] at hw
        exact ⟨w, List.mem_toFinset.mpr hw, rfl⟩
      exact (L.toFinset.finite_toSet.image _).subset hsub
    haveI : Finite s := hs_fin.to_subtype
    let φ : FreeGroup α →* PresentedGroup s := (PresentedGroup.mk s).comp (substitution F)
    have hN : Subgroup.normalClosure R ≤ φ.ker := by
      apply Subgroup.normalClosure_le_normal
      intro r hr
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      show PresentedGroup.mk s (substitution F r) = 1
      have hmk : PresentedGroup.mk R (FreeGroup.mk (FreeGroup.toWord r)) = 1 := by
        rw [FreeGroup.mk_toWord]
        exact PresentedGroup.one_of_mem hr
      have hc := (hker (FreeGroup.toWord r)).mp hmk
      rw [FreeGroup.mk_toWord] at hc
      exact (certified_iff_mk_eq_one (listOracle L) (substitution F r)).mp hc
    let ψ : PresentedGroup R →* PresentedGroup s := QuotientGroup.lift (Subgroup.normalClosure R) φ hN
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_one]
      intro x hx
      rcases PresentedGroup.mk_surjective R x with ⟨g, rfl⟩
      have h1 : PresentedGroup.mk s (substitution F g) = 1 := hx
      have hc : Certified (listOracle L) (substitution F (FreeGroup.mk (FreeGroup.toWord g))) := by
        rw [FreeGroup.mk_toWord]
        exact (certified_iff_mk_eq_one (listOracle L) (substitution F g)).mpr h1
      have h2 : PresentedGroup.mk R (FreeGroup.mk (FreeGroup.toWord g)) = 1 :=
        (hker (FreeGroup.toWord g)).mpr hc
      rwa [FreeGroup.mk_toWord] at h2
    have hψ_surj : Function.Surjective ψ := by
      intro y
      rcases PresentedGroup.mk_surjective s y with ⟨g, rfl⟩
      rcases hsurj (FreeGroup.toWord g) with ⟨w, hw⟩
      refine ⟨PresentedGroup.mk R (FreeGroup.mk w), ?_⟩
      have h1 := (certified_iff_mk_eq_one (listOracle L) _).mp hw
      rw [FreeGroup.mk_toWord, map_mul, map_inv, mul_inv_eq_one] at h1
      exact h1
    let iso : PresentedGroup R ≃* PresentedGroup s := MulEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
    exact Group.IsFinitelyPresented.equiv iso.symm

def relOfCount (S : CountableAlphabet.Words ℕ → Bool) : Set (FreeGroup ℕ) :=
  {r | ∃ w, S w = true ∧ FreeGroup.mk w = r}

lemma trace_filling (S : CountableAlphabet.Words ℕ → Bool) :
    ∀ t : CountableAlphabet.Trace, (t.all fun p => S p.2.1) = true →
      Filling (relOfCount S) (CountableAlphabet.value t) t.length
  | [], _ => Filling.empty
  | (u, r, b) :: tl, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact Filling.cons (FreeGroup.mk u) (FreeGroup.mk r) b ⟨r, h.1, rfl⟩ (trace_filling S tl h.2)

lemma reports_iff_filling (S : CountableAlphabet.Words ℕ → Bool) (w : CountableAlphabet.Words ℕ) (k : ℕ) :
    CountableAlphabet.reports S w k ↔ Filling (relOfCount S) (FreeGroup.mk w) k := by
  constructor
  · rintro ⟨t, hal, hev, rfl⟩
    rw [← hev]
    exact trace_filling S t hal
  · intro hfill
    have hgen : ∀ (g : FreeGroup ℕ) (k : ℕ), Filling (relOfCount S) g k →
        ∃ t : CountableAlphabet.Trace, (t.all fun p => S p.2.1) = true ∧
          CountableAlphabet.value t = g ∧ t.length = k := by
      intro g k h
      induction h with
      | empty => exact ⟨[], rfl, rfl, rfl⟩
      | cons u r b hr tail ih =>
        rcases hr with ⟨rw, hrw, rfl⟩
        rcases ih with ⟨t, hal, hev, hlen⟩
        refine ⟨(FreeGroup.toWord u, rw, b) :: t, ?_, ?_, by simp [hlen]⟩
        · simp only [List.all_cons, hrw, Bool.true_and]
          exact hal
        · simp [CountableAlphabet.value, FreeGroup.mk_toWord, hev]
    exact hgen (FreeGroup.mk w) k hfill

lemma wordTest_iff_isDehnFunction (S : CountableAlphabet.Words ℕ → Bool) (g : ℕ → ℕ) :
    CountableAlphabet.WordTest S g ↔ IsDehnFunction (relOfCount S) g := by
  unfold CountableAlphabet.WordTest IsDehnFunction
  constructor
  · rintro ⟨hup, hlow⟩ n k
    constructor
    · intro hle w hwlen hw1
      have hex : ∃ j, CountableAlphabet.reports S w j := by
        rcases (presentedGroup_mk_eq_one_iff_filling _ _).mp hw1 with ⟨j, hj⟩
        exact ⟨j, (reports_iff_filling S w j).mpr hj⟩
      rcases hup w n hwlen hex with ⟨j, hjg, hjr⟩
      exact ⟨j, le_trans hjg hle, (reports_iff_filling S w j).mp hjr⟩
    · intro hall
      by_contra hlt
      push_neg at hlt
      rcases hlow n k hlt with ⟨w, hwlen, ⟨j0, hj0⟩, hno⟩
      have hw1 : PresentedGroup.mk (relOfCount S) (FreeGroup.mk w) = 1 :=
        (presentedGroup_mk_eq_one_iff_filling _ _).mpr ⟨j0, (reports_iff_filling S w j0).mp hj0⟩
      rcases hall w hwlen hw1 with ⟨m, hmk, hm⟩
      exact hno m hmk ((reports_iff_filling S w m).mpr hm)
  · intro hdehn
    constructor
    · intro w n hwlen ⟨j0, hj0⟩
      have hw1 : PresentedGroup.mk (relOfCount S) (FreeGroup.mk w) = 1 :=
        (presentedGroup_mk_eq_one_iff_filling _ _).mpr ⟨j0, (reports_iff_filling S w j0).mp hj0⟩
      rcases (hdehn n (g n)).mp le_rfl w hwlen hw1 with ⟨m, hmg, hm⟩
      exact ⟨m, hmg, (reports_iff_filling S w m).mpr hm⟩
    · intro n k hlt
      have hnot : ¬ g n ≤ k := by omega
      rw [hdehn n k] at hnot
      push_neg at hnot
      rcases hnot with ⟨w, hwlen, hw1, hno⟩
      rcases (presentedGroup_mk_eq_one_iff_filling _ _).mp hw1 with ⟨j0, hj0⟩
      exact ⟨w, hwlen, ⟨j0, (reports_iff_filling S w j0).mpr hj0⟩,
        fun j hjk hjr => hno j hjk ((reports_iff_filling S w j).mp hjr)⟩

lemma map_symm_map {α β : Type*} (e : α ≃ β) (x : FreeGroup α) :
    FreeGroup.map e.symm (FreeGroup.map e x) = x := by
  have h : (FreeGroup.map e.symm).comp (FreeGroup.map e) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro a
    simp
  exact DFunLike.congr_fun h x

lemma isDehnFunction_equiv {α β : Type*} (e : α ≃ β) (R : Set (FreeGroup α)) (g : ℕ → ℕ)
    (h : IsDehnFunction R g) : IsDehnFunction (FreeGroup.map e '' R) g := by
  have hfill_iff : ∀ (x : FreeGroup α) (m : ℕ),
      Filling (FreeGroup.map e '' R) (FreeGroup.map e x) m ↔ Filling R x m := by
    intro x m
    constructor
    · intro hm
      have h2 := filling_map e.symm hm
      have hR : FreeGroup.map e.symm '' (FreeGroup.map e '' R) = R := by
        ext r
        constructor
        · rintro ⟨_, ⟨r', hr', rfl⟩, rfl⟩
          rw [map_symm_map]; exact hr'
        · intro hr
          exact ⟨FreeGroup.map e r, ⟨r, hr, rfl⟩, map_symm_map e r⟩
      have hx : FreeGroup.map e.symm (FreeGroup.map e x) = x := map_symm_map e x
      rwa [hR, hx] at h2
    · exact filling_map e
  intro n k
  rw [h n k]
  constructor
  · intro hall w hwlen hw1
    let w' : List (α × Bool) := w.map fun p => (e.symm p.1, p.2)
    have hmap : FreeGroup.map e (FreeGroup.mk w') = FreeGroup.mk w := by
      rw [FreeGroup.map.mk]
      congr 1
      simp [w', List.map_map, Function.comp_def]
    rw [← hmap] at hw1 ⊢
    rw [presentedGroup_mk_eq_one_iff_filling] at hw1
    rcases hw1 with ⟨m0, hm0⟩
    have hw1' : PresentedGroup.mk R (FreeGroup.mk w') = 1 :=
      (presentedGroup_mk_eq_one_iff_filling R _).mpr ⟨m0, (hfill_iff _ m0).mp hm0⟩
    rcases hall w' (by simpa [w'] using hwlen) hw1' with ⟨m, hmk, hm⟩
    exact ⟨m, hmk, (hfill_iff _ m).mpr hm⟩
  · intro hall w hwlen hw1
    let w' : List (β × Bool) := w.map fun p => (e p.1, p.2)
    have hmap : FreeGroup.map e (FreeGroup.mk w) = FreeGroup.mk w' := by
      rw [FreeGroup.map.mk]
    rw [presentedGroup_mk_eq_one_iff_filling] at hw1
    rcases hw1 with ⟨m0, hm0⟩
    have hw1' : PresentedGroup.mk (FreeGroup.map e '' R) (FreeGroup.mk w') = 1 :=
      (presentedGroup_mk_eq_one_iff_filling _ _).mpr ⟨m0, hmap ▸ (hfill_iff _ m0).mpr hm0⟩
    rcases hall w' (by simpa [w'] using hwlen) hw1' with ⟨m, hmk, hm⟩
    rw [← hmap] at hm
    exact ⟨m, hmk, (hfill_iff _ m).mp hm⟩

lemma presentedGroup_equiv_of_equiv {α β : Type*} (e : α ≃ β) (R : Set (FreeGroup α)) :
    Nonempty (PresentedGroup R ≃* PresentedGroup (FreeGroup.map e '' R)) :=
  ⟨PresentedGroup.equivPresentedGroup R e⟩

lemma substitution_comp_map {α β : Type*} {m : ℕ} (f : α → β) (F : β → Word m) (x : FreeGroup α) :
    substitution (fun a => F (f a)) x = substitution F (FreeGroup.map f x) := by
  have hcomp : substitution (fun a => F (f a)) = (substitution F).comp (FreeGroup.map f) := by
    apply FreeGroup.ext_hom
    intro a
    simp [substitution, MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of]
  exact DFunLike.congr_fun hcomp x

lemma support_word_subset {α : Type*} [DecidableEq α] {A : Set α} (x : FreeGroup α)
    (hx : ∀ p ∈ FreeGroup.toWord x, p.1 ∈ A) :
    ∃ y : FreeGroup A, FreeGroup.map Subtype.val y = x := by
  let w : List (A × Bool) := (FreeGroup.toWord x).attach.map fun p => (⟨p.1.1, hx p.1 p.2⟩, p.1.2)
  refine ⟨FreeGroup.mk w, ?_⟩
  rw [FreeGroup.map.mk]
  have hmap : w.map (fun p => (p.1.1, p.2)) = FreeGroup.toWord x := by
    show List.map (fun p : A × Bool => (p.1.1, p.2)) ((FreeGroup.toWord x).attach.map
      fun p => ((⟨p.1.1, hx p.1 p.2⟩ : A), p.1.2)) = FreeGroup.toWord x
    rw [List.map_map]
    exact List.attach_map_subtype_val (FreeGroup.toWord x)
  rw [hmap, FreeGroup.mk_toWord]

lemma filling_to_trace {α : Type*} {R : Set (FreeGroup α)} {x : FreeGroup α} {m : ℕ}
    (hm : Filling R x m) :
    ∃ tr : List (FreeGroup α × FreeGroup α × Bool),
      (∀ p ∈ tr, p.2.1 ∈ R) ∧
      (tr.foldr (fun p acc => p.1 * (if p.2.2 then p.2.1 else p.2.1⁻¹) * p.1⁻¹ * acc) 1 = x) ∧
      tr.length = m := by
  induction hm with
  | empty => exact ⟨[], by simp, rfl, rfl⟩
  | cons u r b hr tail ih =>
    rcases ih with ⟨tr, htr, hev, hlen⟩
    exact ⟨(u, r, b) :: tr, by intro p hp; rcases List.mem_cons.mp hp with rfl | hp; exact hr; exact htr p hp,
      by simp only [List.foldr_cons, hev], by simp [hlen]⟩

lemma word_gens_countable {α : Type*} (w : List (α × Bool)) :
    ({a : α | ∃ b, (a, b) ∈ w} : Set α).Countable := by
  have hsub : {a : α | ∃ b, (a, b) ∈ w} ⊆ Prod.fst '' {p | p ∈ w} := by
    rintro a ⟨b, hb⟩; exact ⟨(a, b), hb, rfl⟩
  exact (((List.finite_toSet w).image Prod.fst).subset hsub).countable

lemma countable_reduction {α : Type} (R : Set (FreeGroup α)) (g : Rate)
    (hdehn : IsDehnFunction R g)
    (hfp_opt : Prop) (hfp : hfp_opt → Group.IsFinitelyPresented (PresentedGroup R)) :
    ∃ (β : Type) (_ : Countable β) (R' : Set (FreeGroup β)),
      IsDehnFunction R' g ∧ (hfp_opt → Group.IsFinitelyPresented (PresentedGroup R')) := by
  classical
  let fgSupp : FreeGroup α → Set α := fun x => {a | ∃ b, (a, b) ∈ FreeGroup.toWord x}
  have hfgSupp_cnt : ∀ x, (fgSupp x).Countable := fun x =>
    word_gens_countable (FreeGroup.toWord x)
  have hwit_ex : ∀ n k, k < g n →
      ∃ w : List (α × Bool), w.length ≤ n ∧ PresentedGroup.mk R (FreeGroup.mk w) = 1 ∧
        ∀ m ≤ k, ¬ Filling R (FreeGroup.mk w) m := by
    intro n k hlt
    have hnot : ¬ g n ≤ k := by omega
    rw [hdehn n k] at hnot
    push_neg at hnot
    exact hnot
  let witW : (n k : ℕ) → k < g n → List (α × Bool) :=
    fun n k h => Classical.choose (hwit_ex n k h)
  let baseFP : Set α :=
    if h : hfp_opt then
      let fqc := (isFinitelyPresented_iff_finiteQuotientCode R).mp (hfp h)
      let m := Classical.choose fqc
      let L := Classical.choose (Classical.choose_spec fqc)
      let F := Classical.choose (Classical.choose_spec (Classical.choose_spec fqc))
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec fqc))
      ⋃ z : Word m, {a | ∃ b, (a, b) ∈ Classical.choose (hspec.2 z)}
    else ∅
  have hbaseFP_cnt : baseFP.Countable := by
    dsimp [baseFP]
    split_ifs with h
    · exact Set.countable_iUnion fun z => word_gens_countable _
    · exact Set.countable_empty
  let A0 : Set α :=
    (⋃ (n : ℕ) (k : ℕ) (h : k < g n), {a | ∃ b, (a, b) ∈ witW n k h}) ∪ baseFP
  have hA0_cnt : A0.Countable :=
    (Set.countable_iUnion fun n => Set.countable_iUnion fun k =>
      Set.countable_iUnion fun h => word_gens_countable _).union hbaseFP_cnt
  let fillTrace : FreeGroup α → List (FreeGroup α × FreeGroup α × Bool) := fun x =>
    if h : ∃ m, Filling R x m then
      Classical.choose (filling_to_trace (Nat.find_spec h))
    else []
  let traceGens : FreeGroup α → Set α := fun x =>
    ⋃ p ∈ fillTrace x, fgSupp p.1 ∪ fgSupp p.2.1
  let traceRels : FreeGroup α → Set (FreeGroup α) := fun x =>
    {r | ∃ p ∈ fillTrace x, p.2.1 = r}
  let step : Set α × Set (FreeGroup α) → Set α × Set (FreeGroup α) := fun ⟨A, Rcur⟩ =>
    (A ∪ ⋃ w : List (A × Bool), traceGens (FreeGroup.mk (w.map fun p => (p.1.1, p.2))),
     Rcur ∪ ⋃ w : List (A × Bool), traceRels (FreeGroup.mk (w.map fun p => (p.1.1, p.2))))
  let seq : ℕ → Set α × Set (FreeGroup α) := Nat.rec (A0, ∅) (fun _ p => step p)
  have hseq_mono_A : Monotone (fun n => (seq n).1) :=
    monotone_nat_of_le_succ fun n => Set.subset_union_left
  have hseq_cnt : ∀ n, (seq n).1.Countable := by
    intro n
    induction n with
    | zero => exact hA0_cnt
    | succ n ih =>
      haveI : Countable (seq n).1 := ih.to_subtype
      refine ih.union (Set.countable_iUnion fun w => ?_)
      exact (List.finite_toSet _).countable.biUnion fun p _ =>
        (hfgSupp_cnt p.1).union (hfgSupp_cnt p.2.1)
  let β : Set α := ⋃ n, (seq n).1
  have hβ_cnt : β.Countable := Set.countable_iUnion hseq_cnt
  haveI : Countable β := hβ_cnt.to_subtype
  let Rbig : Set (FreeGroup α) := ⋃ n, (seq n).2
  have hRbig_sub : Rbig ⊆ R := by
    rintro r hr
    rcases Set.mem_iUnion.mp hr with ⟨n, hn⟩
    induction n with
    | zero => exact False.elim hn
    | succ n ih =>
      rcases hn with hprev | hnew
      · exact ih hprev
      · rcases Set.mem_iUnion.mp hnew with ⟨w, ⟨p, hp, rfl⟩⟩
        dsimp [fillTrace] at hp
        split_ifs at hp with hex
        · exact (Classical.choose_spec (filling_to_trace (Nat.find_spec hex))).1 p hp
        · simp at hp
  let R' : Set (FreeGroup β) := FreeGroup.map Subtype.val ⁻¹' Rbig
  have hmap_R' : FreeGroup.map Subtype.val '' R' ⊆ R := by
    rintro _ ⟨r, hr, rfl⟩
    exact hRbig_sub hr
  have hfill_to : ∀ (x : FreeGroup β) (m : ℕ), Filling R' x m →
      Filling R (FreeGroup.map Subtype.val x) m := by
    intro x m hm
    induction hm with
    | empty => simpa using Filling.empty
    | @cons g' k' u r b hr tail ih =>
      have h1 : FreeGroup.map Subtype.val (u * (if b then r else r⁻¹) * u⁻¹ * g') =
          FreeGroup.map Subtype.val u *
            (if b then FreeGroup.map Subtype.val r else (FreeGroup.map Subtype.val r)⁻¹) *
            (FreeGroup.map Subtype.val u)⁻¹ * FreeGroup.map Subtype.val g' := by
        cases b <;> simp [map_mul, map_inv]
      rw [h1]
      exact Filling.cons _ _ b (hRbig_sub hr) ih
  have hfill_min : ∀ (x : FreeGroup β), (∃ m, Filling R (FreeGroup.map Subtype.val x) m) →
      ∃ m, Filling R' x m ∧ ∀ m', Filling R (FreeGroup.map Subtype.val x) m' → m ≤ m' := by
    intro x hex
    let wβ := FreeGroup.toWord x
    have hex_n : ∃ n, ∀ p ∈ wβ, p.1.1 ∈ (seq n).1 := by
      have hch : ∀ p : {p // p ∈ wβ}, ∃ n, p.1.1.1 ∈ (seq n).1 :=
        fun p => Set.mem_iUnion.mp p.1.1.2
      choose fn hfn using hch
      refine ⟨(wβ.attach.toFinset).sup fn, fun p hp => ?_⟩
      exact hseq_mono_A (Finset.le_sup (List.mem_toFinset.mpr (List.mem_attach _ ⟨p, hp⟩))) (hfn ⟨p, hp⟩)
    rcases hex_n with ⟨n, hn⟩
    let wn : List ((seq n).1 × Bool) := wβ.attach.map fun p => (⟨p.1.1.1, hn p.1 p.2⟩, p.1.2)
    have hwn : FreeGroup.mk (wn.map fun p => (p.1.1, p.2)) = FreeGroup.map Subtype.val x := by
      have h1 : wn.map (fun p => (p.1.1, p.2)) = wβ.map (fun p => (p.1.1, p.2)) := by
        dsimp [wn]; rw [List.map_map]
        simpa [Function.comp_def] using (List.attach_map_val (l := wβ) (f := fun p : β × Bool => (p.1.1, p.2)))
      rw [h1, ← FreeGroup.map.mk, FreeGroup.mk_toWord]
    let tr := fillTrace (FreeGroup.map Subtype.val x)
    have htr_spec : (∀ p ∈ tr, p.2.1 ∈ R) ∧
        (tr.foldr (fun p acc => p.1 * (if p.2.2 then p.2.1 else p.2.1⁻¹) * p.1⁻¹ * acc) 1 =
          FreeGroup.map Subtype.val x) ∧
        tr.length = Nat.find hex := by
      dsimp [tr, fillTrace]
      rw [dif_pos hex]
      exact Classical.choose_spec (filling_to_trace (Nat.find_spec hex))
    have htr_lift : ∀ l : List (FreeGroup α × FreeGroup α × Bool),
        (∀ p ∈ l, p ∈ tr) →
        ∃ y : FreeGroup β, Filling R' y l.length ∧
          FreeGroup.map Subtype.val y =
            l.foldr (fun p acc => p.1 * (if p.2.2 then p.2.1 else p.2.1⁻¹) * p.1⁻¹ * acc) 1 := by
      intro l hl
      induction l with
      | nil => exact ⟨1, Filling.empty, by simp⟩
      | cons p tl ih =>
        rcases ih (fun q hq => hl q (List.mem_cons_of_mem p hq)) with ⟨y, hyfill, hymap⟩
        have hp : p ∈ tr := hl p List.mem_cons_self
        have hpu : ∀ q ∈ FreeGroup.toWord p.1, q.1 ∈ β := fun q hq =>
          Set.mem_iUnion.mpr ⟨n + 1, Set.mem_union_right _
            (Set.mem_iUnion.mpr ⟨wn, Set.mem_biUnion (by rwa [hwn]) (Set.mem_union_left _ ⟨q.2, hq⟩)⟩)⟩
        have hpr : ∀ q ∈ FreeGroup.toWord p.2.1, q.1 ∈ β := fun q hq =>
          Set.mem_iUnion.mpr ⟨n + 1, Set.mem_union_right _
            (Set.mem_iUnion.mpr ⟨wn, Set.mem_biUnion (by rwa [hwn]) (Set.mem_union_right _ ⟨q.2, hq⟩)⟩)⟩
        rcases support_word_subset p.1 hpu with ⟨uβ, huβ⟩
        rcases support_word_subset p.2.1 hpr with ⟨rβ, hrβ⟩
        have hrβ_mem : rβ ∈ R' := by
          change FreeGroup.map Subtype.val rβ ∈ Rbig
          rw [hrβ]
          refine Set.mem_iUnion.mpr ⟨n + 1, Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨wn, ?_⟩)⟩
          exact ⟨p, by rwa [hwn], rfl⟩
        refine ⟨uβ * (if p.2.2 then rβ else rβ⁻¹) * uβ⁻¹ * y,
          Filling.cons uβ rβ p.2.2 hrβ_mem hyfill, ?_⟩
        cases hb : p.2.2 <;> simp [hb, map_mul, map_inv, huβ, hrβ, hymap]
    rcases htr_lift tr (fun _ h => h) with ⟨y, hyfill, hymap⟩
    rw [htr_spec.2.1] at hymap
    have hyx : y = x := FreeGroup.map_injective Subtype.val_injective hymap
    subst hyx
    refine ⟨tr.length, hyfill, fun m' hm' => ?_⟩
    rw [htr_spec.2.2]
    exact Nat.find_min' hex hm'
  have hmk_iff : ∀ x : FreeGroup β,
      PresentedGroup.mk R' x = 1 ↔ PresentedGroup.mk R (FreeGroup.map Subtype.val x) = 1 := by
    intro x
    rw [presentedGroup_mk_eq_one_iff_filling, presentedGroup_mk_eq_one_iff_filling]
    constructor
    · rintro ⟨m, hm⟩; exact ⟨m, hfill_to x m hm⟩
    · intro hex; rcases hfill_min x hex with ⟨m, hm, _⟩; exact ⟨m, hm⟩
  refine ⟨β, inferInstance, R', ?_, ?_⟩
  · intro n k
    constructor
    · intro hle w hwlen hw1
      have hw1' : PresentedGroup.mk R (FreeGroup.mk (w.map fun p => (p.1.1, p.2))) = 1 := by
        rw [← FreeGroup.map.mk]; exact (hmk_iff _).mp hw1
      have hex : ∃ m, Filling R (FreeGroup.map Subtype.val (FreeGroup.mk w)) m := by
        rw [FreeGroup.map.mk]; exact (presentedGroup_mk_eq_one_iff_filling _ _).mp hw1'
      rcases hfill_min (FreeGroup.mk w) hex with ⟨m, hm, hmin⟩
      rcases (hdehn n k).mp hle (w.map fun p => (p.1.1, p.2)) (by simpa using hwlen) hw1' with
        ⟨m', hm'k, hm'⟩
      rw [← FreeGroup.map.mk] at hm'
      exact ⟨m, le_trans (hmin m' hm') hm'k, hm⟩
    · intro hall
      by_contra hlt
      push_neg at hlt
      let w0 := witW n k hlt
      have hw0 := Classical.choose_spec (hwit_ex n k hlt)
      have hw0_in : ∀ p ∈ w0, p.1 ∈ β := fun p hp =>
        Set.mem_iUnion.mpr ⟨0, Set.mem_union_left _
          (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hlt, ⟨p.2, hp⟩⟩⟩⟩)⟩
      let wβ : List (β × Bool) := w0.attach.map fun p => (⟨p.1.1, hw0_in p.1 p.2⟩, p.1.2)
      have hmap : FreeGroup.map Subtype.val (FreeGroup.mk wβ) = FreeGroup.mk w0 := by
        rw [FreeGroup.map.mk]
        congr 1
        dsimp [wβ]; rw [List.map_map]
        simpa [Function.comp_def] using (List.attach_map_val (l := w0) (f := id))
      have hwβ1 : PresentedGroup.mk R' (FreeGroup.mk wβ) = 1 := by
        rw [hmk_iff, hmap]; exact hw0.2.1
      rcases hall wβ (by simpa [wβ] using hw0.1) hwβ1 with ⟨m, hmk, hm⟩
      have hm' := hfill_to _ m hm
      rw [hmap] at hm'
      exact hw0.2.2 m hmk hm'
  · intro hopt
    rw [isFinitelyPresented_iff_finiteQuotientCode]
    have fqc := (isFinitelyPresented_iff_finiteQuotientCode R).mp (hfp hopt)
    let m := Classical.choose fqc
    let L := Classical.choose (Classical.choose_spec fqc)
    let F := Classical.choose (Classical.choose_spec (Classical.choose_spec fqc))
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec fqc))
    refine ⟨m, L, fun a : β => F a.1, ?_, ?_⟩
    · intro w
      dsimp only
      rw [hmk_iff, FreeGroup.map.mk]
      have hsub : substitution (fun a : β => F a.1) (FreeGroup.mk w) =
          substitution F (FreeGroup.mk (w.map fun p => (p.1.1, p.2))) := by
        rw [← FreeGroup.map.mk]
        exact substitution_comp_map Subtype.val F (FreeGroup.mk w)
      rw [hsub]
      exact hspec.1 (w.map fun p => (p.1.1, p.2))
    · intro z
      let wz := Classical.choose (hspec.2 z)
      have hwz := Classical.choose_spec (hspec.2 z)
      have hwz_in : ∀ p ∈ wz, p.1 ∈ β := fun p hp => by
        refine Set.mem_iUnion.mpr ⟨0, Set.mem_union_right _ ?_⟩
        dsimp [baseFP]
        rw [dif_pos hopt]
        exact Set.mem_iUnion.mpr ⟨z, ⟨p.2, hp⟩⟩
      let wβ : List (β × Bool) := wz.attach.map fun p => (⟨p.1.1, hwz_in p.1 p.2⟩, p.1.2)
      refine ⟨wβ, ?_⟩
      have hsub : substitution (fun a : β => F a.1) (FreeGroup.mk wβ) =
          substitution F (FreeGroup.mk wz) := by
        rw [substitution_comp_map Subtype.val F (FreeGroup.mk wβ), FreeGroup.map.mk]
        congr 2
        dsimp [wβ]; rw [List.map_map]
        simpa [Function.comp_def] using (List.attach_map_val (l := wz) (f := id))
      rwa [hsub]

lemma dehn_of_countable {β : Type} [Countable β] (R : Set (FreeGroup β)) (g f : Rate)
    (hdehn : IsDehnFunction R g) (heq : Equivalent g f)
    (hfp_opt : Prop) (hfp : hfp_opt → Group.IsFinitelyPresented (PresentedGroup R)) :
    (∃ (d : ℕ) (S : Word d → Bool), (hfp_opt → HasFiniteModel S) ∧ Matches f (table S)) ∨
      ∃ (S : CountableAlphabet.Words ℕ → Bool) (g' : Rate),
        (hfp_opt → CountableAlphabet.FiniteModel S) ∧ CountableAlphabet.WordTest S g' ∧ Equivalent g' f := by
  classical
  by_cases hfin : Finite β
  · left
    rcases Finite.exists_equiv_fin β with ⟨d, ⟨e⟩⟩
    let R' : Set (FreeGroup (Fin d)) := FreeGroup.map e '' R
    let S : Word d → Bool := fun w => decide (FreeGroup.mk w ∈ R')
    have hrel : relOf S = R' := by
      ext r
      simp only [relOf, S, decide_eq_true_eq, Set.mem_setOf_eq]
      exact ⟨fun ⟨w, hw, hwr⟩ => hwr ▸ hw, fun hr => ⟨FreeGroup.toWord r, by rwa [FreeGroup.mk_toWord], FreeGroup.mk_toWord⟩⟩
    have hdehn' : IsDehnFunction (relOf S) g := by
      rw [hrel]; exact isDehnFunction_equiv e R g hdehn
    refine ⟨d, S, ?_, (matches_table_iff S f).mpr ⟨g, hdehn', heq⟩⟩
    intro hopt
    rcases presentedGroup_equiv_of_equiv e R with ⟨iso⟩
    have hfp' : Group.IsFinitelyPresented (PresentedGroup (relOf S)) := by
      rw [hrel]; exact @Group.IsFinitelyPresented.equiv _ _ _ _ iso (hfp hopt)
    have hfqc := (isFinitelyPresented_iff_finiteQuotientCode (relOf S)).mp hfp'
    unfold HasFiniteModel
    have hconv : (fun w : Word d => Certified S (FreeGroup.mk w)) =
        (fun w : Word d => PresentedGroup.mk (relOf S) (FreeGroup.mk w) = 1) :=
      funext fun w => propext (certified_iff_mk_eq_one S (FreeGroup.mk w))
    rwa [hconv]
  · right
    haveI : Infinite β := not_finite_iff_infinite.mp hfin
    letI : Encodable β := Encodable.ofCountable β
    letI : Denumerable β := Denumerable.ofEncodableOfInfinite β
    let e : β ≃ ℕ := Denumerable.eqv β
    let R' : Set (FreeGroup ℕ) := FreeGroup.map e '' R
    let S : CountableAlphabet.Words ℕ → Bool := fun w => decide (FreeGroup.mk w ∈ R')
    have hrel : relOfCount S = R' := by
      ext r
      simp only [relOfCount, S, decide_eq_true_eq, Set.mem_setOf_eq]
      exact ⟨fun ⟨w, hw, hwr⟩ => hwr ▸ hw, fun hr => ⟨FreeGroup.toWord r, by rwa [FreeGroup.mk_toWord], FreeGroup.mk_toWord⟩⟩
    have hdehn' : IsDehnFunction (relOfCount S) g := by
      rw [hrel]; exact isDehnFunction_equiv e R g hdehn
    refine ⟨S, g, ?_, (wordTest_iff_isDehnFunction S g).mpr hdehn', heq⟩
    intro hopt
    rcases presentedGroup_equiv_of_equiv e R with ⟨iso⟩
    have hfp' : Group.IsFinitelyPresented (PresentedGroup (relOfCount S)) := by
      rw [hrel]; exact @Group.IsFinitelyPresented.equiv _ _ _ _ iso (hfp hopt)
    have hfqc := (isFinitelyPresented_iff_finiteQuotientCode (relOfCount S)).mp hfp'
    unfold CountableAlphabet.FiniteModel
    have hconv : (fun w : CountableAlphabet.Words ℕ => ∃ k, CountableAlphabet.reports S w k) =
        (fun w : CountableAlphabet.Words ℕ => PresentedGroup.mk (relOfCount S) (FreeGroup.mk w) = 1) := by
      funext w
      apply propext
      rw [presentedGroup_mk_eq_one_iff_filling]
      exact exists_congr fun k => reports_iff_filling S w k
    rwa [hconv]

theorem prove_dehnDescription : DehnDescription := by
  classical
  intro f
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Clause 1: arbitrary presentations
    constructor
    · rintro ⟨α, R, g, hdehn, heq⟩
      rcases countable_reduction R g hdehn False False.elim with ⟨β, _, R', hdehn', _⟩
      rcases dehn_of_countable R' g f hdehn' heq False False.elim with
        ⟨d, S, _, hM⟩ | ⟨S, g', _, hWT, heq'⟩
      · exact Or.inl ⟨d, S, hM⟩
      · exact Or.inr ⟨S, g', hWT, heq'⟩
    · rintro (⟨d, S, hM⟩ | ⟨S, g, hWT, heq⟩)
      · rcases (matches_table_iff S f).mp hM with ⟨g, hdehn, heq⟩
        exact ⟨Fin d, relOf S, g, hdehn, heq⟩
      · exact ⟨ℕ, relOfCount S, g, (wordTest_iff_isDehnFunction S g).mp hWT, heq⟩
  · -- Clause 2: finite generating sets
    constructor
    · rintro ⟨d, R, g, hdehn, heq⟩
      let S : Word d → Bool := fun w => decide (FreeGroup.mk w ∈ R)
      have hrel : relOf S = R := by
        ext r
        simp only [relOf, S, decide_eq_true_eq, Set.mem_setOf_eq]
        exact ⟨fun ⟨w, hw, hwr⟩ => hwr ▸ hw, fun hr => ⟨FreeGroup.toWord r, by rwa [FreeGroup.mk_toWord], FreeGroup.mk_toWord⟩⟩
      exact ⟨d, S, (matches_table_iff S f).mpr ⟨g, hrel ▸ hdehn, heq⟩⟩
    · rintro ⟨d, S, hM⟩
      rcases (matches_table_iff S f).mp hM with ⟨g, hdehn, heq⟩
      exact ⟨d, relOf S, g, hdehn, heq⟩
  · -- Clause 3: finite presentations
    constructor
    · rintro ⟨P, g, hdehn, heq⟩
      refine ⟨Encodable.encode P, ?_⟩
      unfold numberTable readPresentation tableOfPresentation
      rw [Encodable.encodek]
      dsimp
      have hrel : relOf (fun w => decide (w ∈ P.2)) = relators P := by
        ext r; simp [relOf, relators]
      exact (matches_table_iff _ f).mpr ⟨g, hrel ▸ hdehn, heq⟩
    · rintro ⟨e, hM⟩
      unfold numberTable tableOfPresentation at hM
      rcases (matches_table_iff _ f).mp hM with ⟨g, hdehn, heq⟩
      have hrel : relOf (fun w => decide (w ∈ (readPresentation e).2)) = relators (readPresentation e) := by
        ext r; simp [relOf, relators]
      exact ⟨readPresentation e, g, hrel ▸ hdehn, heq⟩
  · -- Clause 4: finite generating sets of finitely presented groups
    constructor
    · rintro ⟨d, R, g, hfp, hdehn, heq⟩
      let S : Word d → Bool := fun w => decide (FreeGroup.mk w ∈ R)
      have hrel : relOf S = R := by
        ext r
        simp only [relOf, S, decide_eq_true_eq, Set.mem_setOf_eq]
        exact ⟨fun ⟨w, hw, hwr⟩ => hwr ▸ hw, fun hr => ⟨FreeGroup.toWord r, by rwa [FreeGroup.mk_toWord], FreeGroup.mk_toWord⟩⟩
      have hfm : HasFiniteModel S := by
        have hfqc := (isFinitelyPresented_iff_finiteQuotientCode R).mp hfp
        unfold HasFiniteModel
        have hconv : (fun w : Word d => Certified S (FreeGroup.mk w)) =
            (fun w : Word d => PresentedGroup.mk R (FreeGroup.mk w) = 1) :=
          funext fun w => propext (by rw [certified_iff_mk_eq_one, hrel])
        rwa [hconv]
      exact ⟨d, S, hfm, (matches_table_iff S f).mpr ⟨g, hrel ▸ hdehn, heq⟩⟩
    · rintro ⟨d, S, hfm, hM⟩
      rcases (matches_table_iff S f).mp hM with ⟨g, hdehn, heq⟩
      have hfp : Group.IsFinitelyPresented (PresentedGroup (relOf S)) := by
        rw [isFinitelyPresented_iff_finiteQuotientCode]
        have hconv : (fun w : Word d => PresentedGroup.mk (relOf S) (FreeGroup.mk w) = 1) =
            (fun w : Word d => Certified S (FreeGroup.mk w)) :=
          funext fun w => propext (certified_iff_mk_eq_one S (FreeGroup.mk w)).symm
        rwa [hconv]
      exact ⟨d, relOf S, g, hfp, hdehn, heq⟩
  · -- Clause 5: arbitrary presentations of finitely presented groups
    constructor
    · rintro ⟨α, R, g, hfp, hdehn, heq⟩
      rcases countable_reduction R g hdehn True (fun _ => hfp) with ⟨β, _, R', hdehn', hfp'⟩
      rcases dehn_of_countable R' g f hdehn' heq True hfp' with
        ⟨d, S, hfm, hM⟩ | ⟨S, g', hfm, hWT, heq'⟩
      · exact Or.inl ⟨d, S, hfm trivial, hM⟩
      · exact Or.inr ⟨S, g', hfm trivial, hWT, heq'⟩
    · rintro (⟨d, S, hfm, hM⟩ | ⟨S, g, hfm, hWT, heq⟩)
      · rcases (matches_table_iff S f).mp hM with ⟨g, hdehn, heq⟩
        have hfp : Group.IsFinitelyPresented (PresentedGroup (relOf S)) := by
          rw [isFinitelyPresented_iff_finiteQuotientCode]
          have hconv : (fun w : Word d => PresentedGroup.mk (relOf S) (FreeGroup.mk w) = 1) =
              (fun w : Word d => Certified S (FreeGroup.mk w)) :=
            funext fun w => propext (certified_iff_mk_eq_one S (FreeGroup.mk w)).symm
          rwa [hconv]
        exact ⟨Fin d, relOf S, g, hfp, hdehn, heq⟩
      · have hfp : Group.IsFinitelyPresented (PresentedGroup (relOfCount S)) := by
          rw [isFinitelyPresented_iff_finiteQuotientCode]
          have hconv : (fun w : CountableAlphabet.Words ℕ =>
                PresentedGroup.mk (relOfCount S) (FreeGroup.mk w) = 1) =
              (fun w : CountableAlphabet.Words ℕ => ∃ k, CountableAlphabet.reports S w k) := by
            funext w
            apply propext
            rw [presentedGroup_mk_eq_one_iff_filling]
            exact exists_congr fun k => (reports_iff_filling S w k).symm
          rwa [hconv]
        exact ⟨ℕ, relOfCount S, g, hfp, (wordTest_iff_isDehnFunction S g).mp hWT, heq⟩

/-! ### Part 3: CheegerDescription -/

open GrowthInterval.Consistency GrowthInterval.Cheeger GrowthInterval.Cheeger.GraphCuts
  GrowthInterval.Cheeger.MetricGeometry GrowthInterval.Cheeger.Realization

lemma query_run_congr {α : Type} {b : ℕ → ℕ} (q : Query α) {a1 a2 : ℕ → ℕ}
    (hbound : ∀ i < q.radius b, a1 i ≤ b i)
    (heq : ∀ i < q.radius b, a1 i = a2 i) :
    q.run a1 = q.run a2 := by
  induction q with
  | pure x => rfl
  | read i next ih =>
    show (next (a1 i)).run a1 = (next (a2 i)).run a2
    have hi : i < (Query.read i next).radius b := by
      show i < max (i + 1) ((Finset.range (b i + 1)).sup fun j => (next j).radius b)
      exact lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_left _ _)
    have hai : a1 i = a2 i := heq i hi
    rw [← hai]
    have hbi : a1 i < b i + 1 := Nat.lt_succ_of_le (hbound i hi)
    have hsub : ∀ j, j < (next (a1 i)).radius b → j < (Query.read i next).radius b := by
      intro j hj
      show j < max (i + 1) ((Finset.range (b i + 1)).sup fun k => (next k).radius b)
      exact lt_of_lt_of_le hj (le_trans (Finset.le_sup (f := fun k => (next k).radius b)
        (Finset.mem_range.mpr hbi)) (le_max_right _ _))
    exact ih (a1 i) (fun j hj => hbound j (hsub j hj)) (fun j hj => heq j (hsub j hj))

lemma prefixLength_mono (tests : ℕ → Query Bool) (b : ℕ → ℕ) :
    Monotone (prefixLength tests b) := by
  intro m n hmn
  unfold prefixLength
  exact Finset.sup_mono (Finset.range_mono hmn)

lemma konig_finitePass {tests : ℕ → Query Bool} {b : ℕ → ℕ}
    (hpass : ∀ n, FinitePass tests b n) :
    ∃ a : ℕ → ℕ, (∀ i, a i ≤ b i) ∧ ∀ j, (tests j).run a = true := by
  classical
  let Good : ℕ → (ℕ → ℕ) → Prop := fun m p =>
    (∀ i < m, p i ≤ b i) ∧
    ∀ N, ∃ q : (i : Fin (prefixLength tests b N)) → Fin (b i + 1),
      (∀ j : Fin N, (tests j).run (padded q) = true) ∧
      ∀ i < m, ∀ h : i < prefixLength tests b N, (q ⟨i, h⟩).1 = p i
  have hGood0 : Good 0 (fun _ => 0) := by
    refine ⟨fun i hi => by omega, fun N => ?_⟩
    rcases hpass N with ⟨q, hq⟩
    exact ⟨q, hq, fun i hi => by omega⟩
  have hstep : ∀ (m : ℕ) (p : ℕ → ℕ), Good m p →
      ∃ v : Fin (b m + 1), Good (m + 1) (fun i => if i = m then v.1 else p i) := by
    intro m p ⟨hpb, hp⟩
    by_cases hall : ∀ N, prefixLength tests b N ≤ m
    · refine ⟨⟨0, Nat.succ_pos _⟩, ?_, fun N => ?_⟩
      · intro i hi
        by_cases him : i = m
        · subst him; simp
        · simp only [if_neg him]; exact hpb i (by omega)
      · rcases hp N with ⟨q, hq, hext⟩
        refine ⟨q, hq, fun i hi hlt => ?_⟩
        have hN := hall N
        have him : i < m := lt_of_lt_of_le hlt hN
        simp only [if_neg (Nat.ne_of_lt him)]
        exact hext i him hlt
    · push_neg at hall
      rcases hall with ⟨N0, hN0⟩
      by_contra hnone
      push_neg at hnone
      have hbad : ∀ v : Fin (b m + 1), ∃ N, ∀ q : (i : Fin (prefixLength tests b N)) → Fin (b i + 1),
          (∀ j : Fin N, (tests j).run (padded q) = true) →
          ∃ i < m + 1, ∃ h : i < prefixLength tests b N, (q ⟨i, h⟩).1 ≠ (if i = m then v.1 else p i) := by
        intro v
        have hv := hnone v
        have hvb : ∀ i < m + 1, (if i = m then v.1 else p i) ≤ b i := by
          intro i hi
          by_cases him : i = m
          · subst him; simp [Nat.le_of_lt_succ v.2]
          · rw [if_neg him]; exact hpb i (by omega)
        have hnot2 : ¬ ∀ N, ∃ q : (i : Fin (prefixLength tests b N)) → Fin (b i + 1),
            (∀ j : Fin N, (tests j).run (padded q) = true) ∧
            ∀ i < m + 1, ∀ h : i < prefixLength tests b N, (q ⟨i, h⟩).1 = (if i = m then v.1 else p i) :=
          fun h => hv ⟨hvb, h⟩
        push_neg at hnot2
        exact hnot2
      choose Nbad hNbad using hbad
      let N := max N0 ((Finset.univ : Finset (Fin (b m + 1))).sup Nbad)
      have hN_gt : m < prefixLength tests b N :=
        lt_of_lt_of_le hN0 (prefixLength_mono tests b (le_max_left _ _))
      rcases hp N with ⟨q, hq, hext⟩
      let v : Fin (b m + 1) := q ⟨m, hN_gt⟩
      have hNv_le : Nbad v ≤ N :=
        le_trans (Finset.le_sup (Finset.mem_univ v)) (le_max_right _ _)
      have hpref_le : prefixLength tests b (Nbad v) ≤ prefixLength tests b N :=
        prefixLength_mono tests b hNv_le
      let q' : (i : Fin (prefixLength tests b (Nbad v))) → Fin (b i + 1) :=
        fun i => q ⟨i.1, lt_of_lt_of_le i.2 hpref_le⟩
      have hq'pass : ∀ j : Fin (Nbad v), (tests j).run (padded q') = true := by
        intro j
        have hqj := hq ⟨j.1, lt_of_lt_of_le j.2 hNv_le⟩
        have hrad : (tests j.1).radius b ≤ prefixLength tests b (Nbad v) :=
          Finset.le_sup (f := fun k => (tests k).radius b) (Finset.mem_range.mpr j.2)
        rw [← hqj]
        apply query_run_congr (tests j.1)
        · intro i hi
          have hlt : i < prefixLength tests b (Nbad v) := lt_of_lt_of_le hi hrad
          dsimp [padded]
          rw [dif_pos hlt]
          exact Nat.le_of_lt_succ (q' ⟨i, hlt⟩).2
        · intro i hi
          have hlt : i < prefixLength tests b (Nbad v) := lt_of_lt_of_le hi hrad
          have hltN : i < prefixLength tests b N := lt_of_lt_of_le hlt hpref_le
          dsimp [padded, q']
          rw [dif_pos hlt, dif_pos hltN]
      rcases hNbad v q' hq'pass with ⟨i, hi, hlt, hne⟩
      apply hne
      dsimp [q']
      by_cases him : i = m
      · subst him; simp [v]
      · rw [if_neg him]
        exact hext i (by omega) (lt_of_lt_of_le hlt hpref_le)
  let build : (m : ℕ) → {p : ℕ → ℕ // Good m p} := fun m =>
    Nat.rec (motive := fun m => {p : ℕ → ℕ // Good m p}) ⟨fun _ => 0, hGood0⟩
      (fun m prev => ⟨fun i => if i = m then (Classical.choose (hstep m prev.1 prev.2)).1 else prev.1 i,
        Classical.choose_spec (hstep m prev.1 prev.2)⟩) m
  have hbuild_succ : ∀ m i, (build (m + 1)).1 i =
      if i = m then (Classical.choose (hstep m (build m).1 (build m).2)).1 else (build m).1 i :=
    fun m i => rfl
  have hbuild_ext : ∀ (m n : ℕ) (hmn : m ≤ n) (i : ℕ), i < m →
      (build n).1 i = (build m).1 i := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => intro i _; rfl
    | succ k hk ih =>
      intro i hi
      rw [hbuild_succ, if_neg (by omega)]
      exact ih i hi
  let a : ℕ → ℕ := fun i => (build (i + 1)).1 i
  refine ⟨a, fun i => (build (i + 1)).2.1 i (Nat.lt_succ_self i), fun j => ?_⟩
  let m := prefixLength tests b (j + 1)
  rcases (build m).2.2 (j + 1) with ⟨q, hq, hext⟩
  have hqj := hq ⟨j, Nat.lt_succ_self j⟩
  rw [← hqj]
  have hrad : (tests j).radius b ≤ m :=
    Finset.le_sup (f := fun k => (tests k).radius b) (Finset.mem_range.mpr (Nat.lt_succ_self j))
  apply query_run_congr (tests j)
  · intro i _
    exact (build (i + 1)).2.1 i (Nat.lt_succ_self i)
  · intro i hi
    have him : i < m := lt_of_lt_of_le hi hrad
    dsimp [padded, a]
    rw [dif_pos him]
    have h1 := hext i him him
    have h2 := hbuild_ext (i + 1) m him i (Nat.lt_succ_self i)
    rw [h1, ← h2]

lemma query_run_bind {α β : Type} (q : Query α) (f : α → Query β) (a : ℕ → ℕ) :
    (q >>= f).run a = (f (q.run a)).run a := by
  induction q with
  | pure x => rfl
  | read i next ih => exact ih (a i)

lemma readList_run (l : List ℕ) (a : ℕ → ℕ) (j : ℕ) :
    (readList l).run a j = if j ∈ l then a j else 0 := by
  induction l with
  | nil => simp [readList, Query.run, pure]
  | cons i tail ih =>
    unfold readList
    rw [query_run_bind, query_run_bind]
    change (if j = i then a i else (readList tail).run a j) = _
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, ih]

lemma checkQuery_run (a : ℕ → ℕ) (k v : ℕ) (A T : Finset ℕ) :
    (checkQuery k v A T).run a = testAt a k v A T := by
  unfold checkQuery
  rw [query_run_bind]
  change testAt ((readList ((keys A T).sort (· ≤ ·))).run a) k v A T = testAt a k v A T
  have hdom : ∀ x ∈ A ∪ T, (readList ((keys A T).sort (· ≤ ·))).run a (domainKey x) = a (domainKey x) := by
    intro x hx
    rw [readList_run, if_pos]
    rw [Finset.mem_sort]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
  have hedge : ∀ x ∈ A, ∀ y ∈ T,
      (readList ((keys A T).sort (· ≤ ·))).run a (edgeKey x y) = a (edgeKey x y) := by
    intro x hx y hy
    rw [readList_run, if_pos]
    rw [Finset.mem_sort]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ hy⟩)
  unfold testAt
  congr 1
  apply propext
  have hA : (∀ x ∈ A, 0 < (readList ((keys A T).sort (· ≤ ·))).run a (domainKey x)) ↔
      (∀ x ∈ A, 0 < a (domainKey x)) := by
    constructor <;> intro h x hx
    · rw [← hdom x (Finset.mem_union_left _ hx)]; exact h x hx
    · rw [hdom x (Finset.mem_union_left _ hx)]; exact h x hx
  have hT : (∀ y ∈ T, 0 < (readList ((keys A T).sort (· ≤ ·))).run a (domainKey y)) ↔
      (∀ y ∈ T, 0 < a (domainKey y)) := by
    constructor <;> intro h y hy
    · rw [← hdom y (Finset.mem_union_right _ hy)]; exact h y hy
    · rw [hdom y (Finset.mem_union_right _ hy)]; exact h y hy
  have hsamp : sample ((readList ((keys A T).sort (· ≤ ·))).run a) A T = sample a A T := by
    unfold sample
    apply Finset.sum_congr rfl
    intro x hx
    congr 1
    apply Finset.filter_congr
    intro y hy
    rw [hedge x hx y hy]
  rw [hA, hT, hsamp]

lemma decodeSet_surj (S : Finset ℕ) : ∃ j : ℕ, decodeSet j = S := by
  refine ⟨Encodable.encode S.toList, ?_⟩
  unfold decodeSet
  rw [Encodable.encodek]
  simp

lemma decodeSet_encode (S : Finset ℕ) : decodeSet (Encodable.encode S.toList) = S := by
  unfold decodeSet
  rw [Encodable.encodek]
  simp

lemma cutTest_run_true (W : ℕ → ℕ → Bool) (a : ℕ → ℕ) (k v j t : ℕ) (hW : W k v = true) :
    (cutTest W k v j t).run a = testAt a k v (decodeSet (a (witnessKey k v))) (decodeSet t) := by
  unfold cutTest
  rw [if_pos hW, query_run_bind]
  exact checkQuery_run a k v _ _

lemma cutTest_run_false (W : ℕ → ℕ → Bool) (a : ℕ → ℕ) (k v j t : ℕ) (hW : ¬ W k v = true) :
    (cutTest W k v j t).run a =
      !(testAt a k v (decodeSet j) (decodeSet (a (counterKey k v j)))) := by
  unfold cutTest
  rw [if_neg hW, query_run_bind, query_run_bind, checkQuery_run]
  rfl

lemma image_val_subtype {α : Type} [DecidableEq α] (p : α → Prop) [DecidablePred p] (s : Finset α)
    (h : ∀ x ∈ s, p x) : (s.subtype p).image Subtype.val = s := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    exact Finset.mem_subtype.mp hy
  · intro hx
    exact Finset.mem_image.mpr ⟨⟨x, h x hx⟩, Finset.mem_subtype.mpr hx, rfl⟩

lemma mem_outside {V : Type} (G : SimpleGraph V) (A T : Finset V) (x y : V) :
    y ∈ outside G A T x ↔ y ∈ T ∧ y ∉ A ∧ G.Adj x y := by
  classical
  unfold outside
  rw [Finset.mem_filter]

noncomputable def graphDist {V : Type} (G : SimpleGraph V) (x y : V) : ℝ := by
  classical exact if x = y then 0 else if G.Adj x y then 1 else 2

lemma graphDist_self {V : Type} (G : SimpleGraph V) (x : V) : graphDist G x x = 0 := by
  unfold graphDist; simp

lemma graphDist_comm {V : Type} (G : SimpleGraph V) (x y : V) :
    graphDist G x y = graphDist G y x := by
  unfold graphDist
  by_cases h : x = y
  · subst h; rfl
  · have h' : ¬ y = x := fun e => h e.symm
    by_cases ha : G.Adj x y
    · have ha' : G.Adj y x := ha.symm
      simp [h, h', ha, ha']
    · have ha' : ¬ G.Adj y x := fun e => ha e.symm
      simp [h, h', ha, ha']

lemma graphDist_le_two {V : Type} (G : SimpleGraph V) (x y : V) : graphDist G x y ≤ 2 := by
  unfold graphDist; split_ifs <;> norm_num

lemma one_le_graphDist {V : Type} (G : SimpleGraph V) {x y : V} (h : x ≠ y) :
    1 ≤ graphDist G x y := by
  unfold graphDist; rw [if_neg h]; split_ifs <;> norm_num

lemma graphDist_adj {V : Type} (G : SimpleGraph V) {x y : V} (h : x ≠ y) :
    graphDist G x y ≤ 1 ↔ G.Adj x y := by
  unfold graphDist
  rw [if_neg h]
  by_cases ha : G.Adj x y
  · norm_num [ha]
  · norm_num [ha]

noncomputable def graphMetricSpace {V : Type} (G : SimpleGraph V) : MetricSpace V where
  dist := graphDist G
  dist_self := graphDist_self G
  dist_comm := graphDist_comm G
  dist_triangle := by
    intro x y z
    show graphDist G x z ≤ graphDist G x y + graphDist G y z
    by_cases h2 : x = y
    · subst h2; rw [graphDist_self]; linarith
    · by_cases h3 : y = z
      · subst h3; rw [graphDist_self]; linarith
      · have a1 := one_le_graphDist G h2
        have a2 := one_le_graphDist G h3
        have a3 := graphDist_le_two G x z
        linarith
  eq_of_dist_eq_zero := by
    intro x y h
    by_contra hne
    have a1 := one_le_graphDist G hne
    have h' : graphDist G x y = 0 := h
    linarith

lemma graph_geometric {V : Type} (G : SimpleGraph V) (hne : Nonempty V) (W : ℕ → ℕ → Bool)
    (hW : ∀ k v, W k v = true ↔ HasCut G k v) : Geometric W := by
  letI inst : MetricSpace V := graphMetricSpace G
  have hd : ∀ x y : V, dist x y = graphDist G x y := fun _ _ => rfl
  refine ⟨V, inst, hne, ?_, ?_, 1, one_pos, ?_⟩
  · rw [discreteTopology_iff_isOpen_singleton]
    intro x
    rw [Metric.isOpen_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    refine ⟨1/2, by norm_num, fun z hz => ?_⟩
    rw [Set.mem_singleton_iff]
    by_contra hne'
    have h1 := one_le_graphDist G hne'
    rw [Metric.mem_ball, hd] at hz
    linarith
  · refine ⟨2, by norm_num, fun x y => ⟨fun _ => y, rfl, fun u v => ?_, fun v => ⟨x, ?_⟩⟩⟩
    · have h1 : dist u v ≤ 2 := by rw [hd]; exact graphDist_le_two G u v
      have h2 : (0:ℝ) ≤ dist u v := dist_nonneg
      have h3 : dist y y = 0 := dist_self y
      show dist y y ≤ 2 * dist u v + 2 ∧ dist u v ≤ 2 * dist y y + 2
      constructor <;> linarith
    · show dist y v ≤ 2
      rw [hd]; exact graphDist_le_two G y v
  · intro k v
    have hG : atScale V 1 = G := by
      ext x y
      show (x ≠ y ∧ dist x y ≤ 1) ↔ G.Adj x y
      rw [hd]
      by_cases h : x = y
      · subst h; simp
      · rw [graphDist_adj G h]; simp [h]
    rw [hG]; exact hW k v

lemma geometric_of_finitePass {W : ℕ → ℕ → Bool}
    (h01 : W 0 1 = true) (b : ℕ → ℕ) (hpass : ∀ n, FinitePass (cutTests W) b n) :
    Geometric W := by
  classical
  rcases konig_finitePass hpass with ⟨a, _, ha⟩
  have hcut : ∀ k v j t, (cutTest W k v j t).run a = true := by
    intro k v j t
    have hi := ha (Nat.pair k (Nat.pair v (Nat.pair j t)))
    unfold cutTests at hi
    simpa [Nat.unpair_pair] using hi
  let P : ℕ → Prop := fun x => 0 < a (domainKey x)
  let V : Type := {x : ℕ // P x}
  have hsymm : ∀ x y : V, (x.1 ≠ y.1 ∧ 0 < a (edgeKey x.1 y.1)) →
      (y.1 ≠ x.1 ∧ 0 < a (edgeKey y.1 x.1)) := by
    intro x y h
    refine ⟨h.1.symm, ?_⟩
    have he := h.2
    unfold edgeKey at he ⊢
    rwa [min_comm, max_comm]
  let G : SimpleGraph V := {
    Adj := fun x y => x.1 ≠ y.1 ∧ 0 < a (edgeKey x.1 y.1)
    symm := ⟨hsymm⟩
    loopless := ⟨fun x h => h.1 rfl⟩
  }
  have hobs : ∀ (A T : Finset V),
      observed G A T = sample a (A.image Subtype.val) (T.image Subtype.val) := by
    intro A T
    unfold observed sample
    rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
    apply Finset.sum_congr rfl
    intro x _
    refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy0
      have hy := (mem_outside G A T x y).mp hy0
      have hadj : x.1 ≠ y.1 ∧ 0 < a (edgeKey x.1 y.1) := hy.2.2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_image_of_mem _ hy.1, ?_, hadj.1, hadj.2⟩
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨w, hwA, hwz⟩
      have e : w = y := Subtype.ext hwz
      rw [e] at hwA
      exact hy.2.1 hwA
    · intro y1 _ y2 _ h
      exact Subtype.ext h
    · intro z hz0
      have hz := hz0
      rw [Finset.mem_filter] at hz
      rcases Finset.mem_image.mp hz.1 with ⟨y, hyT, rfl⟩
      exact ⟨y, (mem_outside G A T x y).mpr
        ⟨hyT, fun hyA => hz.2.1 (Finset.mem_image_of_mem _ hyA), hz.2.2⟩, rfl⟩
  have hW_iff : ∀ k v, W k v = true ↔ HasCut G k v := by
    intro k v
    constructor
    · intro hW
      have htest : ∀ t, testAt a k v (decodeSet (a (witnessKey k v))) (decodeSet t) = true := by
        intro t
        rw [← cutTest_run_true W a k v 0 t hW]
        exact hcut k v 0 t
      have h0 := of_decide_eq_true (htest 0)
      rcases h0 with ⟨hAne, hAcard, hAdom, _⟩
      let A : Finset V := (decodeSet (a (witnessKey k v))).subtype P
      have hAimg : A.image Subtype.val = decodeSet (a (witnessKey k v)) :=
        image_val_subtype P _ hAdom
      have hcard : A.card = (decodeSet (a (witnessKey k v))).card := by
        rw [← hAimg, Finset.card_image_of_injective _ Subtype.val_injective]
      refine ⟨A, ?_, ?_, ?_⟩
      · rcases hAne with ⟨x, hx⟩
        exact ⟨⟨x, hAdom x hx⟩, Finset.mem_subtype.mpr hx⟩
      · omega
      · intro T
        rcases decodeSet_surj (T.image Subtype.val) with ⟨t, ht⟩
        have h1 := of_decide_eq_true (htest t)
        rw [ht] at h1
        have hTdom : ∀ y ∈ T.image Subtype.val, 0 < a (domainKey y) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨z, _, rfl⟩
          exact z.2
        have h2 := h1.2.2.2 hTdom
        rw [hobs, hAimg, hcard]
        exact h2
    · intro hhas
      by_contra hWfalse
      rcases hhas with ⟨A, hAne, hAcard, hbound⟩
      rcases decodeSet_surj (A.image Subtype.val) with ⟨j, hj⟩
      have hc := hcut k v j 0
      rw [cutTest_run_false W a k v j 0 hWfalse, hj, Bool.not_eq_true'] at hc
      have hc' : ¬ ((A.image Subtype.val).Nonempty ∧ (A.image Subtype.val).card ≤ v ∧
          (∀ x ∈ A.image Subtype.val, 0 < a (domainKey x)) ∧
          ((∀ y ∈ decodeSet (a (counterKey k v j)), 0 < a (domainKey y)) →
            k * sample a (A.image Subtype.val) (decodeSet (a (counterKey k v j))) ≤
              (A.image Subtype.val).card)) := of_decide_eq_false hc
      apply hc'
      have hA0dom : ∀ x ∈ A.image Subtype.val, 0 < a (domainKey x) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨z, _, rfl⟩
        exact z.2
      refine ⟨hAne.image Subtype.val, ?_, hA0dom, fun hT0dom => ?_⟩
      · rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact hAcard
      · let T : Finset V := (decodeSet (a (counterKey k v j))).subtype P
        have hTimg : T.image Subtype.val = decodeSet (a (counterKey k v j)) :=
          image_val_subtype P _ hT0dom
        have hbd := hbound T
        rw [hobs, hTimg] at hbd
        rw [Finset.card_image_of_injective _ Subtype.val_injective]
        exact hbd
  have hVne : Nonempty V := by
    rcases (hW_iff 0 1).mp h01 with ⟨A, ⟨x, _⟩, _, _⟩
    exact ⟨x⟩
  exact graph_geometric G hVne W hW_iff

noncomputable def mkAssign (dom : ℕ → Prop) (edge : ℕ → ℕ → Prop) (wit : ℕ → ℕ → ℕ)
    (ctr : ℕ → ℕ → ℕ → ℕ) (idx : ℕ) : ℕ := by
  classical exact
    (if idx.unpair.1 = 0 then (if dom idx.unpair.2 then 1 else 0)
    else (if idx.unpair.1 = 1 then
      (if edge idx.unpair.2.unpair.1 idx.unpair.2.unpair.2 then 1 else 0)
    else (if idx.unpair.1 = 2 then (wit idx.unpair.2.unpair.1 idx.unpair.2.unpair.2)
    else (if idx.unpair.1 = 3 then (ctr (idx.unpair.2.unpair.1) (idx.unpair.2.unpair.2.unpair.1)
      (idx.unpair.2.unpair.2.unpair.2))
    else 0))))

lemma mkAssign_dom (dom : ℕ → Prop) (edge : ℕ → ℕ → Prop) (wit : ℕ → ℕ → ℕ)
    (ctr : ℕ → ℕ → ℕ → ℕ) (x : ℕ) :
    0 < mkAssign dom edge wit ctr (domainKey x) ↔ dom x := by
  by_cases h : dom x <;> simp [mkAssign, domainKey, h]

lemma mkAssign_edge (dom : ℕ → Prop) (edge : ℕ → ℕ → Prop) (wit : ℕ → ℕ → ℕ)
    (ctr : ℕ → ℕ → ℕ → ℕ) (x y : ℕ) :
    0 < mkAssign dom edge wit ctr (edgeKey x y) ↔ edge (min x y) (max x y) := by
  by_cases h : edge (min x y) (max x y) <;> simp [mkAssign, edgeKey, h]

lemma mkAssign_wit (dom : ℕ → Prop) (edge : ℕ → ℕ → Prop) (wit : ℕ → ℕ → ℕ)
    (ctr : ℕ → ℕ → ℕ → ℕ) (k v : ℕ) :
    mkAssign dom edge wit ctr (witnessKey k v) = wit k v := by
  simp [mkAssign, witnessKey]

lemma mkAssign_ctr (dom : ℕ → Prop) (edge : ℕ → ℕ → Prop) (wit : ℕ → ℕ → ℕ)
    (ctr : ℕ → ℕ → ℕ → ℕ) (k v j : ℕ) :
    mkAssign dom edge wit ctr (counterKey k v j) = ctr k v j := by
  simp [mkAssign, counterKey]

lemma finitePass_of_geometric {W : ℕ → ℕ → Bool} (hG : Geometric W) :
    W 0 1 = true ∧ ∃ b : ℕ → ℕ, ∀ n, FinitePass (cutTests W) b n := by
  classical
  rcases hG with ⟨V, inst, ⟨x0⟩, _, _, r, _, hW⟩
  let G : SimpleGraph V := @atScale V inst r
  have hW' : ∀ k v, W k v = true ↔ HasCut G k v := hW
  have h01 : W 0 1 = true := by
    rw [hW']
    exact ⟨{x0}, Finset.singleton_nonempty x0, by simp, fun T => by simp⟩
  refine ⟨h01, ?_⟩
  have hwitV : ∀ k v, ∃ A : Finset V, W k v = true →
      (A.Nonempty ∧ A.card ≤ v ∧ ∀ T, k * observed G A T ≤ A.card) := by
    intro k v
    by_cases h : W k v = true
    · rcases (hW' k v).mp h with ⟨A, hA⟩
      exact ⟨A, fun _ => hA⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose wit hwit using hwitV
  have hctrV : ∀ (k v : ℕ) (A : Finset V), ∃ T : Finset V,
      W k v = false → A.Nonempty → A.card ≤ v → A.card < k * observed G A T := by
    intro k v A
    by_cases h : W k v = false ∧ A.Nonempty ∧ A.card ≤ v
    · have hnot : ¬ HasCut G k v := by
        intro hc
        have h2 := (hW' k v).mpr hc
        rw [h.1] at h2
        exact Bool.false_ne_true h2
      by_contra hall
      push_neg at hall
      exact hnot ⟨A, h.2.1, h.2.2, fun T => (hall T).2.2.2⟩
    · exact ⟨∅, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose ctr hctr using hctrV
  let S : ℕ → Set V := fun n => Nat.rec (motive := fun _ => Set V)
    ({x0} ∪ ⋃ (k : ℕ) (v : ℕ), (wit k v : Set V))
    (fun _ prev => prev ∪ ⋃ (A : Finset prev) (k : ℕ) (v : ℕ),
      (ctr k v (A.image Subtype.val) : Set V)) n
  have hS0 : S 0 = {x0} ∪ ⋃ (k : ℕ) (v : ℕ), (wit k v : Set V) := rfl
  have hS_succ : ∀ n, S (n + 1) = S n ∪ ⋃ (A : Finset (S n)) (k : ℕ) (v : ℕ),
      (ctr k v (A.image Subtype.val) : Set V) := fun n => rfl
  have hS_mono : Monotone S := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [hS_succ]; exact Set.subset_union_left
  have hS_cnt : ∀ n, (S n).Countable := by
    intro n
    induction n with
    | zero =>
      rw [hS0]
      exact (Set.countable_singleton x0).union
        (Set.countable_iUnion fun k => Set.countable_iUnion fun v =>
          (Finset.finite_toSet _).countable)
    | succ n ih =>
      rw [hS_succ]
      haveI := ih.to_subtype
      exact ih.union (Set.countable_iUnion fun A => Set.countable_iUnion fun k =>
        Set.countable_iUnion fun v => (Finset.finite_toSet _).countable)
  let U : Set V := ⋃ n, S n
  have hU_cnt : U.Countable := Set.countable_iUnion hS_cnt
  haveI : Countable U := hU_cnt.to_subtype
  rcases Countable.exists_injective_nat U with ⟨ι, hι⟩
  have hwit_sub : ∀ k v, ∀ x ∈ wit k v, x ∈ U := by
    intro k v x hx
    refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    rw [hS0]
    exact Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨v, hx⟩⟩)
  have hctr_sub : ∀ (k v : ℕ) (A : Finset U), ∀ y ∈ ctr k v (A.image Subtype.val), y ∈ U := by
    intro k v A y hy
    have hex_n : ∃ n, ∀ x ∈ A, x.1 ∈ S n := by
      have hch : ∀ x : U, ∃ n, x.1 ∈ S n := fun x => Set.mem_iUnion.mp x.2
      choose fn hfn using hch
      exact ⟨A.sup fn, fun x hx => hS_mono (Finset.le_sup hx) (hfn x)⟩
    rcases hex_n with ⟨n, hn⟩
    have hAn : ((A.image Subtype.val).subtype (fun x => x ∈ S n)).image Subtype.val =
        A.image Subtype.val := by
      apply image_val_subtype
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
      exact hn z hz
    refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
    rw [hS_succ]
    refine Set.mem_union_right _ (Set.mem_iUnion.mpr
      ⟨(A.image Subtype.val).subtype (fun x => x ∈ S n),
        Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨v, ?_⟩⟩⟩)
    rw [hAn]; exact hy
  let witU : ℕ → ℕ → Finset U := fun k v => (wit k v).subtype (fun x => x ∈ U)
  have hwitU_img : ∀ k v, (witU k v).image Subtype.val = wit k v :=
    fun k v => image_val_subtype (fun x => x ∈ U) _ (hwit_sub k v)
  have hctrU : ∀ k v j, ∃ T : Finset U, ∀ A : Finset U, A.image ι = decodeSet j →
      T.image Subtype.val = ctr k v (A.image Subtype.val) := by
    intro k v j
    by_cases h : ∃ A : Finset U, A.image ι = decodeSet j
    · rcases h with ⟨A, hA⟩
      refine ⟨(ctr k v (A.image Subtype.val)).subtype (fun x => x ∈ U), fun A' hA' => ?_⟩
      have e : A' = A := Finset.image_injective hι (hA'.trans hA.symm)
      rw [e]
      exact image_val_subtype (fun x => x ∈ U) _ (hctr_sub k v A)
    · exact ⟨∅, fun A hA => absurd ⟨A, hA⟩ h⟩
  choose ctrU hctrU' using hctrU
  have hpull : ∀ s : Finset ℕ, (∀ x ∈ s, x ∈ Set.range ι) → ∃ A : Finset U, A.image ι = s := by
    intro s hs
    have hsub : (s : Set ℕ) ⊆ ι '' Set.univ := by
      intro x hx
      rcases hs x hx with ⟨u, rfl⟩
      exact ⟨u, Set.mem_univ _, rfl⟩
    rcases Finset.subset_set_image_iff.mp hsub with ⟨A, _, hA⟩
    exact ⟨A, hA⟩
  let a : ℕ → ℕ := mkAssign (fun x => x ∈ Set.range ι)
    (fun p q => ∃ u v : U, min (ι u) (ι v) = p ∧ max (ι u) (ι v) = q ∧ G.Adj u.1 v.1)
    (fun k v => Encodable.encode ((witU k v).image ι).toList)
    (fun k v j => Encodable.encode ((ctrU k v j).image ι).toList)
  have ha_dom : ∀ x, 0 < a (domainKey x) ↔ x ∈ Set.range ι := fun x => mkAssign_dom _ _ _ _ x
  have ha_edge : ∀ u v : U, (ι u ≠ ι v ∧ 0 < a (edgeKey (ι u) (ι v))) ↔ G.Adj u.1 v.1 := by
    intro u v
    constructor
    · rintro ⟨_, hpos⟩
      rcases (mkAssign_edge _ _ _ _ (ι u) (ι v)).mp hpos with ⟨u', v', hmin, hmax, hadj⟩
      have hcases : (ι u' = ι u ∧ ι v' = ι v) ∨ (ι u' = ι v ∧ ι v' = ι u) := by omega
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e1 := hι h1
        have e2 := hι h2
        rw [← e1, ← e2]; exact hadj
      · have e1 := hι h1
        have e2 := hι h2
        rw [← e1, ← e2]; exact hadj.symm
    · intro hadj
      refine ⟨fun heq => ?_, (mkAssign_edge _ _ _ _ (ι u) (ι v)).mpr ⟨u, v, rfl, rfl, hadj⟩⟩
      have e := hι heq
      rw [e] at hadj
      exact hadj.ne rfl
  have hsamp_eq : ∀ (A T : Finset U), sample a (A.image ι) (T.image ι) =
      observed G (A.image Subtype.val) (T.image Subtype.val) := by
    intro A T
    unfold sample observed outside
    rw [Finset.sum_image (fun _ _ _ _ h => hι h),
      Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
    apply Finset.sum_congr rfl
    intro x _
    refine Eq.trans (b := (T.filter fun z => z ∉ A ∧ G.Adj x.1 z.1).card) ?_ ?_
    · symm
      refine Finset.card_bij (fun z _ => ι z) ?_ ?_ ?_
      · intro z hz0
        have hz := Finset.mem_filter.mp hz0
        have he := (ha_edge x z).mpr hz.2.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hz.1, ?_, he.1, he.2⟩
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨w, hwA, hwz⟩
        have e : w = z := hι hwz
        rw [e] at hwA
        exact hz.2.1 hwA
      · intro z1 _ z2 _ h
        exact hι h
      · intro y hy
        rw [Finset.mem_filter] at hy
        rcases Finset.mem_image.mp hy.1 with ⟨z, hzT, rfl⟩
        exact ⟨z, Finset.mem_filter.mpr ⟨hzT, fun hzA => hy.2.1 (Finset.mem_image_of_mem _ hzA),
          (ha_edge x z).mp hy.2.2⟩, rfl⟩
    · refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
      · intro z hz0
        have hz := Finset.mem_filter.mp hz0
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hz.1, ?_, hz.2.2⟩
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨w, hwA, hwz⟩
        have e : w = z := Subtype.ext hwz
        rw [e] at hwA
        exact hz.2.1 hwA
      · intro z1 _ z2 _ h
        exact Subtype.ext h
      · intro y hy
        rw [Finset.mem_filter] at hy
        rcases Finset.mem_image.mp hy.1 with ⟨z, hzT, rfl⟩
        exact ⟨z, Finset.mem_filter.mpr ⟨hzT, fun hzA => hy.2.1 (Finset.mem_image_of_mem _ hzA),
          hy.2.2⟩, rfl⟩
  have haw : ∀ k v, decodeSet (a (witnessKey k v)) = (witU k v).image ι := by
    intro k v
    show decodeSet (mkAssign _ _ _ _ (witnessKey k v)) = _
    rw [mkAssign_wit]; exact decodeSet_encode _
  have hac : ∀ k v j, decodeSet (a (counterKey k v j)) = (ctrU k v j).image ι := by
    intro k v j
    show decodeSet (mkAssign _ _ _ _ (counterKey k v j)) = _
    rw [mkAssign_ctr]; exact decodeSet_encode _
  have ha_cut : ∀ k v j t, (cutTest W k v j t).run a = true := by
    intro k v j t
    by_cases hWk : W k v = true
    · rw [cutTest_run_true W a k v j t hWk, haw k v]
      have hspec := hwit k v hWk
      have himg : (witU k v).image Subtype.val = wit k v := hwitU_img k v
      have hcardU : (witU k v).card = (wit k v).card := by
        rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
      apply decide_eq_true
      refine ⟨?_, ?_, ?_, ?_⟩
      · rcases hspec.1 with ⟨x, hx⟩
        rw [← himg] at hx
        rcases Finset.mem_image.mp hx with ⟨u, hu, _⟩
        exact ⟨ι u, Finset.mem_image_of_mem _ hu⟩
      · rw [Finset.card_image_of_injective _ hι, hcardU]; exact hspec.2.1
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
        exact (ha_dom (ι u)).mpr ⟨u, rfl⟩
      · intro hTdom
        rcases hpull (decodeSet t) (fun y hy => (ha_dom y).mp (hTdom y hy)) with ⟨T, hT⟩
        rw [← hT, hsamp_eq, himg, Finset.card_image_of_injective _ hι, hcardU]
        exact hspec.2.2 _
    · rw [cutTest_run_false W a k v j t hWk, Bool.not_eq_true']
      apply decide_eq_false
      rintro ⟨hAne, hAcard, hAdom, hbound⟩
      have hWf : W k v = false := eq_false_of_ne_true hWk
      rcases hpull (decodeSet j) (fun x hx => (ha_dom x).mp (hAdom x hx)) with ⟨A, hA⟩
      have hctrimg := hctrU' k v j A hA
      rw [hac k v j] at hbound
      have hTdom : ∀ y ∈ (ctrU k v j).image ι, 0 < a (domainKey y) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨u, _, rfl⟩
        exact (ha_dom (ι u)).mpr ⟨u, rfl⟩
      have hbd := hbound hTdom
      rw [← hA, hsamp_eq, hctrimg, Finset.card_image_of_injective _ hι] at hbd
      have hAne' : (A.image Subtype.val).Nonempty := by
        rw [← hA] at hAne
        rcases hAne with ⟨x, hx⟩
        rcases Finset.mem_image.mp hx with ⟨u, hu, _⟩
        exact ⟨u.1, Finset.mem_image_of_mem _ hu⟩
      have hAcard' : (A.image Subtype.val).card ≤ v := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective]
        rw [← hA, Finset.card_image_of_injective _ hι] at hAcard
        exact hAcard
      have hlt := hctr k v (A.image Subtype.val) hWf hAne' hAcard'
      rw [Finset.card_image_of_injective _ Subtype.val_injective] at hlt
      exact absurd hbd (not_le.mpr hlt)
  refine ⟨a, fun n => ?_⟩
  refine ⟨fun i => ⟨a i, Nat.lt_succ_self _⟩, fun j => ?_⟩
  have hpassj : (cutTests W j.1).run a = true := ha_cut _ _ _ _
  refine Eq.trans ?_ hpassj
  have hrad : (cutTests W j.1).radius a ≤ prefixLength (cutTests W) a n :=
    Finset.le_sup (f := fun k => (cutTests W k).radius a) (Finset.mem_range.mpr j.2)
  apply query_run_congr (b := a) (cutTests W j.1)
  · intro i hi
    have hlt : i < prefixLength (cutTests W) a n := lt_of_lt_of_le hi hrad
    simp [padded, hlt]
  · intro i hi
    have hlt : i < prefixLength (cutTests W) a n := lt_of_lt_of_le hi hrad
    simp [padded, hlt]

theorem prove_cheegerDescription : CheegerDescription := by
  intro f useFolner
  constructor
  · rintro ⟨g, hgf, hgeom⟩
    rcases finitePass_of_geometric hgeom with ⟨h01, b, hpass⟩
    exact ⟨g, hgf, h01, b, hpass⟩
  · rintro ⟨g, hgf, h01, b, hpass⟩
    exact ⟨g, hgf, geometric_of_finitePass h01 b hpass⟩

end OMA.P_mo_429662

theorem OMA.solution : type_of% @OMA.S_mo_429662.main :=
  ⟨OMA.P_mo_429662.prove_orderDescription,
   OMA.P_mo_429662.prove_chainDescription,
   OMA.P_mo_429662.prove_dehnDescription,
   OMA.P_mo_429662.prove_cheegerDescription,
   OMA.P_mo_429662.prove_finiteDescription⟩
