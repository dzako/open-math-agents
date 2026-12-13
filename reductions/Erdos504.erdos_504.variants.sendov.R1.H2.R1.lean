import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1
import Mathlib

/-!
Sendov's lower threshold for more than 2^(n-1) points.

A counterexample produces a finite array of directed angles. Measure a half
turn in K = 2n-1 units and replace fractional parts by their ranks on the
N² ordered pairs. Multiplying the integer part by M = N²+1 leaves room
for all ranks. Comparisons with integral translates are then exact, so
the strict inequalities on turns survive the passage to integers.

H1 treats the first two cases by counting exterior points and showing
that no three interior points can form a triangle. H2 asks for the
remaining discrete bound. Only the implication from a geometric
counterexample to a direction array is used.
-/

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H2_R1
open Real EuclideanGeometry Finset

private theorem turn (p q r : ℂ) (_hpq : p ≠ q) (_hqr : q ≠ r) (u v : ℝ)
    (hu : 0 ≤ u) (hu' : u < 2 * Real.pi) (hv : 0 ≤ v) (hv' : v < 2 * Real.pi)
    (pu : ∃ t : ℝ, 0 < t ∧ q - p = (t : ℂ) * Complex.exp ((u : ℂ) * Complex.I))
    (pv : ∃ t : ℝ, 0 < t ∧ r - q = (t : ℂ) * Complex.exp ((v : ℂ) * Complex.I)) :
    |(if u ≤ v then v - u else v - u + 2 * Real.pi) - Real.pi| =
      EuclideanGeometry.angle p q r := by
  obtain ⟨s, hs, es⟩ := pu
  obtain ⟨t, ht, et⟩ := pv
  -- Reverse the incoming ray, choosing its argument so that w - v lies in (-π, π].
  let w := if u ≤ v then u + Real.pi else u - Real.pi
  have hw : Complex.exp ((w : ℂ) * Complex.I) = -Complex.exp ((u : ℂ) * Complex.I) := by
    unfold w
    split <;> push_cast
    · rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    · rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  have hmem : w - v ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    unfold w
    split <;> constructor <;> linarith
  have he : (if u ≤ v then v - u else v - u + 2 * Real.pi) - Real.pi = -(w - v) := by
    unfold w
    split <;> ring
  have ep : p - q = s • Complex.exp ((w : ℂ) * Complex.I) := by
    rw [hw, smul_neg, ← neg_sub q p, es]
    simp
  have er : r - q = t • Complex.exp ((v : ℂ) * Complex.I) := by simp [et]
  unfold EuclideanGeometry.angle
  simp only [vsub_eq_sub]
  rw [ep, er, InnerProductGeometry.angle_smul_left_of_pos _ _ hs,
    InnerProductGeometry.angle_smul_right_of_pos _ _ ht,
    Complex.angle_exp_exp, (toIocMod_eq_self _).2 hmem, he, abs_neg]

private theorem triangle (p q r : ℂ) (hpq : p ≠ q) (_hqr : q ≠ r) (_hpr : p ≠ r) :
    EuclideanGeometry.angle p q r + EuclideanGeometry.angle q r p +
      EuclideanGeometry.angle r p q = Real.pi := by
  exact EuclideanGeometry.angle_add_angle_add_angle_eq_pi r hpq.symm

private theorem positive (p q r : ℂ) (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r)
    (h1 : EuclideanGeometry.angle q r p < Real.pi)
    (h2 : EuclideanGeometry.angle r p q < Real.pi) :
    0 < EuclideanGeometry.angle p q r := by
  refine (EuclideanGeometry.angle_nonneg p q r).lt_of_ne (fun he => ?_)
  rcases EuclideanGeometry.angle_eq_zero_iff_ne_and_wbtw.mp he.symm with ⟨_, hw⟩ | ⟨_, hw⟩
  · have hs : Sbtw ℝ q p r := ⟨hw, hpq, hpr⟩
    exact h2.ne hs.symm.angle₁₂₃_eq_pi
  · have hs : Sbtw ℝ q r p := ⟨hw, hqr.symm, hpr.symm⟩
    exact h1.ne hs.angle₁₂₃_eq_pi

open Finset Real

/-- Rank fractional parts on a finite sample. Strict inequalities at every
integer offset survive, including those that cross the angular cut. -/
private theorem compress {ι : Type*} [Fintype ι] (f : ι → ℝ) (K M : ℕ)
    (hM : Fintype.card ι < M) (h : ∀ i, 0 ≤ f i ∧ f i < 2 * K) :
    ∃ d : ι → ℕ, (∀ i, d i < 2 * (K*M)) ∧ ∀ i j (a b : ℕ),
      f i + a < f j + b ↔ d i + a*M < d j + b*M := by
  classical
  let z (i : ι) := ⌊f i⌋₊
  let r (i : ι) : ℝ := f i - z i
  have hr (i) : 0 ≤ r i ∧ r i < 1 := by
    unfold r z
    constructor
    · exact sub_nonneg.mpr (Nat.floor_le (h i).1)
    · linarith [Nat.lt_floor_add_one (f i)]
  let L (i) := univ.filter (fun j => r j < r i)
  have hc (i) : (L i).card < M := lt_of_le_of_lt (card_le_univ _) hM
  have rank (i j) : r i < r j ↔ (L i).card < (L j).card := by
    constructor
    · intro lt
      apply card_lt_card
      have sub : L i ⊆ L j := fun k hk =>
        mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hk).2 lt⟩
      exact ⟨sub, fun g => (lt_irrefl (r i)) (mem_filter.mp (g (mem_filter.mpr ⟨mem_univ _,lt⟩))).2⟩
    · intro lt
      by_contra! le
      have sub : L j ⊆ L i := fun k hk =>
        mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hk).2 le⟩
      exact (not_le.mpr lt) (card_le_card sub)
  have bound (p q : ℕ) (i : ι) (lt : p < q) : p*M + (L i).card < q*M := by
    have hu := Nat.mul_le_mul_right M lt
    rw [Nat.succ_mul] at hu
    exact lt_of_lt_of_le (Nat.add_lt_add_left (hc i) _) hu
  refine ⟨fun i => z i*M + (L i).card,?_,?_⟩
  · intro i
    rw [← mul_assoc]
    exact bound _ _ i ((Nat.floor_lt (h i).1).mpr (by push_cast; exact (h i).2))
  · intro i j a b
    change f i + a < f j + b ↔ z i*M + (L i).card + a*M < z j*M + (L j).card + b*M
    rw [add_right_comm,add_right_comm (z j*M),← Nat.add_mul,← Nat.add_mul]
    have hfi : f i + a = ((z i + a : ℕ) : ℝ) + r i := by unfold r; push_cast; ring
    have hfj : f j + b = ((z j + b : ℕ) : ℝ) + r j := by unfold r; push_cast; ring
    rw [hfi,hfj]
    rcases lt_trichotomy (z i+a) (z j+b) with lt|eq|gt
    · have hlt : ((z i+a : ℕ) : ℝ) + 1 ≤ ((z j+b : ℕ) : ℝ) := by exact_mod_cast lt
      exact iff_of_true (by linarith [(hr i).2,(hr j).1]) (by have := bound _ _ i lt; omega)
    · rw [eq,add_lt_add_iff_left,add_lt_add_iff_left]
      exact rank i j
    · have hgt : ((z j+b : ℕ) : ℝ) + 1 ≤ ((z i+a : ℕ) : ℝ) := by exact_mod_cast gt
      exact iff_of_false (by linarith [(hr j).2,(hr i).1]) (by have := bound _ _ j gt; omega)

private theorem shift_turn {x y : ℝ} {a b K M : ℕ}
    (ha : a < 2*(K*M)) (hb : b < 2*(K*M))
    (h : ∀ i j : ℕ, x + i < y + j ↔ a + i*M < b + j*M)
    (g : ∀ i j : ℕ, y + i < x + j ↔ b + i*M < a + j*M)
    (l u : ℕ) (hl : (l:ℝ) < (if x ≤ y then y-x else y-x+2*K))
    (hu : (if x ≤ y then y-x else y-x+2*K) < (u:ℝ)) :
    l*M < (b+2*(K*M)-a)%(2*(K*M)) ∧ (b+2*(K*M)-a)%(2*(K*M)) < u*M := by
  split_ifs at hl hu with he
  · have hlo := (h l 0).mp (by push_cast; linarith)
    have hhi := (g 0 u).mp (by push_cast; linarith)
    rw [zero_mul] at hlo hhi
    rw [show b+2*(K*M)-a = b-a+2*(K*M) by omega, Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    omega
  · have hlo := (h l (2*K)).mp (by push_cast; linarith)
    have hhi := (g (2*K) u).mp (by push_cast; linarith)
    have hab := (g 0 0).mp (by push_cast; linarith)
    rw [mul_assoc] at hlo hhi
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

private theorem direction_sum {x y z k : ℝ} :
    let a := if x ≤ y then y-x else y-x+2*k
    let b := if y ≤ z then z-y else z-y+2*k
    let c := if z ≤ x then x-z else x-z+2*k
    a+b+c = 0 ∨ a+b+c = 2*k ∨ a+b+c = 4*k := by
  dsimp only
  split_ifs <;> first | left; linarith | right; left; linarith | right; right; linarith

private theorem signs {a b c k : ℝ}
    (h : a+b+c = 0 ∨ a+b+c = 2*k ∨ a+b+c = 4*k)
    (s : |a-k| + |b-k| + |c-k| = k)
    (ha : 0 < |a-k| ∧ |a-k| < k-2)
    (hb : 0 < |b-k| ∧ |b-k| < k-2)
    (hc : 0 < |c-k| ∧ |c-k| < k-2) :
    (2 < a ∧ a < k ∧ 2 < b ∧ b < k ∧ 2 < c ∧ c < k) ∨
    (k < a ∧ a < 2*k-2 ∧ k < b ∧ b < 2*k-2 ∧ k < c ∧ c < 2*k-2) := by
  rcases h with h | h | h
  · linarith [(abs_lt.mp ha.2).1,(abs_lt.mp hb.2).1,(abs_lt.mp hc.2).1]
  · have ea : |a-k| = -(a-k) := by linarith [neg_le_abs (a-k),neg_le_abs (b-k),neg_le_abs (c-k)]
    have eb : |b-k| = -(b-k) := by linarith [neg_le_abs (a-k),neg_le_abs (b-k),neg_le_abs (c-k)]
    have ec : |c-k| = -(c-k) := by linarith [neg_le_abs (a-k),neg_le_abs (b-k),neg_le_abs (c-k)]
    left; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · have ea : |a-k| = a-k := by linarith [le_abs_self (a-k),le_abs_self (b-k),le_abs_self (c-k)]
    have eb : |b-k| = b-k := by linarith [le_abs_self (a-k),le_abs_self (b-k),le_abs_self (c-k)]
    have ec : |c-k| = c-k := by linarith [le_abs_self (a-k),le_abs_self (b-k),le_abs_self (c-k)]
    right; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem shift_hi {x y : ℝ} {a b K M : ℕ} (hk : 2 < (K:ℝ))
    (ha : a < 2*(K*M)) (hb : b < 2*(K*M))
    (h : ∀ i j : ℕ, x + i < y + j ↔ a + i*M < b + j*M)
    (g : ∀ i j : ℕ, y + i < x + j ↔ b + i*M < a + j*M)
    (hl : (K:ℝ) < (if x ≤ y then y-x else y-x+2*K))
    (hu : (if x ≤ y then y-x else y-x+2*K) < 2*(K:ℝ)-2) :
    K*M < (b+2*(K*M)-a)%(2*(K*M)) ∧ (b+2*(K*M)-a)%(2*(K*M)) + 2*M < 2*(K*M) := by
  have hh : 2 ≤ 2*K := by
    have : 2 < K := by exact_mod_cast hk
    omega
  have hu' : (if x ≤ y then y-x else y-x+2*K) < ((2*K-2:ℕ):ℝ) := by
    rw [Nat.cast_sub hh]; push_cast; exact hu
  obtain ⟨l,u⟩ := shift_turn ha hb h g K (2*K-2) hl hu'
  rw [Nat.sub_mul,mul_assoc] at u
  exact ⟨l,by omega⟩

open Real EuclideanGeometry

private theorem phase (w : ℂ) : ∃ t : ℝ, (0 ≤ t ∧ t < 2*π) ∧
    (w ≠ 0 → ∃ s : ℝ, 0 < s ∧ w = (s:ℂ)*Complex.exp ((t:ℂ)*Complex.I)) := by
  by_cases hn : 0 ≤ w.arg
  · exact ⟨w.arg, ⟨hn,by linarith [Complex.arg_le_pi w,Real.pi_pos]⟩,
      fun h => ⟨‖w‖,norm_pos_iff.mpr h,(Complex.norm_mul_exp_arg_mul_I w).symm⟩⟩
  refine ⟨w.arg + 2*π,⟨by linarith [Complex.neg_pi_lt_arg w,Real.pi_pos],by linarith⟩,
    fun h => ⟨‖w‖,norm_pos_iff.mpr h,?_⟩⟩
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I,mul_one,Complex.norm_mul_exp_arg_mul_I]

private theorem scaled {N K : ℕ} (p : Fin N → ℂ) (inj : Function.Injective p)
    (hk : 2 < (K:ℝ)) :
    ∃ f : Fin N × Fin N → ℝ, (∀ i, 0 ≤ f i ∧ f i < 2*K) ∧
    ∀ x y z, x ≠ y → y ≠ z →
      |(if f (x,y) ≤ f (y,z) then f (y,z)-f (x,y) else f (y,z)-f (x,y)+2*K) - K| =
        angle (p x) (p y) (p z) * (K / π) := by
  choose t ht hp using fun i : Fin N × Fin N => phase (p i.2 - p i.1)
  have hc : 0 < (K:ℝ)/π := div_pos (by linarith) Real.pi_pos
  have he : π * ((K:ℝ)/π) = K := by field_simp
  refine ⟨fun i => t i * (K / π),?_,?_⟩
  · intro i
    exact ⟨mul_nonneg (ht i).1 hc.le,by linarith [mul_lt_mul_of_pos_right (ht i).2 hc]⟩
  · intro x y z xy yz
    have hu := ht (x,y)
    have hv := ht (y,z)
    have ee := turn (p x) (p y) (p z) (inj.ne xy) (inj.ne yz) (t (x,y)) (t (y,z))
      hu.1 hu.2 hv.1 hv.2 (hp (x,y) (sub_ne_zero.mpr (inj.ne xy.symm)))
      (hp (y,z) (sub_ne_zero.mpr (inj.ne yz.symm)))
    rw [← ee, ← abs_of_pos hc, ← abs_mul]
    simp only [abs_of_pos hc, mul_le_mul_iff_left₀ hc]
    congr 1
    split_ifs <;> linarith

private theorem antisym_dir {N K M : ℕ} (p : Fin N → ℂ) (inj : Function.Injective p)
    (f : Fin N × Fin N → ℝ) (d : Fin N × Fin N → ℕ)
    (ht : ∀ x y z, x ≠ y → y ≠ z →
      |(if f (x,y) ≤ f (y,z) then f (y,z)-f (x,y) else f (y,z)-f (x,y)+2*K) - K| =
        angle (p x) (p y) (p z) * (K / π))
    (hs : ∀ i j (a b : ℕ), f i + a < f j + b ↔ d i + a*M < d j + b*M)
    (x y : Fin N) (xy : x ≠ y) : d (y,x) + K*M = d (x,y) ∨ d (x,y) + K*M = d (y,x) := by
  have eq := ht x y x xy xy.symm
  rw [EuclideanGeometry.angle_self_of_ne (inj.ne xy),zero_mul,abs_eq_zero] at eq
  have aux (i j) (e : f i + K = f j) : d i + K*M = d j := by
    have h1 := (hs i j K 0)
    have h2 := (hs j i 0 K)
    simp [e] at h1 h2
    omega
  split_ifs at eq
  · right; apply aux; linarith
  · left; apply aux; linarith

open Real EuclideanGeometry

private theorem grid {N K M : ℕ} (p : Fin N → ℂ) (inj : Function.Injective p)
    (hk : 2 < (K:ℝ)) (hm : M = N*N+1)
    (avoid : ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      angle (p x) (p y) (p z) < (1-2/(K:ℝ))*π) :
    ∃ d : Fin N → Fin N → ℕ, (∀ x y, d x y < 2*(K*M)) ∧
      (∀ x y, x ≠ y → d y x + K*M = d x y ∨ d x y + K*M = d y x) ∧
      ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
        let D := K*M
        let A := 2*M
        let a := (d y z + 2*D - d x y) % (2*D)
        let b := (d z x + 2*D - d y z) % (2*D)
        let c := (d x y + 2*D - d z x) % (2*D)
        (A < a ∧ a < D ∧ A < b ∧ b < D ∧ A < c ∧ c < D) ∨
        (D < a ∧ a + A < 2*D ∧ D < b ∧ b + A < 2*D ∧ D < c ∧ c + A < 2*D) := by
  obtain ⟨f,hf,ht⟩ := scaled p inj hk
  obtain ⟨d,hd,hs⟩ := compress f K M (by simp [hm]) hf
  refine ⟨fun x y => d (x,y),fun x y => hd (x,y),antisym_dir p inj f d ht hs,?_⟩
  have kp : 0 < (K:ℝ) := by linarith
  have pm : (1-2/(K:ℝ))*π < π := by
    have hh : 0 < 2/(K:ℝ) * π := by positivity
    linarith
  have ang (x y z : Fin N) (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) :
      0 < angle (p x) (p y) (p z) * (K / π) ∧
      angle (p x) (p y) (p z) * (K / π) < K - (2:ℝ) := by
    have ha := positive (p x) (p y) (p z) (inj.ne xy) (inj.ne yz) (inj.ne xz)
      ((avoid y z x yz xz.symm xy.symm).trans pm) ((avoid z x y xz.symm xy yz.symm).trans pm)
    constructor
    · exact mul_pos ha (by positivity)
    · apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right (avoid x y z xy yz xz)
        (show 0 < (K:ℝ)/π by positivity))
      field_simp
  intro x y z xy yz xz
  have s := triangle (p x) (p y) (p z) (inj.ne xy) (inj.ne yz) (inj.ne xz)
  have ss : angle (p x) (p y) (p z) * (K / π) + angle (p y) (p z) (p x) * (K / π) +
      angle (p z) (p x) (p y) * (K / π) = K := by
    rw [← add_mul,← add_mul,s]; field_simp
  have h1 := ang x y z xy yz xz
  have h2 := ang y z x yz xz.symm xy.symm
  have h3 := ang z x y xz.symm xy yz.symm
  rw [← ht x y z xy yz] at h1 ss
  rw [← ht y z x yz xz.symm] at h2 ss
  rw [← ht z x y xz.symm xy] at h3 ss
  have g := signs (direction_sum (x:=f (x,y)) (y:=f (y,z)) (z:=f (z,x)) (k:=K)) ss h1 h2 h3
  rcases g with ⟨al,au,bl,bu,cl,cu⟩|⟨al,au,bl,bu,cl,cu⟩
  · have lo (i j) := shift_turn (hd i) (hd j) (hs i j) (hs j i) 2 K
    have aa := lo (x,y) (y,z) (by push_cast; exact al) au
    have bb := lo (y,z) (z,x) (by push_cast; exact bl) bu
    have cc := lo (z,x) (x,y) (by push_cast; exact cl) cu
    exact Or.inl ⟨aa.1,aa.2,bb.1,bb.2,cc⟩
  · have hi (i j) := shift_hi hk (hd i) (hd j) (hs i j) (hs j i)
    have aa := hi (x,y) (y,z) al au
    have bb := hi (y,z) (z,x) bl bu
    have cc := hi (z,x) (x,y) cl cu
    exact Or.inr ⟨aa.1,aa.2,bb.1,bb.2,cc⟩

def H1 : Prop :=
  ∀ {n N K M D A : ℕ}, 3 ≤ n → n ≤ 4 → N = 2^(n-1)+1 →
    K = 2*n-1 → M = N*N+1 → D = K*M → A = 2*M →
    ∀ d : Fin N → Fin N → ℕ, (∀ x y, d x y < 2*D) →
    (∀ x y, x ≠ y → d y x + D = d x y ∨ d x y + D = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let a := (d y z + 2*D - d x y) % (2*D)
      let b := (d z x + 2*D - d y z) % (2*D)
      let c := (d x y + 2*D - d z x) % (2*D)
      (A < a ∧ a < D ∧ A < b ∧ b < D ∧ A < c ∧ c < D) ∨
      (D < a ∧ a + A < 2*D ∧ D < b ∧ b + A < 2*D ∧ D < c ∧ c + A < 2*D)) → False

def H2 : Prop :=
  ∀ {n N K M D A : ℕ}, 5 ≤ n → N = 2^(n-1)+1 →
    K = 2*n-1 → M = N*N+1 → D = K*M → A = 2*M →
    ∀ d : Fin N → Fin N → ℕ, (∀ x y, d x y < 2*D) →
    (∀ x y, x ≠ y → d y x + D = d x y ∨ d x y + D = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let a := (d y z + 2*D - d x y) % (2*D)
      let b := (d z x + 2*D - d y z) % (2*D)
      let c := (d x y + 2*D - d z x) % (2*D)
      (A < a ∧ a < D ∧ A < b ∧ b < D ∧ A < c ∧ c < D) ∨
      (D < a ∧ a + A < 2*D ∧ D < b ∧ b + A < 2*D ∧ D < c ∧ c + A < 2*D)) → False

theorem main : H1 → H2 → OMA.R_Erdos504_erdos_504_variants_sendov_R1.H2 := by
  intro small large n hn S size
  classical
  by_contra! h
  let N := 2^(n-1)+1
  let K := 2*n-1
  let M := N*N+1
  have hk : 2 < (K:ℝ) := by exact_mod_cast (show 2 < K by unfold K; omega)
  obtain ⟨T,ts,ht⟩ := Finset.exists_subset_card_eq (show N ≤ S.card from size)
  let e : (↥T) ≃ Fin N := T.equivFinOfCardEq ht
  let p (i : Fin N) := (e.symm i).val
  have pinj : Function.Injective p := fun _ _ g => e.symm.injective (Subtype.ext g)
  have pm (i) : p i ∈ S := ts (e.symm i).property
  have avoid : ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      angle (p x) (p y) (p z) < (1-2/(K:ℝ))*π := by
    intro x y z xy yz xz
    have eq : (K:ℝ) = 2*(n:ℝ)-1 := by unfold K; rw [Nat.cast_sub (by omega)]; push_cast; rfl
    rw [eq]
    exact h _ (pm x) _ (pm y) _ (pm z) (pinj.ne xy) (pinj.ne yz.symm) (pinj.ne xz)
  obtain ⟨d,hd,opp,tri⟩ := grid (M:=M) p pinj hk rfl avoid
  by_cases hs : n ≤ 4
  · exact small hn hs rfl rfl rfl rfl rfl d hd opp tri
  · exact large (n:=n) (by omega) rfl rfl rfl rfl rfl d hd opp tri

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H2_R1
