import OMAStatements.S_mo_165301
import Mathlib

open scoped commutatorElement

namespace OMA.P_mo_165301

structure G6 where
  i : ZMod 3
  j : ZMod 3
  w : ZMod 3
  u1 : ZMod 3
  u2 : ZMod 3
  z : ZMod 3
  deriving DecidableEq

def equivProd : G6 ≃ ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 where
  toFun x := (x.i, x.j, x.w, x.u1, x.u2, x.z)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv x := by cases x; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _, _⟩; rfl

instance : Fintype G6 := Fintype.ofEquiv _ equivProd.symm

lemma G6.ext {x y : G6} (hi : x.i = y.i) (hj : x.j = y.j) (hw : x.w = y.w)
    (hu1 : x.u1 = y.u1) (hu2 : x.u2 = y.u2) (hz : x.z = y.z) : x = y := by
  cases x; cases y; simp_all

def G6.one : G6 := ⟨0, 0, 0, 0, 0, 0⟩

def G6.mul (x y : G6) : G6 :=
  let f := 2 * (x.i ^ 2 * y.i + x.i * y.i ^ 2)
  { i := x.i + y.i
    j := x.j + y.j
    w := x.w + y.w - y.i * x.j
    u1 := x.u1 + y.u1 + f
    u2 := x.u2 + y.u2 + y.i * x.w - x.j * 2 * y.i * (y.i - 1)
    z := x.z + y.z + y.i * x.u2 + 2 * y.i * (y.i - 1) * x.w + y.j * x.u1 +
      f * (x.j + y.j) + 2 * y.i * (y.i - 1) * x.j }

def G6.inv (x : G6) : G6 :=
  { i := -x.i
    j := -x.j
    w := -x.w - x.i * x.j
    u1 := -x.u1
    u2 := -x.u2 + x.i * x.w - x.j * x.i * (x.i + 1)
    z := -x.z + x.i * x.u2 - 2 * x.i * (x.i + 1) * x.w + x.j * x.u1 -
      2 * x.i * (x.i + 1) * x.j }

instance : One G6 := ⟨G6.one⟩
instance : Mul G6 := ⟨G6.mul⟩
instance : Inv G6 := ⟨G6.inv⟩

lemma G6.one_def : (1 : G6) = G6.one := rfl
lemma G6.mul_def (x y : G6) : x * y = G6.mul x y := rfl
lemma G6.inv_def (x : G6) : x⁻¹ = G6.inv x := rfl

lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

lemma z3_a11 : (1 : ZMod 3) + 1 = 2 := rfl
lemma z3_a12 : (1 : ZMod 3) + 2 = 0 := rfl
lemma z3_a21 : (2 : ZMod 3) + 1 = 0 := rfl
lemma z3_a22 : (2 : ZMod 3) + 2 = 1 := rfl
lemma z3_s11 : (1 : ZMod 3) - 1 = 0 := rfl
lemma z3_s21 : (2 : ZMod 3) - 1 = 1 := rfl
lemma z3_s12 : (1 : ZMod 3) - 2 = 2 := rfl
lemma z3_s22 : (2 : ZMod 3) - 2 = 0 := rfl
lemma z3_m22 : (2 : ZMod 3) * 2 = 1 := rfl
lemma z3_p22 : (2 : ZMod 3) ^ 2 = 1 := rfl
lemma z3_neg1 : -(1 : ZMod 3) = 2 := rfl
lemma z3_neg2 : -(2 : ZMod 3) = 1 := rfl

lemma zmod3_n3 : (3 : ZMod 3) = 0 := rfl
lemma zmod3_n6 : (6 : ZMod 3) = 0 := rfl
lemma zmod3_n9 : (9 : ZMod 3) = 0 := rfl
lemma zmod3_n12 : (12 : ZMod 3) = 0 := rfl
lemma zmod3_n15 : (15 : ZMod 3) = 0 := rfl
lemma zmod3_n18 : (18 : ZMod 3) = 0 := rfl
lemma zmod3_n21 : (21 : ZMod 3) = 0 := rfl
lemma zmod3_n24 : (24 : ZMod 3) = 0 := rfl
lemma zmod3_n27 : (27 : ZMod 3) = 0 := rfl
lemma zmod3_n30 : (30 : ZMod 3) = 0 := rfl
lemma zmod3_n36 : (36 : ZMod 3) = 0 := rfl
lemma zmod3_n39 : (39 : ZMod 3) = 0 := rfl
lemma zmod3_n42 : (42 : ZMod 3) = 0 := rfl
lemma zmod3_n45 : (45 : ZMod 3) = 0 := rfl
lemma zmod3_n48 : (48 : ZMod 3) = 0 := rfl

instance : Group G6 where
  mul_assoc x y z := by
    rcases x with ⟨i1, j1, w1, u11, u21, z1⟩
    rcases y with ⟨i2, j2, w2, u12, u22, z2⟩
    rcases z with ⟨i3, j3, w3, u13, u23, z3⟩
    apply G6.ext <;> simp only [G6.mul_def, G6.mul]
    · ring
    · ring
    · ring
    · ring
    · rcases zmod3_cases i1 with rfl | rfl | rfl <;>
        rcases zmod3_cases i2 with rfl | rfl | rfl <;>
        rcases zmod3_cases i3 with rfl | rfl | rfl <;>
        (simp only [zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one,
          zero_sub, sub_zero, neg_zero, one_pow, z3_a11, z3_a12, z3_a21, z3_a22,
          z3_s11, z3_s21, z3_s12, z3_s22, z3_m22, z3_p22, z3_neg1, z3_neg2] <;>
        rw [← sub_eq_zero] <;> (try ring_nf) <;>
        (try simp only [zmod3_n3, zmod3_n6, zmod3_n9, zmod3_n12, zmod3_n15, zmod3_n18,
          zmod3_n21, zmod3_n24, zmod3_n27, zmod3_n30, zmod3_n36,
          mul_zero, zero_mul, neg_zero, add_zero, zero_add, sub_zero]))
    · rcases zmod3_cases i1 with rfl | rfl | rfl <;>
        rcases zmod3_cases i2 with rfl | rfl | rfl <;>
        rcases zmod3_cases i3 with rfl | rfl | rfl <;>
        (simp only [zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one,
          zero_sub, sub_zero, neg_zero, one_pow, z3_a11, z3_a12, z3_a21, z3_a22,
          z3_s11, z3_s21, z3_s12, z3_s22, z3_m22, z3_p22, z3_neg1, z3_neg2] <;>
        rw [← sub_eq_zero] <;> (try ring_nf) <;>
        (try simp only [zmod3_n3, zmod3_n6, zmod3_n9, zmod3_n12, zmod3_n15, zmod3_n18,
          zmod3_n21, zmod3_n24, zmod3_n27, zmod3_n30, zmod3_n36,
          mul_zero, zero_mul, neg_zero, add_zero, zero_add, sub_zero]))
  one_mul x := by
    rcases x with ⟨i, j, w, u1, u2, z⟩
    apply G6.ext <;> simp only [G6.mul_def, G6.one_def, G6.mul, G6.one] <;> ring
  mul_one x := by
    rcases x with ⟨i, j, w, u1, u2, z⟩
    apply G6.ext <;> simp only [G6.mul_def, G6.one_def, G6.mul, G6.one] <;> ring
  inv_mul_cancel x := by
    rcases x with ⟨i, j, w, u1, u2, z⟩
    apply G6.ext <;> simp only [G6.mul_def, G6.inv_def, G6.one_def, G6.mul, G6.inv, G6.one]
    · ring
    · ring
    · ring
    · ring
    · rcases zmod3_cases i with rfl | rfl | rfl <;>
        (simp only [zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one,
          zero_sub, sub_zero, neg_zero, one_pow, z3_a11, z3_a12, z3_a21, z3_a22,
          z3_s11, z3_s21, z3_s12, z3_s22, z3_m22, z3_p22, z3_neg1, z3_neg2] <;>
        rw [← sub_eq_zero] <;> (try ring_nf) <;>
        (try simp only [zmod3_n3, zmod3_n6, zmod3_n9, zmod3_n12, zmod3_n15, zmod3_n18,
          zmod3_n21, zmod3_n24, zmod3_n27, zmod3_n30, zmod3_n36,
          mul_zero, zero_mul, neg_zero, add_zero, zero_add, sub_zero]))
    · rcases zmod3_cases i with rfl | rfl | rfl <;>
        (simp only [zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one,
          zero_sub, sub_zero, neg_zero, one_pow, z3_a11, z3_a12, z3_a21, z3_a22,
          z3_s11, z3_s21, z3_s12, z3_s22, z3_m22, z3_p22, z3_neg1, z3_neg2] <;>
        rw [← sub_eq_zero] <;> (try ring_nf) <;>
        (try simp only [zmod3_n3, zmod3_n6, zmod3_n9, zmod3_n12, zmod3_n15, zmod3_n18,
          zmod3_n21, zmod3_n24, zmod3_n27, zmod3_n30, zmod3_n36,
          mul_zero, zero_mul, neg_zero, add_zero, zero_add, sub_zero]))

lemma card_G6 : Nat.card G6 = 3 ^ 6 := by
  rw [Nat.card_congr equivProd]
  simp [Nat.card_prod]

def ga : G6 := ⟨1, 0, 0, 0, 0, 0⟩
def gb : G6 := ⟨0, 1, 0, 0, 0, 0⟩
def gw : G6 := ⟨0, 0, 1, 0, 0, 0⟩
def gu1 : G6 := ⟨0, 0, 0, 1, 0, 0⟩
def gu2 : G6 := ⟨0, 0, 0, 0, 1, 0⟩
def gz : G6 := ⟨0, 0, 0, 0, 0, 1⟩

lemma ga_mul_gb_ne : ga * gb ≠ gb * ga := by decide

lemma ga_pow_three : ga ^ 3 = gu1 := by decide
lemma comm_ga_gb : ⁅ga, gb⁆ = ⟨0, 0, 1, 0, 2, 1⟩ := by decide
lemma comm_gu1_gb : ⁅gu1, gb⁆ = gz := by decide

lemma mul_Z3_left (x y : G6) (hx : x.i = 0 ∧ x.j = 0) (hy : y.i = 0 ∧ y.j = 0) :
    x * y = ⟨0, 0, x.w + y.w, x.u1 + y.u1, x.u2 + y.u2, x.z + y.z⟩ := by
  apply G6.ext <;> simp only [G6.mul_def, G6.mul] <;> simp [hx.1, hx.2, hy.1, hy.2]

lemma inv_Z3 (x : G6) (hx : x.i = 0 ∧ x.j = 0) :
    x⁻¹ = ⟨0, 0, -x.w, -x.u1, -x.u2, -x.z⟩ := by
  apply G6.ext <;> simp only [G6.inv_def, G6.inv] <;> simp [hx.1, hx.2]

def Z3 : Subgroup G6 where
  carrier := {g : G6 | g.i = 0 ∧ g.j = 0}
  mul_mem' hx hy := by
    simp only [Set.mem_setOf_eq, G6.mul_def, G6.mul]
    exact ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' hx := by
    simp only [Set.mem_setOf_eq, G6.inv_def, G6.inv]
    exact ⟨by simp [hx.1], by simp [hx.2]⟩

lemma Z3_normal : Z3.Normal := by
  constructor
  intro n hn g
  change n.i = 0 ∧ n.j = 0 at hn
  change (g * n * g⁻¹).i = 0 ∧ (g * n * g⁻¹).j = 0
  simp only [G6.mul_def, G6.inv_def, G6.mul, G6.inv]
  exact ⟨by simp [hn.1], by simp [hn.2]⟩

def Z2 : Subgroup G6 where
  carrier := {g : G6 | g.i = 0 ∧ g.j = 0 ∧ g.w = 0}
  mul_mem' hx hy := by
    simp only [Set.mem_setOf_eq, G6.mul_def, G6.mul]
    exact ⟨by simp [hx.1, hy.1], by simp [hx.2.1, hy.2.1], by simp [hx.2.2, hy.2.2, hx.2.1, hy.1]⟩
  one_mem' := ⟨rfl, rfl, rfl⟩
  inv_mem' hx := by
    simp only [Set.mem_setOf_eq, G6.inv_def, G6.inv]
    exact ⟨by simp [hx.1], by simp [hx.2.1], by simp [hx.2.2, hx.1]⟩

def Z1 : Subgroup G6 where
  carrier := {g : G6 | g.i = 0 ∧ g.j = 0 ∧ g.w = 0 ∧ g.u1 = 0 ∧ g.u2 = 0}
  mul_mem' hx hy := by
    simp only [Set.mem_setOf_eq, G6.mul_def, G6.mul]
    refine ⟨by simp [hx.1, hy.1], by simp [hx.2.1, hy.2.1], by simp [hx.2.2.1, hy.2.2.1, hy.2.1, hy.1],
      by simp [hx.2.2.2.1, hy.2.2.2.1, hx.1, hy.1], by simp [hx.2.2.2.2, hy.2.2.2.2, hx.2.1, hy.1, hx.2.2.1]⟩
  one_mem' := ⟨rfl, rfl, rfl, rfl, rfl⟩
  inv_mem' hx := by
    simp only [Set.mem_setOf_eq, G6.inv_def, G6.inv]
    refine ⟨by simp [hx.1], by simp [hx.2.1], by simp [hx.2.2.1, hx.1],
      by simp [hx.2.2.2.1], by simp [hx.2.2.2.2, hx.1]⟩

def Kcomm : Subgroup G6 where
  carrier := {g : G6 | g.i = 0 ∧ g.j = 0 ∧ g.u1 = 0}
  mul_mem' hx hy := by
    simp only [Set.mem_setOf_eq, G6.mul_def, G6.mul]
    exact ⟨by simp [hx.1, hy.1], by simp [hx.2.1, hy.2.1], by simp [hx.2.2, hy.2.2, hx.1, hy.1]⟩
  one_mem' := ⟨rfl, rfl, rfl⟩
  inv_mem' hx := by
    simp only [Set.mem_setOf_eq, G6.inv_def, G6.inv]
    exact ⟨by simp [hx.1], by simp [hx.2.1], by simp [hx.2.2]⟩

lemma comm_mem_Kcomm (x y : G6) : ⁅x, y⁆ ∈ Kcomm := by
  rcases x with ⟨ix, jx, wx, u1x, u2x, zx⟩
  rcases y with ⟨iy, jy, wy, u1y, u2y, zy⟩
  rw [commutatorElement_def]
  change _ ∧ _ ∧ _
  simp only [G6.mul_def, G6.inv_def, G6.mul, G6.inv]
  refine ⟨by ring, by ring, ?_⟩
  rcases zmod3_cases ix with rfl | rfl | rfl <;>
    rcases zmod3_cases iy with rfl | rfl | rfl <;>
    (rw [← sub_eq_zero] <;> (try ring_nf) <;>
      (try simp only [zmod3_n3, zmod3_n6, zmod3_n9, zmod3_n12, zmod3_n15, zmod3_n18,
        zmod3_n21, zmod3_n24, zmod3_n27, zmod3_n30, zmod3_n36,
        mul_zero, zero_mul, neg_zero, add_zero, zero_add, sub_zero]))

lemma comm_mem_Z3 (x y : G6) : ⁅x, y⁆ ∈ Z3 := by
  have h := comm_mem_Kcomm x y
  exact ⟨h.1, h.2.1⟩

lemma Z3_pow_three (x : G6) (hx : x ∈ Z3) : x ^ 3 = 1 := by
  rcases x with ⟨i, j, w, u1, u2, z⟩
  change i = 0 ∧ j = 0 at hx
  rcases hx with ⟨rfl, rfl⟩
  have hsq : (⟨0, 0, w, u1, u2, z⟩ : G6) * ⟨0, 0, w, u1, u2, z⟩ =
      ⟨0, 0, w + w, u1 + u1, u2 + u2, z + z⟩ :=
    mul_Z3_left _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  rw [pow_succ, pow_two, hsq]
  rw [mul_Z3_left _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩]
  apply G6.ext <;> simp only [G6.one_def, G6.one] <;>
    (rw [← sub_eq_zero] <;> (try ring_nf) <;>
      (try simp only [zmod3_n3, zmod3_n6, zmod3_n9, zmod3_n12,
        mul_zero, zero_mul, neg_zero, add_zero, zero_add, sub_zero]))

lemma pow_three_mem_Z2 (g : G6) : g ^ 3 ∈ Z2 := by
  rcases g with ⟨i, j, w, u1, u2, z⟩
  change _ ∧ _ ∧ _
  simp only [pow_succ, pow_zero, one_mul, G6.mul_def, G6.mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_eq_zero]; (try ring_nf); simp only [zmod3_n3, mul_zero, zero_mul, neg_zero, add_zero, zero_add, sub_zero]
  · rw [← sub_eq_zero]; (try ring_nf); simp only [zmod3_n3, mul_zero, zero_mul, neg_zero, add_zero, zero_add, sub_zero]
  · rcases zmod3_cases i with rfl | rfl | rfl <;>
      rcases zmod3_cases j with rfl | rfl | rfl <;>
      (rw [← sub_eq_zero] <;> (try ring_nf) <;>
        (try simp only [zmod3_n3, zmod3_n6, zmod3_n9, zmod3_n12, zmod3_n15, zmod3_n18,
          zmod3_n21, zmod3_n24, zmod3_n27, zmod3_n30, zmod3_n36,
          mul_zero, zero_mul, neg_zero, add_zero, zero_add, sub_zero]))

lemma pow_zmod_gw (k : ZMod 3) : gw ^ k.val = ⟨0, 0, k, 0, 0, 0⟩ := by
  rcases zmod3_cases k with rfl | rfl | rfl <;> decide
lemma pow_zmod_gu1 (k : ZMod 3) : gu1 ^ k.val = ⟨0, 0, 0, k, 0, 0⟩ := by
  rcases zmod3_cases k with rfl | rfl | rfl <;> decide
lemma pow_zmod_gu2 (k : ZMod 3) : gu2 ^ k.val = ⟨0, 0, 0, 0, k, 0⟩ := by
  rcases zmod3_cases k with rfl | rfl | rfl <;> decide
lemma pow_zmod_gz (k : ZMod 3) : gz ^ k.val = ⟨0, 0, 0, 0, 0, k⟩ := by
  rcases zmod3_cases k with rfl | rfl | rfl <;> decide

lemma mem_closure_Z3 (H : Subgroup G6) (hw : gw ∈ H) (hu1 : gu1 ∈ H)
    (hu2 : gu2 ∈ H) (hz : gz ∈ H) {x : G6} (hx : x ∈ Z3) : x ∈ H := by
  rcases x with ⟨i, j, w, u1, u2, z⟩
  change i = 0 ∧ j = 0 at hx
  rcases hx with ⟨rfl, rfl⟩
  have heq : (⟨0, 0, w, u1, u2, z⟩ : G6) =
      gw ^ w.val * gu1 ^ u1.val * gu2 ^ u2.val * gz ^ z.val := by
    rw [pow_zmod_gw, pow_zmod_gu1, pow_zmod_gu2, pow_zmod_gz]
    rw [mul_Z3_left _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩]
    rw [mul_Z3_left _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩]
    rw [mul_Z3_left _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩]
    apply G6.ext <;> dsimp <;> ring
  rw [heq]
  exact H.mul_mem (H.mul_mem (H.mul_mem (H.pow_mem hw _) (H.pow_mem hu1 _)) (H.pow_mem hu2 _))
    (H.pow_mem hz _)

lemma sub_comm_mem (H : Subgroup G6) {x y : G6} (hx : x ∈ H) (hy : y ∈ H) : ⁅x, y⁆ ∈ H := by
  rw [commutatorElement_def]
  exact H.mul_mem (H.mul_mem (H.mul_mem hx hy) (H.inv_mem hx)) (H.inv_mem hy)

lemma closure_ga_gb_eq_top : Subgroup.closure ({ga, gb} : Set G6) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  set H := Subgroup.closure ({ga, gb} : Set G6)
  have ha : ga ∈ H := Subgroup.subset_closure (by simp)
  have hb : gb ∈ H := Subgroup.subset_closure (by simp)
  have hu1 : gu1 ∈ H := by rw [← ga_pow_three]; exact H.pow_mem ha 3
  have hz : gz ∈ H := by rw [← comm_gu1_gb]; exact sub_comm_mem H hu1 hb
  have hc2 : (⟨0, 0, 1, 0, 2, 1⟩ : G6) ∈ H := by rw [← comm_ga_gb]; exact sub_comm_mem H ha hb
  have hc3 : ⁅(⟨0, 0, 1, 0, 2, 1⟩ : G6), ga⁆ ∈ H := sub_comm_mem H hc2 ha
  have hu2 : gu2 ∈ H := by
    have h1 : ⁅(⟨0, 0, 1, 0, 2, 1⟩ : G6), ga⁆ * gz⁻¹ = gu2 := by decide
    rw [← h1]
    exact H.mul_mem hc3 (H.inv_mem hz)
  have hw : gw ∈ H := by
    have h1 : (⟨0, 0, 1, 0, 2, 1⟩ : G6) * gu2 * gz⁻¹ = gw := by decide
    rw [← h1]
    exact H.mul_mem (H.mul_mem hc2 hu2) (H.inv_mem hz)
  have h1 : (ga ^ g.i.val * gb ^ g.j.val)⁻¹ * g ∈ Z3 := by
    have hpow_a : ∀ k : ZMod 3, (ga ^ k.val).i = k ∧ (ga ^ k.val).j = 0 := by
      intro k; rcases zmod3_cases k with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
    have hpow_b : ∀ k : ZMod 3, (gb ^ k.val).i = 0 ∧ (gb ^ k.val).j = k := by
      intro k; rcases zmod3_cases k with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
    have ha_ij := hpow_a g.i
    have hb_ij := hpow_b g.j
    change _ ∧ _
    simp only [G6.mul_def, G6.inv_def, G6.mul, G6.inv]
    exact ⟨by simp [ha_ij.1, hb_ij.1], by simp [ha_ij.2, hb_ij.2]⟩
  have h2 := mem_closure_Z3 H hw hu1 hu2 hz h1
  have h3 : ga ^ g.i.val * gb ^ g.j.val ∈ H := H.mul_mem (H.pow_mem ha _) (H.pow_mem hb _)
  have h4 := H.mul_mem h3 h2
  rw [← mul_assoc, mul_inv_cancel, one_mul] at h4
  exact h4

lemma rank_G6 : Group.rank G6 = 2 := by
  have hle : Group.rank G6 ≤ 2 := by
    have hs : ({ga, gb} : Finset G6).card ≤ 2 := Finset.card_le_two
    have hcl : Subgroup.closure (({ga, gb} : Finset G6) : Set G6) = ⊤ := by
      simpa [Finset.coe_insert, Finset.coe_singleton] using closure_ga_gb_eq_top
    exact (Group.rank_le hcl).trans hs
  have hge : 2 ≤ Group.rank G6 := by
    by_contra! hlt
    obtain ⟨S, hScard, hScl⟩ := Group.rank_spec G6
    have hS1 : S.card ≤ 1 := by omega
    rw [Finset.card_le_one] at hS1
    have hcomm : ∀ x y : G6, x * y = y * x := by
      have hsub : ⊤ ≤ Subgroup.center G6 := by
        rw [← hScl, Subgroup.closure_le]
        intro x hx
        rw [SetLike.mem_coe, Subgroup.mem_center_iff]
        intro y
        have hy : y ∈ Subgroup.closure (S : Set G6) := hScl ▸ Subgroup.mem_top y
        refine (Subgroup.closure_induction (p := fun y _ => x * y = y * x) ?_ ?_ ?_ ?_ hy).symm
        · intro z hz
          rw [hS1 x hx z hz]
        · simp
        · intro a b _ _ ha hb; rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
        · intro a _ ha; exact (inv_mul_eq_iff_eq_mul.mpr (by rw [← mul_assoc, ← ha, mul_assoc, mul_inv_cancel, mul_one])).symm
      intro x y
      exact (Subgroup.mem_center_iff.mp (hsub (Subgroup.mem_top x)) y).symm
    exact ga_mul_gb_ne (hcomm ga gb)
  omega

lemma comm_mem_Z2_iff (x : G6) : (∀ y : G6, ⁅x, y⁆ ∈ Z2) ↔ x ∈ Z3 := by
  constructor
  · intro h
    have ha := h ga
    have hb := h gb
    rcases x with ⟨ix, jx, wx, u1x, u2x, zx⟩
    change _ ∧ _ ∧ _ at ha hb
    change ix = 0 ∧ jx = 0
    simp only [commutatorElement_def, ga, gb, G6.mul_def, G6.inv_def, G6.mul, G6.inv] at ha hb
    have h1 : jx = 0 := by
      have h22 := ha.2.2
      rcases zmod3_cases ix with rfl | rfl | rfl <;>
        rcases zmod3_cases jx with rfl | rfl | rfl
      · rfl
      · ring_nf at h22; exact absurd h22 (by decide)
      · ring_nf at h22; exact absurd h22 (by decide)
      · rfl
      · ring_nf at h22; exact absurd h22 (by decide)
      · ring_nf at h22; exact absurd h22 (by decide)
      · rfl
      · ring_nf at h22; exact absurd h22 (by decide)
      · ring_nf at h22; exact absurd h22 (by decide)
    have h2 : ix = 0 := by
      have h22 := hb.2.2
      rcases zmod3_cases ix with rfl | rfl | rfl <;>
        rcases zmod3_cases jx with rfl | rfl | rfl
      · rfl
      · rfl
      · rfl
      · ring_nf at h22; exact absurd h22 (by decide)
      · ring_nf at h22; exact absurd h22 (by decide)
      · ring_nf at h22; exact absurd h22 (by decide)
      · ring_nf at h22; exact absurd h22 (by decide)
      · ring_nf at h22; exact absurd h22 (by decide)
      · ring_nf at h22; exact absurd h22 (by decide)
    exact ⟨h2, h1⟩
  · intro hx y
    rcases x with ⟨ix, jx, wx, u1x, u2x, zx⟩
    rcases y with ⟨iy, jy, wy, u1y, u2y, zy⟩
    change ix = 0 ∧ jx = 0 at hx
    rcases hx with ⟨rfl, rfl⟩
    change _ ∧ _ ∧ _
    rw [commutatorElement_def]
    simp only [G6.mul_def, G6.inv_def, G6.mul, G6.inv]
    refine ⟨by ring, by ring, by ring⟩

lemma comm_mem_Z1_iff (x : G6) : (∀ y : G6, ⁅x, y⁆ ∈ Z1) ↔ x ∈ Z2 := by
  constructor
  · intro h
    have hZ3 : x ∈ Z3 := (comm_mem_Z2_iff x).mp fun y =>
      let hy := h y; ⟨hy.1, hy.2.1, hy.2.2.1⟩
    have ha := h ga
    rcases x with ⟨ix, jx, wx, u1x, u2x, zx⟩
    change ix = 0 ∧ jx = 0 at hZ3
    rcases hZ3 with ⟨rfl, rfl⟩
    change _ ∧ _ ∧ _ ∧ _ ∧ _ at ha
    change 0 = 0 ∧ 0 = 0 ∧ wx = 0
    refine ⟨rfl, rfl, ?_⟩
    simp only [commutatorElement_def, ga, G6.mul_def, G6.inv_def, G6.mul, G6.inv] at ha
    have h22 := ha.2.2.2.2
    rcases zmod3_cases wx with rfl | rfl | rfl
    · rfl
    · ring_nf at h22; exact absurd h22 (by decide)
    · ring_nf at h22; exact absurd h22 (by decide)
  · intro hx y
    rcases x with ⟨ix, jx, wx, u1x, u2x, zx⟩
    rcases y with ⟨iy, jy, wy, u1y, u2y, zy⟩
    change ix = 0 ∧ jx = 0 ∧ wx = 0 at hx
    rcases hx with ⟨rfl, rfl, rfl⟩
    change _ ∧ _ ∧ _ ∧ _ ∧ _
    rw [commutatorElement_def]
    simp only [G6.mul_def, G6.inv_def, G6.mul, G6.inv]
    refine ⟨by ring, by ring, by ring, by ring, ?_⟩
    rw [← sub_eq_zero]; (try ring_nf)
    (try simp only [zmod3_n3, mul_zero, zero_mul, neg_zero, add_zero, zero_add, sub_zero])

lemma comm_eq_one_iff (x : G6) : (∀ y : G6, ⁅x, y⁆ = 1) ↔ x ∈ Z1 := by
  constructor
  · intro h
    have hZ2 : x ∈ Z2 := (comm_mem_Z1_iff x).mp fun y => by rw [h y]; exact Z1.one_mem
    have ha := h ga
    have hb := h gb
    rcases x with ⟨ix, jx, wx, u1x, u2x, zx⟩
    change ix = 0 ∧ jx = 0 ∧ wx = 0 at hZ2
    rcases hZ2 with ⟨rfl, rfl, rfl⟩
    change 0 = 0 ∧ 0 = 0 ∧ 0 = 0 ∧ u1x = 0 ∧ u2x = 0
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · have hzb := congrArg G6.z hb
      simp only [commutatorElement_def, gb, G6.mul_def, G6.inv_def, G6.one_def, G6.mul, G6.inv, G6.one] at hzb
      rcases zmod3_cases u1x with rfl | rfl | rfl <;>
        rcases zmod3_cases u2x with rfl | rfl | rfl
      · rfl
      · rfl
      · rfl
      · ring_nf at hzb; exact absurd hzb (by decide)
      · ring_nf at hzb; exact absurd hzb (by decide)
      · ring_nf at hzb; exact absurd hzb (by decide)
      · ring_nf at hzb; exact absurd hzb (by decide)
      · ring_nf at hzb; exact absurd hzb (by decide)
      · ring_nf at hzb; exact absurd hzb (by decide)
    · have hza := congrArg G6.z ha
      simp only [commutatorElement_def, ga, G6.mul_def, G6.inv_def, G6.one_def, G6.mul, G6.inv, G6.one] at hza
      rcases zmod3_cases u1x with rfl | rfl | rfl <;>
        rcases zmod3_cases u2x with rfl | rfl | rfl
      · rfl
      · ring_nf at hza; exact absurd hza (by decide)
      · ring_nf at hza; exact absurd hza (by decide)
      · rfl
      · ring_nf at hza; exact absurd hza (by decide)
      · ring_nf at hza; exact absurd hza (by decide)
      · rfl
      · ring_nf at hza; exact absurd hza (by decide)
      · ring_nf at hza; exact absurd hza (by decide)
  · intro hx y
    rcases x with ⟨ix, jx, wx, u1x, u2x, zx⟩
    rcases y with ⟨iy, jy, wy, u1y, u2y, zy⟩
    change ix = 0 ∧ jx = 0 ∧ wx = 0 ∧ u1x = 0 ∧ u2x = 0 at hx
    rcases hx with ⟨rfl, rfl, rfl, rfl, rfl⟩
    rw [commutatorElement_def]
    apply G6.ext <;> simp only [G6.mul_def, G6.inv_def, G6.one_def, G6.mul, G6.inv, G6.one] <;>
      (rw [← sub_eq_zero] <;> (try ring_nf) <;>
        (try simp only [zmod3_n3, mul_zero, zero_mul, neg_zero, add_zero, zero_add, sub_zero]))

lemma ucs_one : Subgroup.upperCentralSeries G6 1 = Z1 := by
  ext x
  rw [Subgroup.mem_upperCentralSeries_succ_iff]
  simp only [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot]
  exact comm_eq_one_iff x

lemma ucs_two : Subgroup.upperCentralSeries G6 2 = Z2 := by
  ext x
  rw [Subgroup.mem_upperCentralSeries_succ_iff, ucs_one]
  exact comm_mem_Z1_iff x

lemma ucs_three : Subgroup.upperCentralSeries G6 3 = Z3 := by
  ext x
  rw [Subgroup.mem_upperCentralSeries_succ_iff, ucs_two]
  exact comm_mem_Z2_iff x

lemma ucs_four : Subgroup.upperCentralSeries G6 4 = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro x
  rw [Subgroup.mem_upperCentralSeries_succ_iff, ucs_three]
  intro y
  exact comm_mem_Z3 x y

lemma nilp_class_G6 : Group.nilpotencyClass G6 = 4 := by
  haveI : Group.IsNilpotent G6 := ⟨4, ucs_four⟩
  have hle : Group.nilpotencyClass G6 ≤ 4 :=
    Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp ucs_four
  have hgt : ¬ Group.nilpotencyClass G6 ≤ 3 := by
    intro h3
    have htop := Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr h3
    rw [ucs_three] at htop
    have ha : ga ∈ Z3 := htop ▸ Subgroup.mem_top ga
    exact absurd ha.1 (by decide)
  omega

lemma not_hallRegular : ¬ OMA.S_mo_165301.HallRegularAt 3 G6 := by
  intro h
  obtain ⟨c, hc, heq⟩ := h ga gb
  have hcZ3 : c ∈ Z3 := by
    have hle : ⁅Subgroup.closure ({ga, gb} : Set G6), Subgroup.closure ({ga, gb} : Set G6)⁆ ≤ Z3 := by
      rw [Subgroup.commutator_le]
      intro x _ y _
      exact comm_mem_Z3 x y
    exact hle hc
  rw [Z3_pow_three c hcZ3, mul_one] at heq
  exact absurd heq (by decide)

lemma not_powerful : ¬ OMA.S_mo_165301.PowerfulAtOddPrime 3 G6 := by
  intro h
  have hle : Subgroup.closure (Set.range fun g : G6 => g ^ 3) ≤ Z2 := by
    rw [Subgroup.closure_le]
    rintro _ ⟨g, rfl⟩
    exact pow_three_mem_Z2 g
  have hcomm : ⁅ga, gb⁆ ∈ commutator G6 := Subgroup.commutator_mem_commutator (Subgroup.mem_top ga) (Subgroup.mem_top gb)
  have hZ2 : ⁅ga, gb⁆ ∈ Z2 := hle (h hcomm)
  rw [comm_ga_gb] at hZ2
  exact absurd hZ2.2.2 (by decide)

def Ha : Subgroup G6 where
  carrier := {g | g.i = 0}
  mul_mem' hx hy := by
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    simp only [G6.mul_def, G6.mul, hx, hy, add_zero]
  one_mem' := rfl
  inv_mem' hx := by
    simp only [Set.mem_setOf_eq] at hx ⊢
    simp only [G6.inv_def, G6.inv, hx, neg_zero]

def Hb : Subgroup G6 where
  carrier := {g | g.j = 0}
  mul_mem' hx hy := by
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    simp only [G6.mul_def, G6.mul, hx, hy, add_zero]
  one_mem' := rfl
  inv_mem' hx := by
    simp only [Set.mem_setOf_eq] at hx ⊢
    simp only [G6.inv_def, G6.inv, hx, neg_zero]

lemma isCoatom_Ha : IsCoatom Ha := by
  refine ⟨?_, ?_⟩
  · intro htop
    have hga : ga ∈ Ha := htop ▸ Subgroup.mem_top ga
    change ga.i = 0 at hga
    exact absurd hga (by decide)
  · intro M hlt
    rw [Subgroup.eq_top_iff']
    obtain ⟨x, hxM, hxHa⟩ := SetLike.exists_of_lt hlt
    change x.i ≠ 0 at hxHa
    have haM : ga ∈ M := by
      have hy : ∃ y ∈ M, y.i = 1 := by
        rcases zmod3_cases x.i with h0 | h1 | h2
        · exact absurd h0 hxHa
        · exact ⟨x, hxM, h1⟩
        · exact ⟨x⁻¹, M.inv_mem hxM, by simp only [G6.inv_def, G6.inv, h2]; decide⟩
      obtain ⟨y, hyM, hyi⟩ := hy
      have hdiff : ga * y⁻¹ ∈ Ha := by
        change (ga * y⁻¹).i = 0
        simp only [G6.mul_def, G6.inv_def, G6.mul, G6.inv, ga, hyi]
        decide
      have hdiffM : ga * y⁻¹ ∈ M := hlt.le hdiff
      simpa using M.mul_mem hdiffM hyM
    intro g
    have hrest : (ga ^ g.i.val)⁻¹ * g ∈ Ha := by
      have hpow : (ga ^ g.i.val).i = g.i := by
        rcases zmod3_cases g.i with h0 | h1 | h2
        · rw [h0]; decide
        · rw [h1]; decide
        · rw [h2]; decide
      change ((ga ^ g.i.val)⁻¹ * g).i = 0
      simp only [G6.mul_def, G6.inv_def, G6.mul, G6.inv, hpow]
      ring
    have hrestM : (ga ^ g.i.val)⁻¹ * g ∈ M := hlt.le hrest
    simpa [mul_assoc] using M.mul_mem (M.pow_mem haM g.i.val) hrestM

lemma isCoatom_Hb : IsCoatom Hb := by
  refine ⟨?_, ?_⟩
  · intro htop
    have hgb : gb ∈ Hb := htop ▸ Subgroup.mem_top gb
    change gb.j = 0 at hgb
    exact absurd hgb (by decide)
  · intro M hlt
    rw [Subgroup.eq_top_iff']
    obtain ⟨x, hxM, hxHb⟩ := SetLike.exists_of_lt hlt
    change x.j ≠ 0 at hxHb
    have hbM : gb ∈ M := by
      have hy : ∃ y ∈ M, y.j = 1 := by
        rcases zmod3_cases x.j with h0 | h1 | h2
        · exact absurd h0 hxHb
        · exact ⟨x, hxM, h1⟩
        · exact ⟨x⁻¹, M.inv_mem hxM, by simp only [G6.inv_def, G6.inv, h2]; decide⟩
      obtain ⟨y, hyM, hyj⟩ := hy
      have hdiff : gb * y⁻¹ ∈ Hb := by
        change (gb * y⁻¹).j = 0
        simp only [G6.mul_def, G6.inv_def, G6.mul, G6.inv, gb, hyj]
        decide
      have hdiffM : gb * y⁻¹ ∈ M := hlt.le hdiff
      simpa using M.mul_mem hdiffM hyM
    intro g
    have hrest : (gb ^ g.j.val)⁻¹ * g ∈ Hb := by
      have hpow : (gb ^ g.j.val).j = g.j := by
        rcases zmod3_cases g.j with h0 | h1 | h2
        · rw [h0]; decide
        · rw [h1]; decide
        · rw [h2]; decide
      change ((gb ^ g.j.val)⁻¹ * g).j = 0
      simp only [G6.mul_def, G6.inv_def, G6.mul, G6.inv, hpow]
      ring
    have hrestM : (gb ^ g.j.val)⁻¹ * g ∈ M := hlt.le hrest
    simpa [mul_assoc] using M.mul_mem (M.pow_mem hbM g.j.val) hrestM

lemma Z3_le_coatom (K : Subgroup G6) (hK : IsCoatom K) : Z3 ≤ K := by
  by_contra hnot
  haveI : Z3.Normal := Z3_normal
  have hlt : K < K ⊔ Z3 := lt_of_le_of_ne le_sup_left fun h => hnot (h ▸ le_sup_right)
  have htop : K ⊔ Z3 = ⊤ := hK.2 _ hlt
  have ha_sup : ga ∈ K ⊔ Z3 := htop ▸ Subgroup.mem_top ga
  have hb_sup : gb ∈ K ⊔ Z3 := htop ▸ Subgroup.mem_top gb
  obtain ⟨ka, hkaK, za, hza, hka_eq⟩ := Subgroup.mem_sup_of_normal_right.mp ha_sup
  obtain ⟨kb, hkbK, zb, hzb, hkb_eq⟩ := Subgroup.mem_sup_of_normal_right.mp hb_sup
  have hka_ij : ka.i = 1 ∧ ka.j = 0 := by
    have h1 := congrArg G6.i hka_eq
    have h2 := congrArg G6.j hka_eq
    simp only [G6.mul_def, G6.mul, ga] at h1 h2
    change za.i = 0 ∧ za.j = 0 at hza
    exact ⟨by linear_combination h1 - hza.1, by linear_combination h2 - hza.2⟩
  have hkb_ij : kb.i = 0 ∧ kb.j = 1 := by
    have h1 := congrArg G6.i hkb_eq
    have h2 := congrArg G6.j hkb_eq
    simp only [G6.mul_def, G6.mul, gb] at h1 h2
    change zb.i = 0 ∧ zb.j = 0 at hzb
    exact ⟨by linear_combination h1 - hzb.1, by linear_combination h2 - hzb.2⟩
  rcases ka with ⟨ika, jka, wa, u1a, u2a, za_⟩
  rcases kb with ⟨ikb, jkb, wb, u1b, u2b, zb_⟩
  change ika = 1 ∧ jka = 0 at hka_ij
  change ikb = 0 ∧ jkb = 1 at hkb_ij
  rcases hka_ij with ⟨rfl, rfl⟩
  rcases hkb_ij with ⟨rfl, rfl⟩
  have hka3 : (⟨1, 0, wa, u1a, u2a, za_⟩ : G6) ^ 3 ∈ K := K.pow_mem hkaK 3
  have hgzK : gz ∈ K := by
    have hcomm := sub_comm_mem K hka3 hkbK
    have heq : ⁅(⟨1, 0, wa, u1a, u2a, za_⟩ : G6) ^ 3, (⟨0, 1, wb, u1b, u2b, zb_⟩ : G6)⁆ = gz := by
      rw [commutatorElement_def]
      apply G6.ext <;> simp only [pow_succ, pow_zero, one_mul, G6.mul_def, G6.inv_def, G6.mul, G6.inv, gz] <;>
        (simp only [zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one,
          zero_sub, sub_zero, neg_zero, one_pow, z3_a11, z3_a12, z3_a21, z3_a22,
          z3_s11, z3_s21, z3_s12, z3_s22, z3_m22, z3_p22, z3_neg1, z3_neg2] <;>
        rw [← sub_eq_zero] <;> (try ring_nf) <;>
          (try simp only [zmod3_n3, zmod3_n6, zmod3_n9, zmod3_n12, zmod3_n15, zmod3_n18,
            zmod3_n21, zmod3_n24, zmod3_n27, zmod3_n30, zmod3_n36, zmod3_n39, zmod3_n42, zmod3_n45, zmod3_n48,
            mul_zero, zero_mul, neg_zero, add_zero, zero_add, sub_zero]))
    rwa [heq] at hcomm
  set c2 := ⁅(⟨1, 0, wa, u1a, u2a, za_⟩ : G6), (⟨0, 1, wb, u1b, u2b, zb_⟩ : G6)⁆
  have hc2K : c2 ∈ K := sub_comm_mem K hkaK hkbK
  have hc2_coords : c2.i = 0 ∧ c2.j = 0 ∧ c2.w = 1 ∧ c2.u1 = 0 := by
    dsimp [c2]
    rw [commutatorElement_def]
    simp only [G6.mul_def, G6.inv_def, G6.mul, G6.inv]
    refine ⟨by ring, by ring, ?_, ?_⟩ <;>
      (rw [← sub_eq_zero] <;> (try ring_nf) <;>
        (try simp only [zmod3_n3, zmod3_n6, zmod3_n9, zmod3_n12,
          mul_zero, zero_mul, neg_zero, add_zero, zero_add, sub_zero]))
  set c3 := ⁅c2, (⟨1, 0, wa, u1a, u2a, za_⟩ : G6)⁆
  have hc3K : c3 ∈ K := sub_comm_mem K hc2K hkaK
  have hc3_coords : c3.i = 0 ∧ c3.j = 0 ∧ c3.w = 0 ∧ c3.u1 = 0 ∧ c3.u2 = 1 := by
    rcases hc2_coords with ⟨hi2, hj2, hw2, hu12⟩
    dsimp [c3]
    rw [commutatorElement_def]
    simp only [G6.mul_def, G6.inv_def, G6.mul, G6.inv, hi2, hj2, hw2, hu12]
    refine ⟨by ring, by ring, by ring, by ring, ?_⟩
    rw [← sub_eq_zero]; (try ring_nf)
    (try simp only [zmod3_n3, mul_zero, zero_mul, neg_zero, add_zero, zero_add, sub_zero])
  have hgu2K : gu2 ∈ K := by
    have hkill : c3 * gz ^ (-c3.z).val ∈ K := K.mul_mem hc3K (K.pow_mem hgzK _)
    have heq : c3 * gz ^ (-c3.z).val = gu2 := by
      rcases hc3_coords with ⟨hi3, hj3, hw3, hu13, hu23⟩
      rw [pow_zmod_gz, mul_Z3_left _ _ ⟨hi3, hj3⟩ ⟨rfl, rfl⟩]
      apply G6.ext <;> simp only [gu2, hi3, hj3, hw3, hu13, hu23] <;> ring
    rwa [heq] at hkill
  have hka3_coords : ((⟨1, 0, wa, u1a, u2a, za_⟩ : G6) ^ 3).i = 0 ∧
      ((⟨1, 0, wa, u1a, u2a, za_⟩ : G6) ^ 3).j = 0 ∧
      ((⟨1, 0, wa, u1a, u2a, za_⟩ : G6) ^ 3).w = 0 ∧
      ((⟨1, 0, wa, u1a, u2a, za_⟩ : G6) ^ 3).u1 = 1 := by
    simp only [pow_succ, pow_zero, one_mul, G6.mul_def, G6.mul]
    refine ⟨?_, by ring, ?_, ?_⟩ <;>
      (rw [← sub_eq_zero] <;> (try ring_nf) <;>
        (try simp only [zmod3_n3, zmod3_n6, zmod3_n9, zmod3_n12, zmod3_n15, zmod3_n18,
          zmod3_n21, zmod3_n24, mul_zero, zero_mul, neg_zero, add_zero, zero_add, sub_zero]))
  have hgu1K : gu1 ∈ K := by
    set ka3 := (⟨1, 0, wa, u1a, u2a, za_⟩ : G6) ^ 3
    have hkill : ka3 * (gu2 ^ (-ka3.u2).val * gz ^ (-ka3.z).val) ∈ K :=
      K.mul_mem hka3 (K.mul_mem (K.pow_mem hgu2K _) (K.pow_mem hgzK _))
    have heq : ka3 * (gu2 ^ (-ka3.u2).val * gz ^ (-ka3.z).val) = gu1 := by
      rcases hka3_coords with ⟨hi3, hj3, hw3, hu13⟩
      have hprod : gu2 ^ (-ka3.u2).val * gz ^ (-ka3.z).val = ⟨0, 0, 0, 0, -ka3.u2, -ka3.z⟩ := by
        rw [pow_zmod_gu2, pow_zmod_gz, mul_Z3_left _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩]
        apply G6.ext <;> dsimp <;> ring
      rw [hprod, mul_Z3_left _ _ ⟨hi3, hj3⟩ ⟨rfl, rfl⟩]
      apply G6.ext <;> simp only [gu1, hi3, hj3, hw3, hu13] <;> ring
    rwa [heq] at hkill
  have hgwK : gw ∈ K := by
    have hkill : c2 * (gu2 ^ (-c2.u2).val * gz ^ (-c2.z).val) ∈ K :=
      K.mul_mem hc2K (K.mul_mem (K.pow_mem hgu2K _) (K.pow_mem hgzK _))
    have heq : c2 * (gu2 ^ (-c2.u2).val * gz ^ (-c2.z).val) = gw := by
      rcases hc2_coords with ⟨hi2, hj2, hw2, hu12⟩
      have hprod : gu2 ^ (-c2.u2).val * gz ^ (-c2.z).val = ⟨0, 0, 0, 0, -c2.u2, -c2.z⟩ := by
        rw [pow_zmod_gu2, pow_zmod_gz, mul_Z3_left _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩]
        apply G6.ext <;> dsimp <;> ring
      rw [hprod, mul_Z3_left _ _ ⟨hi2, hj2⟩ ⟨rfl, rfl⟩]
      apply G6.ext <;> simp only [gw, hi2, hj2, hw2, hu12] <;> ring
    rwa [heq] at hkill
  exact hnot fun x hx => mem_closure_Z3 K hgwK hgu1K hgu2K hgzK hx

lemma frattini_eq_Z3 : frattini G6 = Z3 := by
  apply le_antisymm
  · have h1 : frattini G6 ≤ Ha := frattini_le_coatom isCoatom_Ha
    have h2 : frattini G6 ≤ Hb := frattini_le_coatom isCoatom_Hb
    intro x hx
    exact ⟨h1 hx, h2 hx⟩
  · exact le_iInf₂ fun K hK => Z3_le_coatom K hK

lemma centralizer_frattini :
    Subgroup.centralizer
      (((Subgroup.center (frattini G6)).map (frattini G6).subtype : Subgroup G6) : Set G6) =
        frattini G6 := by
  rw [frattini_eq_Z3]
  have hZ3_comm : ∀ x y : Z3, x * y = y * x := by
    intro x y
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, mul_Z3_left x.1 y.1 x.2 y.2, mul_Z3_left y.1 x.1 y.2 x.2]
    apply G6.ext <;> dsimp <;> ring
  have hcenter : Subgroup.center Z3 = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro x
    rw [Subgroup.mem_center_iff]
    intro y
    exact hZ3_comm y x
  have hmap : Subgroup.map Z3.subtype ⊤ = Z3 := by
    ext y
    constructor
    · rintro ⟨x, _, rfl⟩; exact x.2
    · intro hy; exact ⟨⟨y, hy⟩, Subgroup.mem_top _, rfl⟩
  rw [hcenter, hmap]
  apply le_antisymm
  · intro x hx
    rw [Subgroup.mem_centralizer_iff] at hx
    have hxw : gw * x = x * gw := hx gw ⟨rfl, rfl⟩
    have hxu1 : gu1 * x = x * gu1 := hx gu1 ⟨rfl, rfl⟩
    rcases x with ⟨ix, jx, wx, u1x, u2x, zx⟩
    change ix = 0 ∧ jx = 0
    have h1 := congrArg G6.u2 hxw
    have h2 := congrArg G6.z hxu1
    simp only [gw, gu1, G6.mul_def, G6.mul] at h1 h2
    have h1' : u2x + ix = u2x := by
      simpa [zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, zero_sub, sub_zero] using h1
    have h2' : zx + jx = zx := by
      simpa [zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, zero_sub, sub_zero] using h2
    exact ⟨add_left_cancel (by simpa using h1' : u2x + ix = u2x + 0),
      add_left_cancel (by simpa using h2' : zx + jx = zx + 0)⟩
  · intro x hx
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    have := hZ3_comm ⟨y, hy⟩ ⟨x, hx⟩
    exact congrArg Subtype.val this

lemma Z2_quot_equiv :
    Nonempty (((Subgroup.upperCentralSeries G6 2).map (QuotientGroup.mk' (Subgroup.center G6))) ≃*
      (Multiplicative (ZMod 3) × Multiplicative (ZMod 3))) := by
  rw [ucs_two]
  let q := QuotientGroup.mk' (Subgroup.center G6)
  let π : Z2 →* Z2.map q :=
    MonoidHom.codRestrict (q.comp Z2.subtype) (Z2.map q) fun x => Subgroup.mem_map_of_mem q x.2
  have hπ_surj : Function.Surjective π := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
    exact ⟨⟨x, hx⟩, rfl⟩
  let ψ : Z2 →* Multiplicative (ZMod 3) × Multiplicative (ZMod 3) :=
    { toFun := fun x => (Multiplicative.ofAdd x.1.u1, Multiplicative.ofAdd x.1.u2)
      map_one' := rfl
      map_mul' := fun x y => by
        have hx : x.1.i = 0 ∧ x.1.j = 0 := ⟨x.2.1, x.2.2.1⟩
        have hy : y.1.i = 0 ∧ y.1.j = 0 := ⟨y.2.1, y.2.2.1⟩
        have hmul := mul_Z3_left x.1 y.1 hx hy
        ext <;> simp [Subgroup.coe_mul, hmul, ofAdd_add] }
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨a, b⟩
    refine ⟨⟨⟨0, 0, 0, Multiplicative.toAdd a, Multiplicative.toAdd b, 0⟩, ⟨rfl, rfl, rfl⟩⟩, ?_⟩
    rfl
  have hker : π.ker = ψ.ker := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, Subtype.ext_iff]
    change QuotientGroup.mk' (Subgroup.center G6) x.1 = 1 ↔
      (Multiplicative.ofAdd x.1.u1, Multiplicative.ofAdd x.1.u2) = (1, 1)
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, ← Subgroup.upperCentralSeries_one, ucs_one,
      Prod.mk.injEq, ofAdd_eq_one, ofAdd_eq_one]
    rcases x with ⟨⟨ix, jx, wx, u1x, u2x, zx⟩, hx⟩
    change ix = 0 ∧ jx = 0 ∧ wx = 0 at hx
    rcases hx with ⟨rfl, rfl, rfl⟩
    change (⟨0, 0, 0, u1x, u2x, zx⟩ : G6) ∈ Z1 ↔ u1x = 0 ∧ u2x = 0
    change (0 = 0 ∧ 0 = 0 ∧ 0 = 0 ∧ u1x = 0 ∧ u2x = 0) ↔ u1x = 0 ∧ u2x = 0
    constructor
    · intro h; exact ⟨h.2.2.2.1, h.2.2.2.2⟩
    · intro h; exact ⟨rfl, rfl, rfl, h.1, h.2⟩
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective π hπ_surj).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj))⟩

end OMA.P_mo_165301

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165301.main) := by
  intro hmain
  let G := ULift OMA.P_mo_165301.G6
  let e : G ≃* OMA.P_mo_165301.G6 := MulEquiv.ulift
  have hcard : Nat.card G = 3 ^ 6 := (Nat.card_congr Equiv.ulift).trans OMA.P_mo_165301.card_G6
  have hrank : Group.rank G = 2 := (Group.rank_congr e).trans OMA.P_mo_165301.rank_G6
  have hucs4 : Subgroup.upperCentralSeries G 4 = ⊤ := by
    rw [← Subgroup.comap_upperCentralSeries e 4, OMA.P_mo_165301.ucs_four, Subgroup.comap_top]
  have hucs3 : Subgroup.upperCentralSeries G 3 = OMA.P_mo_165301.Z3.comap e.toMonoidHom := by
    rw [← Subgroup.comap_upperCentralSeries e 3, OMA.P_mo_165301.ucs_three]
    rfl
  have hnilp : Group.nilpotencyClass G + 2 = 6 := by
    haveI : Group.IsNilpotent G := ⟨4, hucs4⟩
    have hle : Group.nilpotencyClass G ≤ 4 :=
      Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp hucs4
    have hgt : ¬ Group.nilpotencyClass G ≤ 3 := by
      intro h3
      have ht := Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr h3
      rw [hucs3] at ht
      have ha : (⟨OMA.P_mo_165301.ga⟩ : G) ∈ OMA.P_mo_165301.Z3.comap e.toMonoidHom :=
        ht ▸ Subgroup.mem_top _
      have ha1 : OMA.P_mo_165301.ga.i = 0 := ha.1
      exact absurd ha1 (by decide)
    omega
  have hnotreg : ¬ OMA.S_mo_165301.HallRegularAt 3 G := by
    intro h
    apply OMA.P_mo_165301.not_hallRegular
    intro a b
    obtain ⟨c, hc, heq⟩ := h ⟨a⟩ ⟨b⟩
    have hsub : Subgroup.closure ({⟨a⟩, ⟨b⟩} : Set G) ≤
        (Subgroup.closure ({a, b} : Set OMA.P_mo_165301.G6)).comap e.toMonoidHom := by
      rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact Subgroup.subset_closure (Or.inl rfl)
      · exact Subgroup.subset_closure (Or.inr rfl)
    have hcomm_sub : ⁅Subgroup.closure ({⟨a⟩, ⟨b⟩} : Set G), Subgroup.closure ({⟨a⟩, ⟨b⟩} : Set G)⁆ ≤
        ⁅Subgroup.closure ({a, b} : Set OMA.P_mo_165301.G6),
          Subgroup.closure ({a, b} : Set OMA.P_mo_165301.G6)⁆.comap e.toMonoidHom := by
      rw [Subgroup.commutator_le]
      intro x hx y hy
      exact Subgroup.commutator_mem_commutator (hsub hx) (hsub hy)
    exact ⟨c.down, hcomm_sub hc, congrArg ULift.down heq⟩
  have hnotpow : ¬ OMA.S_mo_165301.PowerfulAtOddPrime 3 G := by
    intro h
    apply OMA.P_mo_165301.not_powerful
    change ⁅(⊤ : Subgroup OMA.P_mo_165301.G6), ⊤⁆ ≤ _
    rw [Subgroup.commutator_le]
    intro x _ y _
    have hsub : Subgroup.closure (Set.range fun g : G => g ^ 3) ≤
        (Subgroup.closure (Set.range fun g : OMA.P_mo_165301.G6 => g ^ 3)).comap e.toMonoidHom := by
      rw [Subgroup.closure_le]
      rintro _ ⟨g, rfl⟩
      exact Subgroup.subset_closure ⟨g.down, rfl⟩
    have hxy : ⁅(⟨x⟩ : G), ⟨y⟩⁆ ∈ commutator G :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    exact hsub (h hxy)
  have hfrat : frattini G = OMA.P_mo_165301.Z3.comap e.toMonoidHom := by
    rw [← OMA.P_mo_165301.frattini_eq_Z3]
    apply le_antisymm
    · exact frattini_le_comap_frattini_of_surjective e.surjective
    · refine le_iInf₂ fun K hK => ?_
      have hco : IsCoatom (K.map e.toMonoidHom) := by
        refine ⟨?_, ?_⟩
        · intro htop
          apply hK.1
          rw [Subgroup.eq_top_iff']
          intro x
          have : e x ∈ K.map e.toMonoidHom := htop ▸ Subgroup.mem_top _
          obtain ⟨y, hyK, hyx⟩ := Subgroup.mem_map.mp this
          rwa [← e.injective hyx]
        · intro M hlt
          have hlt' : K < M.comap e.toMonoidHom := by
            refine lt_of_le_of_ne (fun x hx => hlt.le (Subgroup.mem_map_of_mem _ hx)) fun heq => hlt.ne ?_
            ext y
            constructor
            · rintro ⟨x, hxK, rfl⟩
              rw [heq] at hxK
              exact hxK
            · intro hyM
              refine Subgroup.mem_map.mpr ⟨e.symm y, ?_, by simp⟩
              rw [heq]
              change e (e.symm y) ∈ M
              simpa using hyM
          have htop' := hK.2 _ hlt'
          rw [Subgroup.eq_top_iff']
          intro y
          have : e.symm y ∈ M.comap e.toMonoidHom := htop' ▸ Subgroup.mem_top _
          change e (e.symm y) ∈ M at this
          simpa using this
      have hle := frattini_le_coatom hco
      intro x hx
      obtain ⟨y, hyK, hyx⟩ := Subgroup.mem_map.mp (hle hx)
      rwa [← e.injective hyx]
  have hcent : Subgroup.centralizer
      (((Subgroup.center (frattini G)).map (frattini G).subtype : Subgroup G) : Set G) =
        frattini G := by
    rw [hfrat]
    have hZ3u_comm : ∀ x y : OMA.P_mo_165301.Z3.comap e.toMonoidHom, x * y = y * x := by
      intro x y
      apply Subtype.ext
      apply e.injective
      change x.1.down * y.1.down = y.1.down * x.1.down
      rw [OMA.P_mo_165301.mul_Z3_left x.1.down y.1.down x.2 y.2,
        OMA.P_mo_165301.mul_Z3_left y.1.down x.1.down y.2 x.2]
      apply OMA.P_mo_165301.G6.ext <;> dsimp <;> ring
    have hcenter : Subgroup.center (OMA.P_mo_165301.Z3.comap e.toMonoidHom) = ⊤ := by
      rw [Subgroup.eq_top_iff']
      intro x
      rw [Subgroup.mem_center_iff]
      intro y
      exact hZ3u_comm y x
    have hmap : Subgroup.map (OMA.P_mo_165301.Z3.comap e.toMonoidHom).subtype ⊤ =
        OMA.P_mo_165301.Z3.comap e.toMonoidHom := by
      ext y
      constructor
      · rintro ⟨x, _, rfl⟩; exact x.2
      · intro hy; exact ⟨⟨y, hy⟩, Subgroup.mem_top _, rfl⟩
    rw [hcenter, hmap]
    apply le_antisymm
    · intro x hx
      rw [Subgroup.mem_centralizer_iff] at hx
      have hxw : (⟨OMA.P_mo_165301.gw⟩ : G) * x = x * ⟨OMA.P_mo_165301.gw⟩ :=
        hx ⟨OMA.P_mo_165301.gw⟩ ⟨rfl, rfl⟩
      have hxu1 : (⟨OMA.P_mo_165301.gu1⟩ : G) * x = x * ⟨OMA.P_mo_165301.gu1⟩ :=
        hx ⟨OMA.P_mo_165301.gu1⟩ ⟨rfl, rfl⟩
      have hxw' : OMA.P_mo_165301.gw * x.down = x.down * OMA.P_mo_165301.gw := congrArg ULift.down hxw
      have hxu1' : OMA.P_mo_165301.gu1 * x.down = x.down * OMA.P_mo_165301.gu1 := congrArg ULift.down hxu1
      rcases x with ⟨⟨ix, jx, wx, u1x, u2x, zx⟩⟩
      change ix = 0 ∧ jx = 0
      have h1 := congrArg OMA.P_mo_165301.G6.u2 hxw'
      have h2 := congrArg OMA.P_mo_165301.G6.z hxu1'
      simp only [OMA.P_mo_165301.gw, OMA.P_mo_165301.gu1,
        OMA.P_mo_165301.G6.mul_def, OMA.P_mo_165301.G6.mul] at h1 h2
      have h1' : u2x + ix = u2x := by
        simpa [zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, zero_sub, sub_zero] using h1
      have h2' : zx + jx = zx := by
        simpa [zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, zero_sub, sub_zero] using h2
      exact ⟨add_left_cancel (by simpa using h1' : u2x + ix = u2x + 0),
        add_left_cancel (by simpa using h2' : zx + jx = zx + 0)⟩
    · intro x hx
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      exact congrArg Subtype.val (hZ3u_comm ⟨y, hy⟩ ⟨x, hx⟩)
  have hZ2q : Nonempty (((Subgroup.upperCentralSeries G 2).map (QuotientGroup.mk' (Subgroup.center G))) ≃*
      (Multiplicative (ZMod 3) × Multiplicative (ZMod 3))) := by
    obtain ⟨eqv2⟩ := OMA.P_mo_165301.Z2_quot_equiv
    have hcenter_map : (Subgroup.center G).map e.toMonoidHom = Subgroup.center OMA.P_mo_165301.G6 := by
      ext y
      simp only [Subgroup.mem_map, Subgroup.mem_center_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩ z
        exact congrArg ULift.down (hx ⟨z⟩)
      · intro hy
        refine ⟨⟨y⟩, fun z => ?_, rfl⟩
        apply e.injective
        exact hy z.down
    let eqvQ : (G ⧸ Subgroup.center G) ≃* (OMA.P_mo_165301.G6 ⧸ Subgroup.center OMA.P_mo_165301.G6) :=
      QuotientGroup.congr (Subgroup.center G) (Subgroup.center OMA.P_mo_165301.G6) e hcenter_map
    have hmap_ucs : ((Subgroup.upperCentralSeries G 2).map (QuotientGroup.mk' (Subgroup.center G))).map
        eqvQ.toMonoidHom =
        (Subgroup.upperCentralSeries OMA.P_mo_165301.G6 2).map
          (QuotientGroup.mk' (Subgroup.center OMA.P_mo_165301.G6)) := by
      ext y
      simp only [Subgroup.mem_map]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨x.down, ?_, ?_⟩
        · rw [← Subgroup.comap_upperCentralSeries e 2] at hx
          exact hx
        · exact (QuotientGroup.congr_mk' _ _ e hcenter_map x).symm
      · rintro ⟨x, hx, rfl⟩
        refine ⟨QuotientGroup.mk' (Subgroup.center G) ⟨x⟩, ⟨⟨x⟩, ?_, rfl⟩, ?_⟩
        · rw [← Subgroup.comap_upperCentralSeries e 2]
          exact hx
        · exact QuotientGroup.congr_mk' _ _ e hcenter_map ⟨x⟩
    exact ⟨((MulEquiv.subgroupMap eqvQ _).trans (MulEquiv.subgroupCongr hmap_ucs)).trans eqv2⟩
  have h := hmain 3 6 (by norm_num) (by decide) G hcard hrank hnilp hnotreg hnotpow hcent hZ2q
  have hle : (⟨OMA.P_mo_165301.gu1⟩ : G) ∈ (⊤ : Subgroup G).lowerCentralSeries 2 := by
    apply h.1
    apply Subgroup.subset_closure
    refine ⟨?_, by apply e.injective; decide⟩
    rw [← Subgroup.comap_upperCentralSeries e 2, OMA.P_mo_165301.ucs_two]
    exact ⟨rfl, rfl, rfl⟩
  have hle1 : (⊤ : Subgroup G).lowerCentralSeries 2 ≤ (⊤ : Subgroup G).lowerCentralSeries 1 := by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.top_lowerCentralSeries_one]
    exact Subgroup.commutator_le_left (commutator G) ⊤
  have hK : (⟨OMA.P_mo_165301.gu1⟩ : G) ∈ OMA.P_mo_165301.Kcomm.comap e.toMonoidHom := by
    have hcomm : (⟨OMA.P_mo_165301.gu1⟩ : G) ∈ commutator G := hle1 hle
    have hcK : commutator G ≤ OMA.P_mo_165301.Kcomm.comap e.toMonoidHom := by
      change ⁅(⊤ : Subgroup G), ⊤⁆ ≤ _
      rw [Subgroup.commutator_le]
      intro x _ y _
      exact OMA.P_mo_165301.comm_mem_Kcomm x.down y.down
    exact hcK hcomm
  have hK' : OMA.P_mo_165301.gu1.u1 = 0 := hK.2.2
  exact absurd hK' (by decide)
