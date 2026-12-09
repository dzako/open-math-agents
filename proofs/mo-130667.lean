import OMAStatements.S_mo_130667

namespace Mo130667
open scoped commutatorElement

structure Heis3 where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
  deriving DecidableEq

lemma Heis3.ext {x y : Heis3} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; simp only at ha hb hc; subst ha hb hc; rfl

def heisMul (x y : Heis3) : Heis3 := ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩
def heisOne : Heis3 := ⟨0, 0, 0⟩
def heisInv (x : Heis3) : Heis3 := ⟨-x.a, -x.b, -x.c + x.a * x.b⟩

lemma heisMul_assoc (x y z : Heis3) : heisMul (heisMul x y) z = heisMul x (heisMul y z) := by
  apply Heis3.ext <;> dsimp [heisMul] <;> ring
lemma heisOne_mul (x : Heis3) : heisMul heisOne x = x := by
  apply Heis3.ext <;> dsimp [heisMul, heisOne] <;> ring
lemma heisMul_one (x : Heis3) : heisMul x heisOne = x := by
  apply Heis3.ext <;> dsimp [heisMul, heisOne] <;> ring
lemma heisInv_mul (x : Heis3) : heisMul (heisInv x) x = heisOne := by
  apply Heis3.ext <;> dsimp [heisMul, heisOne, heisInv] <;> ring

instance : Group Heis3 where
  mul := heisMul
  one := heisOne
  inv := heisInv
  mul_assoc := heisMul_assoc
  one_mul := heisOne_mul
  mul_one := heisMul_one
  inv_mul_cancel := heisInv_mul

@[simp] lemma Heis3.mul_a (x y : Heis3) : (x * y).a = x.a + y.a := rfl
@[simp] lemma Heis3.mul_b (x y : Heis3) : (x * y).b = x.b + y.b := rfl
@[simp] lemma Heis3.mul_c (x y : Heis3) : (x * y).c = x.c + y.c + x.a * y.b := rfl
@[simp] lemma Heis3.one_a : (1 : Heis3).a = 0 := rfl
@[simp] lemma Heis3.one_b : (1 : Heis3).b = 0 := rfl
@[simp] lemma Heis3.one_c : (1 : Heis3).c = 0 := rfl
@[simp] lemma Heis3.inv_a (x : Heis3) : x⁻¹.a = -x.a := rfl
@[simp] lemma Heis3.inv_b (x : Heis3) : x⁻¹.b = -x.b := rfl
@[simp] lemma Heis3.inv_c (x : Heis3) : x⁻¹.c = -x.c + x.a * x.b := rfl

lemma Heis3.card_eq : Nat.card Heis3 = 3 ^ (2 * 1 + 1) := by
  let e : Heis3 ≃ ZMod 3 × ZMod 3 × ZMod 3 :=
    { toFun := fun x => (x.a, x.b, x.c)
      invFun := fun t => ⟨t.1, t.2.1, t.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  norm_num

lemma mem_center_iff (z : Heis3) : z ∈ Subgroup.center Heis3 ↔ z.a = 0 ∧ z.b = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hz
    have h1 := congrArg Heis3.c (hz ⟨1, 0, 0⟩)
    have h2 := congrArg Heis3.c (hz ⟨0, 1, 0⟩)
    simp only [Heis3.mul_c] at h1 h2
    have hb : z.b = 0 := by linear_combination h1
    have ha : z.a = 0 := by linear_combination -h2
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩ g
    apply Heis3.ext <;> simp [ha, hb, add_comm]

lemma card_center_eq : Nat.card (Subgroup.center Heis3) = 3 := by
  let e : Subgroup.center Heis3 ≃ ZMod 3 :=
    { toFun := fun z => z.1.c
      invFun := fun c => ⟨⟨0, 0, c⟩, (mem_center_iff _).mpr ⟨rfl, rfl⟩⟩
      left_inv := fun ⟨z, hz⟩ => by
        obtain ⟨ha, hb⟩ := (mem_center_iff z).mp hz
        ext1
        exact Heis3.ext ha.symm hb.symm rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_zmod]

lemma commutator_eq_center : commutator Heis3 = Subgroup.center Heis3 := by
  apply le_antisymm
  · rw [commutator, Subgroup.commutator_le]
    intro x _ y _
    rw [mem_center_iff, commutatorElement_def]
    simp only [Heis3.mul_a, Heis3.mul_b, Heis3.inv_a, Heis3.inv_b]
    constructor <;> ring
  · intro z hz
    obtain ⟨ha, hb⟩ := (mem_center_iff z).mp hz
    have hcomm : ⁅(⟨1, 0, 0⟩ : Heis3), (⟨0, 1, 0⟩ : Heis3)⁆ = ⟨0, 0, 1⟩ := by
      rw [commutatorElement_def]
      apply Heis3.ext <;> simp
    have h1 : (⟨0, 0, 1⟩ : Heis3) ∈ commutator Heis3 := by
      rw [← hcomm, commutator]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have h2 : (⟨0, 0, 2⟩ : Heis3) ∈ commutator Heis3 := by
      have hmul : (⟨0, 0, 1⟩ : Heis3) * ⟨0, 0, 1⟩ = ⟨0, 0, 2⟩ := by
        apply Heis3.ext <;> simp; decide
      rw [← hmul]
      exact Subgroup.mul_mem _ h1 h1
    rcases z with ⟨za, zb, zc⟩
    dsimp at ha hb
    subst ha hb
    fin_cases zc
    · exact Subgroup.one_mem _
    · exact h1
    · exact h2

lemma hz3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

lemma frattini_eq_center : frattini Heis3 = Subgroup.center Heis3 := by
  apply le_antisymm
  · let H1 : Subgroup Heis3 :=
      { carrier := {g | g.b = 0}
        mul_mem' := fun {x y} hx hy => by
          change x.b = 0 at hx; change y.b = 0 at hy; change (x * y).b = 0; simp [hx, hy]
        one_mem' := rfl
        inv_mem' := fun {x} hx => by change x.b = 0 at hx; change x⁻¹.b = 0; simp [hx] }
    let H2 : Subgroup Heis3 :=
      { carrier := {g | g.a = 0}
        mul_mem' := fun {x y} hx hy => by
          change x.a = 0 at hx; change y.a = 0 at hy; change (x * y).a = 0; simp [hx, hy]
        one_mem' := rfl
        inv_mem' := fun {x} hx => by change x.a = 0 at hx; change x⁻¹.a = 0; simp [hx] }
    have hH1 : IsCoatom H1 := by
      refine ⟨fun h => ?_, fun K hK => ?_⟩
      · have hmem : (⟨0, 1, 0⟩ : Heis3) ∈ H1 := h.symm ▸ Subgroup.mem_top _
        change (1 : ZMod 3) = 0 at hmem
        revert hmem; decide
      · rw [eq_top_iff]
        intro g _
        obtain ⟨k, hkK, hkH1⟩ := SetLike.exists_of_lt hK
        have hmem_kb : (⟨0, k.b, 0⟩ : Heis3) ∈ K := by
          have hin : (⟨k.a, 0, k.c - k.a * k.b⟩ : Heis3) ∈ K :=
            hK.le (show (0 : ZMod 3) = 0 from rfl)
          have hmul : (⟨k.a, 0, k.c - k.a * k.b⟩ : Heis3)⁻¹ * k = ⟨0, k.b, 0⟩ := by
            apply Heis3.ext <;> simp <;> ring
          rw [← hmul]
          exact K.mul_mem (K.inv_mem hin) hkK
        have hmem_1 : (⟨0, 1, 0⟩ : Heis3) ∈ K := by
          have hkb : k.b ≠ 0 := hkH1
          rcases hz3_cases k.b with h | h | h
          · exact absurd h hkb
          · rwa [h] at hmem_kb
          · have hsq : (⟨0, 2, 0⟩ : Heis3) * ⟨0, 2, 0⟩ = ⟨0, 1, 0⟩ := by
              apply Heis3.ext <;> simp <;> decide
            rw [← hsq]
            rw [h] at hmem_kb
            exact K.mul_mem hmem_kb hmem_kb
        have hmem_2 : (⟨0, 2, 0⟩ : Heis3) ∈ K := by
          have hsq : (⟨0, 1, 0⟩ : Heis3) * ⟨0, 1, 0⟩ = ⟨0, 2, 0⟩ := by
            apply Heis3.ext <;> simp <;> decide
          rw [← hsq]
          exact K.mul_mem hmem_1 hmem_1
        have hg_decomp : g = ⟨g.a, 0, g.c - g.a * g.b⟩ * ⟨0, g.b, 0⟩ := by
          apply Heis3.ext <;> simp <;> ring
        rw [hg_decomp]
        refine K.mul_mem (hK.le (show (0 : ZMod 3) = 0 from rfl)) ?_
        rcases hz3_cases g.b with h | h | h <;> rw [h]
        · exact K.one_mem
        · exact hmem_1
        · exact hmem_2
    have hH2 : IsCoatom H2 := by
      refine ⟨fun h => ?_, fun K hK => ?_⟩
      · have hmem : (⟨1, 0, 0⟩ : Heis3) ∈ H2 := h.symm ▸ Subgroup.mem_top _
        change (1 : ZMod 3) = 0 at hmem
        revert hmem; decide
      · rw [eq_top_iff]
        intro g _
        obtain ⟨k, hkK, hkH2⟩ := SetLike.exists_of_lt hK
        have hmem_ka : (⟨k.a, 0, 0⟩ : Heis3) ∈ K := by
          have hin : (⟨0, k.b, k.c⟩ : Heis3) ∈ K := hK.le (show (0 : ZMod 3) = 0 from rfl)
          have hmul : k * (⟨0, k.b, k.c⟩ : Heis3)⁻¹ = ⟨k.a, 0, -k.a * k.b⟩ := by
            apply Heis3.ext <;> simp <;> ring
          have hmul2 : (⟨k.a, 0, -k.a * k.b⟩ : Heis3) * ⟨0, 0, k.a * k.b⟩ = ⟨k.a, 0, 0⟩ := by
            apply Heis3.ext <;> simp <;> ring
          have hzmem : (⟨0, 0, k.a * k.b⟩ : Heis3) ∈ K :=
            hK.le (show (0 : ZMod 3) = 0 from rfl)
          rw [← hmul2, ← hmul]
          exact K.mul_mem (K.mul_mem hkK (K.inv_mem hin)) hzmem
        have hmem_1 : (⟨1, 0, 0⟩ : Heis3) ∈ K := by
          have hka : k.a ≠ 0 := hkH2
          rcases hz3_cases k.a with h | h | h
          · exact absurd h hka
          · rwa [h] at hmem_ka
          · have hsq : (⟨2, 0, 0⟩ : Heis3) * ⟨2, 0, 0⟩ = ⟨1, 0, 0⟩ := by
              apply Heis3.ext <;> simp <;> decide
            rw [← hsq]
            rw [h] at hmem_ka
            exact K.mul_mem hmem_ka hmem_ka
        have hmem_2 : (⟨2, 0, 0⟩ : Heis3) ∈ K := by
          have hsq : (⟨1, 0, 0⟩ : Heis3) * ⟨1, 0, 0⟩ = ⟨2, 0, 0⟩ := by
            apply Heis3.ext <;> simp <;> decide
          rw [← hsq]
          exact K.mul_mem hmem_1 hmem_1
        have hg_decomp : g = ⟨g.a, 0, 0⟩ * ⟨0, g.b, g.c - g.a * g.b⟩ := by
          apply Heis3.ext <;> simp <;> ring
        rw [hg_decomp]
        refine K.mul_mem ?_ (hK.le (show (0 : ZMod 3) = 0 from rfl))
        rcases hz3_cases g.a with h | h | h <;> rw [h]
        · exact K.one_mem
        · exact hmem_1
        · exact hmem_2
    intro g hg
    rw [mem_center_iff]
    exact ⟨frattini_le_coatom hH2 hg, frattini_le_coatom hH1 hg⟩
  · rw [frattini, Order.radical, le_iInf₂_iff]
    intro M hM
    by_contra hnot
    have hlt : M < M ⊔ Subgroup.center Heis3 :=
      lt_of_le_of_ne le_sup_left (fun h => hnot (h ▸ le_sup_right))
    have htop : M ⊔ Subgroup.center Heis3 = ⊤ := hM.2 _ hlt
    have hnorm_sup : M ⊔ Subgroup.center Heis3 ≤ Subgroup.normalizer M := by
      refine sup_le Subgroup.le_normalizer ?_
      intro z hz
      rw [Subgroup.mem_normalizer_iff]
      intro m
      rw [← Subgroup.mem_center_iff.mp hz m, mul_inv_cancel_right]
    have hnorm : M.Normal :=
      Subgroup.normalizer_eq_top_iff.mp (top_le_iff.mp (htop ▸ hnorm_sup))
    let q := QuotientGroup.mk' M
    have hq_surj : Subgroup.map q (Subgroup.center Heis3) = ⊤ := by
      have h1 : Subgroup.map q (M ⊔ Subgroup.center Heis3) = ⊤ := by
        rw [htop, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective M)]
      rw [Subgroup.map_sup] at h1
      have hMbot : Subgroup.map q M = ⊥ := by
        ext x
        simp only [Subgroup.mem_map, Subgroup.mem_bot, q]
        constructor
        · rintro ⟨m, hm, rfl⟩
          exact (QuotientGroup.eq_one_iff m).mpr hm
        · intro hx
          exact ⟨1, M.one_mem, hx.symm⟩
      rwa [hMbot, bot_sup_eq] at h1
    have hcomm_le : commutator Heis3 ≤ M := by
      rw [commutator, Subgroup.commutator_le]
      intro x _ y _
      have hx : q x ∈ Subgroup.map q (Subgroup.center Heis3) := hq_surj ▸ Subgroup.mem_top _
      have hy : q y ∈ Subgroup.map q (Subgroup.center Heis3) := hq_surj ▸ Subgroup.mem_top _
      obtain ⟨z1, hz1, hqz1⟩ := hx
      obtain ⟨z2, hz2, hqz2⟩ := hy
      rw [← QuotientGroup.eq_one_iff ⁅x, y⁆]
      change q ⁅x, y⁆ = 1
      have hcomm_eq : q ⁅x, y⁆ = ⁅q x, q y⁆ :=
        map_commutatorElement q x y
      rw [hcomm_eq, ← hqz1, ← hqz2, ← map_commutatorElement q z1 z2]
      have hzcomm : ⁅z1, z2⁆ = 1 := by
        rw [commutatorElement_def, ← Subgroup.mem_center_iff.mp hz1 z2, mul_inv_cancel_right,
          mul_inv_cancel]
      rw [hzcomm, map_one]
    exact hnot (commutator_eq_center ▸ hcomm_le)

lemma pow_two_mod_three {K : Type} [Field K] (h8 : (2 : K) ^ 3 = 1) (n m : ℕ)
    (h : n % 3 = m % 3) : (2 : K) ^ n = (2 : K) ^ m := by
  have hpow : ∀ k : ℕ, (2 : K) ^ k = (2 : K) ^ (k % 3) := by
    intro k
    conv_lhs => rw [← Nat.div_add_mod k 3]
    rw [pow_add, pow_mul, h8, one_pow, one_mul]
  rw [hpow n, hpow m, h]

lemma fin3_zmod_eq_iff (i j : Fin 3) : (i.val : ZMod 3) = (j.val : ZMod 3) ↔ i = j := by
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at hv
    exact Fin.ext hv
  · intro h; rw [h]

def blockA (K : Type) [Field K] (g : Heis3) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j =>
    if (i.val : ZMod 3) + g.a = (j.val : ZMod 3) then
      (2 : K) ^ (g.c.val + g.b.val * i.val)
    else 0

lemma blockA_one (K : Type) [Field K] : blockA K (1 : Heis3) = 1 := by
  ext i j
  rw [Matrix.one_apply]
  dsimp [blockA]
  simp only [Heis3.one_a, Heis3.one_b, Heis3.one_c, add_zero, ZMod.val_zero, zero_mul,
    fin3_zmod_eq_iff]
  split_ifs <;> simp

lemma blockA_mul (K : Type) [Field K] (h8 : (2 : K) ^ 3 = 1) (x y : Heis3) :
    blockA K (x * y) = blockA K x * blockA K y := by
  ext i k
  dsimp [blockA, Matrix.mul_apply]
  let j0 : Fin 3 := ⟨((i.val : ZMod 3) + x.a).val, ZMod.val_lt _⟩
  have hj0 : (j0.val : ZMod 3) = (i.val : ZMod 3) + x.a := by
    dsimp [j0]
    exact ZMod.natCast_zmod_val _
  have hiff : ∀ j : Fin 3, ((i.val : ZMod 3) + x.a = (j.val : ZMod 3)) ↔ j = j0 := by
    intro j
    rw [← hj0, eq_comm, fin3_zmod_eq_iff]
  have hsum : (∑ j : Fin 3,
      (if (i.val : ZMod 3) + x.a = (j.val : ZMod 3) then
        (2 : K) ^ (x.c.val + x.b.val * i.val) else 0) *
      (if (j.val : ZMod 3) + y.a = (k.val : ZMod 3) then
        (2 : K) ^ (y.c.val + y.b.val * j.val) else 0)) =
      if (i.val : ZMod 3) + (x.a + y.a) = (k.val : ZMod 3) then
        (2 : K) ^ (x.c.val + x.b.val * i.val) *
        (2 : K) ^ (y.c.val + y.b.val * j0.val)
      else 0 := by
    rw [Finset.sum_eq_single j0]
    · have hself : (i.val : ZMod 3) + x.a = (j0.val : ZMod 3) := hj0.symm
      simp only [hself, ↓reduceIte]
      rw [hj0, add_assoc]
      split_ifs <;> ring
    · intro j _ hj
      have hne : ¬ ((i.val : ZMod 3) + x.a = (j.val : ZMod 3)) := by
        rw [hiff]
        exact hj
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hsum]
  change (if (i.val : ZMod 3) + (x.a + y.a) = (k.val : ZMod 3) then
      (2 : K) ^ ((x.c + y.c + x.a * y.b).val + (x.b + y.b).val * i.val) else 0) = _
  split_ifs with h
  · rw [← pow_add]
    apply pow_two_mod_three h8
    have hc : (x.c + y.c + x.a * y.b).val % 3 = (x.c.val + y.c.val + x.a.val * y.b.val) % 3 := by
      rw [ZMod.val_add, ZMod.val_add, ZMod.val_mul]
      omega
    have hb : (x.b + y.b).val % 3 = (x.b.val + y.b.val) % 3 := by
      rw [ZMod.val_add]
      omega
    have hj0_mod : j0.val % 3 = (i.val + x.a.val) % 3 := by
      dsimp [j0]
      rw [ZMod.val_add, ZMod.val_natCast_of_lt i.isLt]
      omega
    have hleft : ((x.c + y.c + x.a * y.b).val + (x.b + y.b).val * i.val) % 3 =
        (x.c.val + y.c.val + x.a.val * y.b.val + (x.b.val + y.b.val) * i.val) % 3 := by
      rw [Nat.add_mod, hc, Nat.mul_mod, hb, ← Nat.mul_mod, ← Nat.add_mod]
    have hright : (x.c.val + x.b.val * i.val + (y.c.val + y.b.val * j0.val)) % 3 =
        (x.c.val + x.b.val * i.val + (y.c.val + y.b.val * (i.val + x.a.val))) % 3 := by
      have hmul : (y.b.val * j0.val) % 3 = (y.b.val * (i.val + x.a.val)) % 3 := by
        rw [Nat.mul_mod, hj0_mod, ← Nat.mul_mod]
      calc (x.c.val + x.b.val * i.val + (y.c.val + y.b.val * j0.val)) % 3
          = ((x.c.val + x.b.val * i.val) % 3 + (y.c.val + y.b.val * j0.val) % 3) % 3 := Nat.add_mod _ _ _
        _ = ((x.c.val + x.b.val * i.val) % 3 + (y.c.val % 3 + (y.b.val * j0.val) % 3) % 3) % 3 := by
            rw [Nat.add_mod y.c.val]
        _ = ((x.c.val + x.b.val * i.val) % 3 + (y.c.val % 3 + (y.b.val * (i.val + x.a.val)) % 3) % 3) % 3 := by
            rw [hmul]
        _ = ((x.c.val + x.b.val * i.val) % 3 + (y.c.val + y.b.val * (i.val + x.a.val)) % 3) % 3 := by
            rw [← Nat.add_mod y.c.val]
        _ = (x.c.val + x.b.val * i.val + (y.c.val + y.b.val * (i.val + x.a.val))) % 3 := (Nat.add_mod _ _ _).symm
    rw [hleft, hright]
    ring_nf
  · rfl

def blockD (K : Type) [Field K] (g : Heis3) : Matrix Unit Unit K :=
  Matrix.of fun _ _ => (2 : K) ^ g.a.val

lemma blockD_one (K : Type) [Field K] : blockD K (1 : Heis3) = 1 := by
  ext _ _
  rw [Matrix.one_apply]
  dsimp [blockD]
  simp

lemma blockD_mul (K : Type) [Field K] (h8 : (2 : K) ^ 3 = 1) (x y : Heis3) :
    blockD K (x * y) = blockD K x * blockD K y := by
  ext _ _
  dsimp [blockD, Matrix.mul_apply]
  rw [Finset.univ_unique, Finset.sum_singleton, ← pow_add]
  apply pow_two_mod_three h8
  simp only [Heis3.mul_a, ZMod.val_add]
  omega

def repMat (K : Type) [Field K] (g : Heis3) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) K :=
  Matrix.fromBlocks (blockA K g) 0 0 (blockD K g)

def repHom (K : Type) [Field K] (h8 : (2 : K) ^ 3 = 1) :
    Heis3 →* Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) K where
  toFun := repMat K
  map_one' := by
    dsimp [repMat]
    rw [blockA_one, blockD_one, Matrix.fromBlocks_one]
  map_mul' x y := by
    dsimp [repMat]
    rw [Matrix.fromBlocks_multiply]
    simp [blockA_mul K h8, blockD_mul K h8]

def rho (K : Type) [Field K] (h8 : (2 : K) ^ 3 = 1) :
    Heis3 →* Matrix.GeneralLinearGroup (Fin 3 ⊕ Unit) K :=
  MonoidHom.toHomUnits (repHom K h8)

lemma rho_injective (K : Type) [Field K] (h8 : (2 : K) ^ 3 = 1) (hne : (2 : K) ≠ 1) :
    Function.Injective (rho K h8) := by
  have h22 : (2 : K) ^ 2 ≠ 1 := by
    intro hsq
    apply hne
    have hmul : (2 : K) ^ 3 = (2 : K) ^ 2 * 2 := by ring
    rw [h8, hsq, one_mul] at hmul
    exact hmul.symm
  rw [injective_iff_map_eq_one]
  intro g hg
  have hmat : repMat K g = 1 := congrArg Units.val hg
  have hA : blockA K g = 1 := by
    ext i j
    have hsub := congrArg (fun M => M (Sum.inl i) (Sum.inl j)) hmat
    dsimp [repMat] at hsub
    rw [Matrix.one_apply] at hsub
    rw [Matrix.one_apply]
    simpa using hsub
  have ha0 : g.a = 0 := by
    have h00 := congrArg (fun M => M 0 0) hA
    dsimp [blockA] at h00
    rw [Matrix.one_apply] at h00
    simp only [Fin.val_zero, Nat.cast_zero, zero_add, ↓reduceIte] at h00
    by_contra hne_a
    have hfalse : g.a ≠ (0 : ZMod 3) := hne_a
    simp only [hfalse, ↓reduceIte] at h00
    exact zero_ne_one h00
  have hc0 : g.c = 0 := by
    have h00 := congrArg (fun M => M 0 0) hA
    dsimp [blockA] at h00
    rw [Matrix.one_apply] at h00
    simp only [Fin.val_zero, Nat.cast_zero, zero_add, ha0, ↓reduceIte, mul_zero, add_zero] at h00
    rcases hz3_cases g.c with h | h | h
    · exact h
    · rw [h, ZMod.val_one, pow_one] at h00; exact absurd h00 hne
    · rw [h, show (2 : ZMod 3).val = 2 from rfl] at h00; exact absurd h00 h22
  have hb0 : g.b = 0 := by
    have h11 := congrArg (fun M => M 1 1) hA
    dsimp [blockA] at h11
    rw [Matrix.one_apply] at h11
    simp only [Fin.val_one, Nat.cast_one, ha0, add_zero, ↓reduceIte, hc0, ZMod.val_zero,
      zero_add, mul_one] at h11
    rcases hz3_cases g.b with h | h | h
    · exact h
    · rw [h, ZMod.val_one, pow_one] at h11; exact absurd h11 hne
    · rw [h, show (2 : ZMod 3).val = 2 from rfl] at h11; exact absurd h11 h22
  exact Heis3.ext ha0 hb0 hc0

def flipAut : Heis3 ≃* Heis3 where
  toFun g := ⟨g.b, -g.a, g.c - g.a * g.b⟩
  invFun g := ⟨-g.b, g.a, g.c - g.a * g.b⟩
  left_inv g := by apply Heis3.ext <;> dsimp <;> ring
  right_inv g := by apply Heis3.ext <;> dsimp <;> ring
  map_mul' x y := by apply Heis3.ext <;> simp <;> ring

lemma flipAut_fixesCenter : OMA.S_mo_130667.FixesCenter flipAut := by
  intro z hz
  obtain ⟨ha, hb⟩ := (mem_center_iff z).mp hz
  apply Heis3.ext <;> dsimp only [flipAut]
  · exact hb.trans ha.symm
  · simp [ha, hb]
  · simp [ha, hb]

lemma flipAut_not_induced (K : Type) [Field K] (h8 : (2 : K) ^ 3 = 1)
    (h7 : (1 : K) + 2 + 4 = 0) (hne : (2 : K) ≠ 1) :
    ¬ OMA.S_mo_130667.InducedBySL (rho K h8) flipAut := by
  rintro ⟨s, hs⟩
  have h1 := congrArg (fun u : Matrix.GeneralLinearGroup (Fin 3 ⊕ Unit) K =>
      Matrix.trace (u : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) K))
    (hs ⟨0, 1, 0⟩)
  have hflip : flipAut ⟨0, 1, 0⟩ = ⟨1, 0, 0⟩ := by
    apply Heis3.ext <;> dsimp [flipAut] <;> ring
  rw [hflip] at h1
  have hconj : Matrix.trace ((Matrix.SpecialLinearGroup.toGL s * rho K h8 ⟨0, 1, 0⟩ *
      (Matrix.SpecialLinearGroup.toGL s)⁻¹ :
      Matrix.GeneralLinearGroup (Fin 3 ⊕ Unit) K) :
      Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) K) =
      Matrix.trace ((rho K h8 ⟨0, 1, 0⟩ :
        Matrix.GeneralLinearGroup (Fin 3 ⊕ Unit) K) :
        Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) K) := by
    rw [Units.val_mul, Units.val_mul, Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
    rw [Matrix.trace_mul_cycle]
    have hinv : (((Matrix.SpecialLinearGroup.toGL s)⁻¹ :
        Matrix.GeneralLinearGroup (Fin 3 ⊕ Unit) K) :
        Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) K) *
        (s : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) K) = 1 := by
      have hm := congrArg Units.val (inv_mul_cancel (Matrix.SpecialLinearGroup.toGL s))
      rwa [Units.val_mul, Units.val_one, Matrix.SpecialLinearGroup.coe_GL_coe_matrix] at hm
    rw [hinv, one_mul]
  rw [hconj] at h1
  have htr1 : Matrix.trace ((rho K h8 ⟨1, 0, 0⟩ :
      Matrix.GeneralLinearGroup (Fin 3 ⊕ Unit) K) :
      Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) K) = 2 := by
    change Matrix.trace (repMat K ⟨1, 0, 0⟩) = 2
    rw [Matrix.trace, Fintype.sum_sum_type]
    dsimp [Matrix.diag]
    have hA : (∑ i : Fin 3, repMat K ⟨1, 0, 0⟩ (Sum.inl i) (Sum.inl i)) = 0 := by
      rw [Finset.sum_eq_zero]
      intro i _
      dsimp [repMat, blockA]
      have hi : ¬ ((i.val : ZMod 3) + 1 = (i.val : ZMod 3)) := by
        intro h
        have h10 : (1 : ZMod 3) = 0 := by linear_combination h
        revert h10; decide
      simp [hi]
    have hD : (∑ u : Unit, repMat K ⟨1, 0, 0⟩ (Sum.inr u) (Sum.inr u)) = 2 := by
      rw [Finset.univ_unique, Finset.sum_singleton]
      dsimp [repMat, blockD]
      rw [ZMod.val_one, pow_one]
    rw [hA, hD, zero_add]
  have htr2 : Matrix.trace ((rho K h8 ⟨0, 1, 0⟩ :
      Matrix.GeneralLinearGroup (Fin 3 ⊕ Unit) K) :
      Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) K) = 1 := by
    change Matrix.trace (repMat K ⟨0, 1, 0⟩) = 1
    rw [Matrix.trace, Fintype.sum_sum_type]
    dsimp [Matrix.diag]
    have hA : (∑ i : Fin 3, repMat K ⟨0, 1, 0⟩ (Sum.inl i) (Sum.inl i)) = 0 := by
      rw [Fin.sum_univ_three]
      dsimp [repMat, blockA]
      simp only [add_zero, ↓reduceIte,
        ZMod.val_zero, ZMod.val_one, zero_add, one_mul, Fin.val_zero, Fin.val_one, Fin.val_two]
      have h7' : (7 : K) = 0 := by linear_combination h7
      norm_num
      exact h7'
    have hD : (∑ u : Unit, repMat K ⟨0, 1, 0⟩ (Sum.inr u) (Sum.inr u)) = 1 := by
      rw [Finset.univ_unique, Finset.sum_singleton]
      dsimp [repMat, blockD]
      simp
    rw [hA, hD, zero_add]
  rw [htr1, htr2] at h1
  exact hne h1

end Mo130667

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_130667.main) := by
  intro hmain
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hex : OMA.S_mo_130667.Extraspecial Mo130667.Heis3 3 :=
    ⟨Mo130667.card_center_eq, Mo130667.commutator_eq_center, Mo130667.frattini_eq_center⟩
  have h8 : (2 : ZMod 7) ^ 3 = 1 := by decide +revert
  have h7 : (1 : ZMod 7) + 2 + 4 = 0 := by decide +revert
  have hne : (2 : ZMod 7) ≠ 1 := by decide +revert
  have hres := hmain Mo130667.Heis3 3 1 Nat.prime_three ⟨1, rfl⟩
    Mo130667.Heis3.card_eq hex (ZMod 7) (Fin 3 ⊕ Unit) (Mo130667.rho (ZMod 7) h8)
    (Mo130667.rho_injective (ZMod 7) h8 hne)
  exact Mo130667.flipAut_not_induced (ZMod 7) h8 h7 hne
    (hres.1 Mo130667.flipAut Mo130667.flipAut_fixesCenter)
