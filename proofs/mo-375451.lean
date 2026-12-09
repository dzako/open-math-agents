import OMAStatements.S_mo_375451

namespace OMA.S_mo_375451.Proof

open OMA.S_mo_375451 Finset
open scoped BigOperators

private noncomputable def shift (k : ℤ) (f : ℤ →₀ ZMod 3) : ℤ →₀ ZMod 3 :=
  f.equivMapDomain (Equiv.addRight k)

private lemma shift_apply (k : ℤ) (f : ℤ →₀ ZMod 3) (x : ℤ) : shift k f x = f (x - k) := by
  simp only [shift, Finsupp.equivMapDomain_apply]
  congr 1

private lemma shift_zero (f : ℤ →₀ ZMod 3) : shift 0 f = f := by
  ext x; simp [shift_apply]

private lemma shift_add (k₁ k₂ : ℤ) (f : ℤ →₀ ZMod 3) :
    shift (k₁ + k₂) f = shift k₁ (shift k₂ f) := by
  ext x; simp only [shift_apply]; congr 1; omega

private lemma shift_add_fun (k : ℤ) (f g : ℤ →₀ ZMod 3) :
    shift k (f + g) = shift k f + shift k g := by
  ext x; simp [shift_apply]

private lemma shift_neg (k : ℤ) (f : ℤ →₀ ZMod 3) : shift k (-f) = -shift k f := by
  ext x; simp [shift_apply]

private lemma shift_zero_fun (k : ℤ) : shift k 0 = 0 := by
  ext x; simp [shift_apply]

private lemma shift_single (k a : ℤ) (c : ZMod 3) :
    shift k (Finsupp.single a c) = Finsupp.single (a + k) c := by
  ext x
  simp only [shift_apply, Finsupp.single_apply]
  by_cases h : a = x - k
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

-- Shift-invariant bilinear 2-cocycle β : (ℤ →₀ ZMod 3) → (ℤ →₀ ZMod 3) → (ℕ →₀ ZMod 3)
private noncomputable def beta (f g : ℤ →₀ ZMod 3) : ℕ →₀ ZMod 3 :=
  ∑ i ∈ f.support, ∑ j ∈ g.support,
    if i < j then Finsupp.single (j - i - 1).toNat (f i * g j) else 0

private lemma beta_apply (f g : ℤ →₀ ZMod 3) (m : ℕ) :
    beta f g m = ∑ i ∈ f.support, f i * g (i + (m : ℤ) + 1) := by
  simp only [beta, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hmem : i + (m : ℤ) + 1 ∈ g.support
  · rw [Finset.sum_eq_single (i + (m : ℤ) + 1)]
    · have hlt : i < i + (m : ℤ) + 1 := by omega
      have hnat : (i + (m : ℤ) + 1 - i - 1).toNat = m := by omega
      simp [hlt, hnat]
    · intro j _ hj
      split_ifs with hlt
      · rw [Finsupp.single_apply, if_neg]
        intro heq; apply hj; omega
      · simp
    · intro h; exact False.elim (h hmem)
  · have hg0 : g (i + (m : ℤ) + 1) = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [hg0, mul_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    split_ifs with hlt
    · rw [Finsupp.single_apply, if_neg]
      intro heq
      have hjeq : j = i + (m : ℤ) + 1 := by omega
      exact hmem (hjeq ▸ hj)
    · simp

private lemma beta_apply_of_superset {f g : ℤ →₀ ZMod 3} {S : Finset ℤ} (hS : f.support ⊆ S) (m : ℕ) :
    beta f g m = ∑ i ∈ S, f i * g (i + (m : ℤ) + 1) := by
  rw [beta_apply]
  refine Finset.sum_subset hS fun i _ hi => ?_
  rw [Finsupp.notMem_support_iff.mp hi, zero_mul]

private lemma beta_add_left (f₁ f₂ g : ℤ →₀ ZMod 3) :
    beta (f₁ + f₂) g = beta f₁ g + beta f₂ g := by
  ext m
  have h1 : (f₁ + f₂).support ⊆ f₁.support ∪ f₂.support := Finsupp.support_add
  rw [Finsupp.add_apply, beta_apply_of_superset h1, beta_apply_of_superset Finset.subset_union_left,
    beta_apply_of_superset Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.add_apply, add_mul]

private lemma beta_add_right (f g₁ g₂ : ℤ →₀ ZMod 3) :
    beta f (g₁ + g₂) = beta f g₁ + beta f g₂ := by
  ext m
  simp only [Finsupp.add_apply, beta_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by rw [mul_add]

private lemma beta_zero_left (g : ℤ →₀ ZMod 3) : beta 0 g = 0 := by
  ext m; simp [beta_apply]

private lemma beta_zero_right (f : ℤ →₀ ZMod 3) : beta f 0 = 0 := by
  ext m; simp [beta_apply]

private lemma beta_neg_left (f g : ℤ →₀ ZMod 3) : beta (-f) g = -beta f g := by
  have h : beta (-f) g + beta f g = 0 := by rw [← beta_add_left, neg_add_cancel, beta_zero_left]
  exact eq_neg_of_add_eq_zero_left h

private lemma beta_shift (k : ℤ) (f g : ℤ →₀ ZMod 3) :
    beta (shift k f) (shift k g) = beta f g := by
  ext m
  have hsup : (shift k f).support = f.support.map (Equiv.addRight k).toEmbedding := by
    ext x
    simp only [Finsupp.mem_support_iff, shift_apply, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_addRight]
    constructor
    · intro hx; exact ⟨x - k, hx, by omega⟩
    · rintro ⟨a, ha, rfl⟩; simpa using ha
  rw [beta_apply, hsup, Finset.sum_map, beta_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.coe_toEmbedding, Equiv.coe_addRight, shift_apply]
  congr 1
  · congr 1; omega
  · congr 1; omega

private lemma beta_single_single (a b : ℤ) (c d : ZMod 3) (m : ℕ) :
    beta (Finsupp.single a c) (Finsupp.single b d) m =
      if b = a + (m : ℤ) + 1 then c * d else 0 := by
  have hsub : (Finsupp.single a c).support ⊆ {a} := Finsupp.support_single_subset
  rw [beta_apply_of_superset hsub, Finset.sum_singleton, Finsupp.single_eq_same, Finsupp.single_apply]
  split_ifs <;> simp

-- The 2-generated, 3-step solvable counterexample group G
private structure G where
  z : ℕ →₀ ZMod 3
  f : ℤ →₀ ZMod 3
  k : ℤ
  deriving DecidableEq

private lemma G_ext {x y : G} (hz : x.z = y.z) (hf : x.f = y.f) (hk : x.k = y.k) : x = y := by
  cases x; cases y; simp only at hz hf hk; subst hz; subst hf; subst hk; rfl

private noncomputable instance : Group G where
  one := ⟨0, 0, 0⟩
  mul x y := ⟨x.z + y.z + beta x.f (shift x.k y.f), x.f + shift x.k y.f, x.k + y.k⟩
  inv x := ⟨-x.z + beta (shift (-x.k) x.f) (shift (-x.k) x.f), -(shift (-x.k) x.f), -x.k⟩
  mul_assoc x y z := by
    apply G_ext
    · change (x.z + y.z + beta x.f (shift x.k y.f)) + z.z +
          beta (x.f + shift x.k y.f) (shift (x.k + y.k) z.f) =
        x.z + (y.z + z.z + beta y.f (shift y.k z.f)) +
          beta x.f (shift x.k (y.f + shift y.k z.f))
      rw [shift_add, beta_add_left, beta_shift, shift_add_fun, beta_add_right]
      abel
    · change (x.f + shift x.k y.f) + shift (x.k + y.k) z.f =
        x.f + shift x.k (y.f + shift y.k z.f)
      rw [shift_add, shift_add_fun, add_assoc]
    · exact add_assoc x.k y.k z.k
  one_mul x := by
    apply G_ext
    · change 0 + x.z + beta 0 (shift 0 x.f) = x.z
      rw [beta_zero_left, zero_add, add_zero]
    · change 0 + shift 0 x.f = x.f
      rw [shift_zero, zero_add]
    · exact zero_add x.k
  mul_one x := by
    apply G_ext
    · change x.z + 0 + beta x.f (shift x.k 0) = x.z
      rw [shift_zero_fun, beta_zero_right, add_zero, add_zero]
    · change x.f + shift x.k 0 = x.f
      rw [shift_zero_fun, add_zero]
    · exact add_zero x.k
  inv_mul_cancel x := by
    apply G_ext
    · change (-x.z + beta (shift (-x.k) x.f) (shift (-x.k) x.f)) + x.z +
          beta (-(shift (-x.k) x.f)) (shift (-x.k) x.f) = 0
      rw [beta_neg_left]
      abel
    · change -(shift (-x.k) x.f) + shift (-x.k) x.f = 0
      exact neg_add_cancel _
    · exact neg_add_cancel x.k

private lemma G_one_z : (1 : G).z = 0 := rfl
private lemma G_one_f : (1 : G).f = 0 := rfl
private lemma G_one_k : (1 : G).k = 0 := rfl
private lemma G_mul_z (x y : G) : (x * y).z = x.z + y.z + beta x.f (shift x.k y.f) := rfl
private lemma G_mul_f (x y : G) : (x * y).f = x.f + shift x.k y.f := rfl
private lemma G_mul_k (x y : G) : (x * y).k = x.k + y.k := rfl
private lemma G_inv_k (x : G) : (x⁻¹).k = -x.k := rfl
private lemma G_inv_f (x : G) : (x⁻¹).f = -(shift (-x.k) x.f) := rfl

private lemma zmod3_add3 (c : ZMod 3) : c + c + c = 0 := by
  fin_cases c <;> decide

private lemma finsupp_zmod3_add3 {α : Type*} (u : α →₀ ZMod 3) : u + u + u = 0 := by
  ext i; simp [zmod3_add3]

private lemma G_pow3_of_k_zero {x : G} (hk : x.k = 0) : x ^ 3 = 1 := by
  have h3 : x ^ 3 = x * x * x := by simp only [pow_succ, pow_zero, one_mul]
  rw [h3]
  apply G_ext
  · rw [G_mul_z, G_mul_z, G_mul_f, G_mul_k, hk, add_zero, shift_zero, beta_add_left, G_one_z]
    have h1 : x.z + x.z + beta x.f x.f + x.z + (beta x.f x.f + beta x.f x.f) =
        (x.z + x.z + x.z) + (beta x.f x.f + beta x.f x.f + beta x.f x.f) := by abel
    rw [h1, finsupp_zmod3_add3, finsupp_zmod3_add3, add_zero]
  · rw [G_mul_f, G_mul_f, G_mul_k, hk, add_zero, shift_zero, G_one_f]
    exact finsupp_zmod3_add3 x.f
  · rw [G_mul_k, G_mul_k, hk]; simp [G_one_k]

private lemma G_central_of_f_zero_k_zero {x : G} (hf : x.f = 0) (hk : x.k = 0) (g : G) :
    g * x = x * g := by
  apply G_ext
  · rw [G_mul_z, G_mul_z, hf, hk, shift_zero, shift_zero_fun, beta_zero_left, beta_zero_right]
    abel
  · rw [G_mul_f, G_mul_f, hf, hk, shift_zero, shift_zero_fun, zero_add, add_zero]
  · rw [G_mul_k, G_mul_k, hk, add_zero, zero_add]

private lemma G_conj_k {g x : G} (hk : x.k = 0) : (g * x * g⁻¹).k = 0 := by
  rw [G_mul_k, G_mul_k, G_inv_k, hk]; omega

private lemma G_conj_f {g x : G} (hk : x.k = 0) : (g * x * g⁻¹).f = shift g.k x.f := by
  rw [G_mul_f, G_mul_f, G_mul_k, hk, add_zero, G_inv_f, shift_neg, ← shift_add,
    add_neg_cancel, shift_zero]
  abel

private lemma G_k_pow (x : G) : ∀ n : ℕ, (x ^ n).k = (n : ℤ) * x.k
  | 0 => by simp [G_one_k]
  | n + 1 => by rw [pow_succ, G_mul_k, G_k_pow x n]; push_cast; ring

private lemma G_k_zpow (x : G) (n : ℤ) : (x ^ n).k = n * x.k := by
  cases n with
  | ofNat m => simpa using G_k_pow x m
  | negSucc m =>
    rw [zpow_negSucc, G_inv_k, G_k_pow, Int.negSucc_eq]
    push_cast; ring

-- Projection π : G →* Multiplicative ℤ
private noncomputable def piHom : G →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd x.k
  map_one' := rfl
  map_mul' _ _ := rfl

-- Property 1: Infinite G
private lemma G_infinite : Infinite G :=
  Infinite.of_injective (fun k : ℤ => (⟨0, 0, k⟩ : G)) (fun _ _ h => congrArg G.k h)

-- Property 2: Group.IsSolvable G
private lemma G_solvable : Group.IsSolvable G := by
  let rho : piHom.ker →* Multiplicative (ℤ →₀ ZMod 3) :=
    { toFun := fun x => Multiplicative.ofAdd x.1.f
      map_one' := rfl
      map_mul' := fun x y => by
        have hx : x.1.k = 0 := x.2
        show Multiplicative.ofAdd (x.1.f + shift x.1.k y.1.f) =
          Multiplicative.ofAdd x.1.f * Multiplicative.ofAdd y.1.f
        rw [hx, shift_zero]; rfl }
  have hZ_comm : ∀ a b : rho.ker, a * b = b * a := by
    intro a b
    apply Subtype.ext; apply Subtype.ext
    have ha_f : a.1.1.f = 0 := a.2
    have ha_k : a.1.1.k = 0 := a.1.2
    exact (G_central_of_f_zero_k_zero ha_f ha_k b.1.1).symm
  let _ : CommGroup rho.ker := { (inferInstance : Group rho.ker) with mul_comm := hZ_comm }
  have hker_solv : Group.IsSolvable piHom.ker :=
    Group.isSolvable_of_ker_le_range rho.ker.subtype rho (by simp)
  exact Group.isSolvable_of_ker_le_range piHom.ker.subtype piHom (by simp)

-- Property 3: Group.FG G (2-generated by a and t)
private noncomputable def genA : G := ⟨0, Finsupp.single 0 1, 0⟩
private noncomputable def genT : G := ⟨0, 0, 1⟩

private lemma genT_zpow (n : ℤ) : genT ^ n = ⟨0, 0, n⟩ := by
  have hnat : ∀ m : ℕ, genT ^ m = ⟨0, 0, (m : ℤ)⟩ := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ, ih]
      apply G_ext
      · change 0 + 0 + beta 0 (shift (m : ℤ) 0) = 0
        rw [beta_zero_left, add_zero, add_zero]
      · change 0 + shift (m : ℤ) 0 = 0
        rw [shift_zero_fun, add_zero]
      · change (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ); push_cast; rfl
  cases n with
  | ofNat m => exact hnat m
  | negSucc m =>
    rw [zpow_negSucc, hnat (m + 1)]
    apply G_ext
    · change -0 + beta (shift (-((m + 1 : ℕ) : ℤ)) 0) (shift (-((m + 1 : ℕ) : ℤ)) 0) = 0
      rw [shift_zero_fun, beta_zero_left]; simp
    · change -(shift (-((m + 1 : ℕ) : ℤ)) 0) = 0
      rw [shift_zero_fun, neg_zero]
    · change -((m + 1 : ℕ) : ℤ) = Int.negSucc m; omega

private lemma G_fg : Group.FG G := by
  refine ⟨{genA, genT}, ?_⟩
  let K : Subgroup G := Subgroup.closure ({genA, genT} : Set G)
  have hA : genA ∈ K := Subgroup.subset_closure (by simp)
  have hT : genT ∈ K := Subgroup.subset_closure (by simp)
  have hTk : ∀ k : ℤ, (⟨0, 0, k⟩ : G) ∈ K := fun k => by
    rw [← genT_zpow k]; exact Subgroup.zpow_mem K hT k
  have hEk : ∀ k : ℤ, (⟨0, Finsupp.single k 1, 0⟩ : G) ∈ K := by
    intro k
    have hmem : genT ^ k * genA * (genT ^ k)⁻¹ ∈ K :=
      Subgroup.mul_mem K (Subgroup.mul_mem K (Subgroup.zpow_mem K hT k) hA)
        (Subgroup.inv_mem K (Subgroup.zpow_mem K hT k))
    have heq : genT ^ k * genA * (genT ^ k)⁻¹ = ⟨0, Finsupp.single k 1, 0⟩ := by
      rw [genT_zpow k]
      apply G_ext
      · rw [G_mul_z, G_mul_z, G_mul_f, G_mul_k, G_inv_f]
        change 0 + 0 + beta 0 (shift k (Finsupp.single 0 1)) +
            (-0 + beta (shift (-k) 0) (shift (-k) 0)) +
            beta (0 + shift k (Finsupp.single 0 1)) (shift (k + 0) (-(shift (-k) 0))) = 0
        simp [beta_zero_left, beta_zero_right, shift_zero_fun]
      · rw [G_conj_f (show genA.k = 0 from rfl)]
        change shift k (Finsupp.single 0 1) = Finsupp.single k 1
        rw [shift_single, zero_add]
      · exact G_conj_k (show genA.k = 0 from rfl)
    rwa [heq] at hmem
  have hZm : ∀ m : ℕ, (⟨Finsupp.single m 1, 0, 0⟩ : G) ∈ K := by
    intro m
    let e0 : G := ⟨0, Finsupp.single 0 1, 0⟩
    let em : G := ⟨0, Finsupp.single ((m : ℤ) + 1) 1, 0⟩
    have hmem : (e0 * em) * (em * e0)⁻¹ ∈ K :=
      Subgroup.mul_mem K (Subgroup.mul_mem K (hEk 0) (hEk ((m : ℤ) + 1)))
        (Subgroup.inv_mem K (Subgroup.mul_mem K (hEk ((m : ℤ) + 1)) (hEk 0)))
    have hcomm_eq : (⟨Finsupp.single m 1, 0, 0⟩ : G) * (em * e0) = e0 * em := by
      apply G_ext
      · rw [G_mul_z, G_mul_z, G_mul_z]
        change Finsupp.single m 1 + (0 + 0 + beta (Finsupp.single ((m : ℤ) + 1) 1) (shift 0 (Finsupp.single 0 1))) +
            beta 0 (shift 0 (Finsupp.single ((m : ℤ) + 1) 1 + shift 0 (Finsupp.single 0 1))) =
          0 + 0 + beta (Finsupp.single 0 1) (shift 0 (Finsupp.single ((m : ℤ) + 1) 1))
        simp only [shift_zero, beta_zero_left]
        ext n
        simp only [Finsupp.add_apply, zero_add, add_zero, beta_single_single,
          Finsupp.single_apply]
        have h1 : ¬ ((0 : ℤ) = ((m : ℤ) + 1) + (n : ℤ) + 1) := by omega
        rw [if_neg h1, add_zero]
        by_cases hmn : m = n
        · rw [if_pos hmn, if_pos (by omega)]; ring
        · rw [if_neg hmn, if_neg (by omega)]
      · rw [G_mul_f, G_mul_f, G_mul_f]
        change 0 + shift 0 (Finsupp.single ((m : ℤ) + 1) 1 + shift 0 (Finsupp.single 0 1)) =
          Finsupp.single 0 1 + shift 0 (Finsupp.single ((m : ℤ) + 1) 1)
        simp only [shift_zero, add_comm]
        rw [add_zero]
      · simp [G_mul_k, e0, em]
    have heq : (e0 * em) * (em * e0)⁻¹ = ⟨Finsupp.single m 1, 0, 0⟩ := by
      rw [← hcomm_eq, mul_inv_cancel_right]
    rwa [heq] at hmem
  have hZall : ∀ z : ℕ →₀ ZMod 3, (⟨z, 0, 0⟩ : G) ∈ K := by
    intro z
    induction z using Finsupp.induction with
    | zero => exact Subgroup.one_mem K
    | single_add m c z' _ _ ih =>
      have hsc : (⟨Finsupp.single m c, 0, 0⟩ : G) ∈ K := by
        have hpow : (⟨Finsupp.single m 1, 0, 0⟩ : G) ^ c.val = ⟨Finsupp.single m c, 0, 0⟩ := by
          have hgen : ∀ r : ℕ, (⟨Finsupp.single m 1, 0, 0⟩ : G) ^ r = ⟨Finsupp.single m (r : ZMod 3), 0, 0⟩ := by
            intro r; induction r with
            | zero => apply G_ext <;> simp [G_one_z, G_one_f, G_one_k]
            | succ r ihr =>
              rw [pow_succ, ihr]
              apply G_ext
              · rw [G_mul_z]; simp [beta_zero_left, ← Finsupp.single_add]
              · rw [G_mul_f]; simp [shift_zero_fun]
              · rw [G_mul_k]; simp
          rw [hgen c.val, ZMod.natCast_zmod_val]
        rw [← hpow]
        exact Subgroup.pow_mem K (hZm m) c.val
      have hmul : (⟨Finsupp.single m c, 0, 0⟩ : G) * ⟨z', 0, 0⟩ = ⟨Finsupp.single m c + z', 0, 0⟩ := by
        apply G_ext
        · rw [G_mul_z]; simp [beta_zero_left]
        · rw [G_mul_f]; simp [shift_zero_fun]
        · rw [G_mul_k]; simp
      rw [← hmul]
      exact Subgroup.mul_mem K hsc ih
  have hFall : ∀ f : ℤ →₀ ZMod 3, ∃ z : ℕ →₀ ZMod 3, (⟨z, f, 0⟩ : G) ∈ K := by
    intro f
    induction f using Finsupp.induction with
    | zero => exact ⟨0, Subgroup.one_mem K⟩
    | single_add a c f' _ _ ih =>
      rcases ih with ⟨z', hz'⟩
      have hpow : ∃ z1 : ℕ →₀ ZMod 3, (⟨z1, Finsupp.single a c, 0⟩ : G) ∈ K := by
        have hgen : ∀ r : ℕ, ∃ z1 : ℕ →₀ ZMod 3, (⟨z1, Finsupp.single a (r : ZMod 3), 0⟩ : G) ∈ K := by
          intro r; induction r with
          | zero => exact ⟨0, by rw [Nat.cast_zero, Finsupp.single_zero]; exact Subgroup.one_mem K⟩
          | succ r ihr =>
            rcases ihr with ⟨z1, hz1⟩
            refine ⟨z1 + 0 + beta (Finsupp.single a (r : ZMod 3)) (Finsupp.single a 1), ?_⟩
            have hmul : (⟨z1, Finsupp.single a (r : ZMod 3), 0⟩ : G) * ⟨0, Finsupp.single a 1, 0⟩ =
                ⟨z1 + 0 + beta (Finsupp.single a (r : ZMod 3)) (Finsupp.single a 1),
                  Finsupp.single a ((r + 1 : ℕ) : ZMod 3), 0⟩ := by
              apply G_ext
              · rw [G_mul_z, shift_zero]
              · rw [G_mul_f, shift_zero, ← Finsupp.single_add]; simp
              · rw [G_mul_k]; simp
            rw [← hmul]
            exact Subgroup.mul_mem K hz1 (hEk a)
        simpa [ZMod.natCast_zmod_val] using hgen c.val
      rcases hpow with ⟨z1, hz1⟩
      refine ⟨z1 + z' + beta (Finsupp.single a c) f', ?_⟩
      have hmul : (⟨z1, Finsupp.single a c, 0⟩ : G) * ⟨z', f', 0⟩ =
          ⟨z1 + z' + beta (Finsupp.single a c) f', Finsupp.single a c + f', 0⟩ := by
        apply G_ext
        · rw [G_mul_z, shift_zero]
        · rw [G_mul_f, shift_zero]
        · rw [G_mul_k]; simp
      rw [← hmul]
      exact Subgroup.mul_mem K hz1 hz'
  rw [eq_top_iff]
  intro x _
  rcases hFall x.f with ⟨z', hz'⟩
  have hx : x = (⟨x.z - z', 0, 0⟩ : G) * ⟨z', x.f, 0⟩ * ⟨0, 0, x.k⟩ := by
    apply G_ext
    · rw [G_mul_z, G_mul_z, G_mul_f, G_mul_k]
      simp [shift_zero, shift_zero_fun, beta_zero_left, beta_zero_right]
    · rw [G_mul_f, G_mul_f, G_mul_k]
      simp [shift_zero, shift_zero_fun]
    · rw [G_mul_k, G_mul_k]; simp
  rw [hx]
  have hKeq : Subgroup.closure (({genA, genT} : Finset G) : Set G) = K := by simp [K]
  rw [hKeq]
  exact Subgroup.mul_mem K (Subgroup.mul_mem K (hZall (x.z - z')) hz') (hTk x.k)

-- Property 4: ¬ IsVirtuallyCyclic G
private lemma G_not_virtually_cyclic : ¬ IsVirtuallyCyclic G := by
  rintro ⟨H, hfin, hcyc⟩
  have : H.FiniteIndex := hfin
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  by_cases hgk : g.1.k = 0
  · -- Then every element of H has order dividing 3, so H is finite (≤ 3 elements), hence G is finite!
    have hH_fin : Finite H := by
      have hsurj : Function.Surjective (fun r : Fin 3 => g ^ r.val) := by
        intro h
        obtain ⟨n, hn⟩ := hg h
        dsimp only at hn
        refine ⟨⟨(n % 3).toNat, by omega⟩, ?_⟩
        rw [← hn]
        have h3 : g ^ (3 : ℤ) = 1 := by
          apply Subtype.ext
          simpa using G_pow3_of_k_zero hgk
        have hdiv : n = 3 * (n / 3) + n % 3 := (Int.mul_ediv_add_emod n 3).symm
        conv_rhs => rw [hdiv, zpow_add, zpow_mul, h3, one_zpow, one_mul]
        have hnn : 0 ≤ n % 3 := Int.emod_nonneg n (by norm_num)
        dsimp only
        rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
      exact Finite.of_surjective _ hsurj
    have hG_fin : Finite G := by
      have := hH_fin
      exact Finite.of_equiv ((G ⧸ H) × H) Subgroup.groupEquivQuotientProdSubgroup.symm
    exact @not_finite G G_infinite hG_fin
  · -- Then H ∩ ker(π) = {1}, so k ↦ QuotientGroup.mk ⟨0, single k 1, 0⟩ is injective ℤ → G ⧸ H!
    let e : ℤ → G := fun k => ⟨0, Finsupp.single k 1, 0⟩
    have hinj : Function.Injective (fun k : ℤ => (QuotientGroup.mk (e k) : G ⧸ H)) := by
      intro i j hij
      have hmem : (e i)⁻¹ * e j ∈ H := QuotientGroup.eq.mp hij
      obtain ⟨n, hn⟩ := hg ⟨(e i)⁻¹ * e j, hmem⟩
      dsimp only at hn
      have hk0 : ((e i)⁻¹ * e j).k = 0 := by
        rw [G_mul_k, G_inv_k]; simp [e]
      have hkn : ((g ^ n : H) : G).k = n * g.1.k := by
        rw [Subgroup.coe_zpow, G_k_zpow]
      rw [hn] at hkn
      have hn0 : n = 0 := by
        have : n * g.1.k = 0 := hkn.symm.trans hk0
        exact (mul_eq_zero.mp this).resolve_right hgk
      rw [hn0, zpow_zero] at hn
      have heq : (e i)⁻¹ * e j = 1 := congrArg Subtype.val hn.symm
      have heij : e i = e j := inv_mul_eq_one.mp heq
      have hfij : Finsupp.single i (1 : ZMod 3) = Finsupp.single j 1 := congrArg G.f heij
      have hval := congrArg (fun u : ℤ →₀ ZMod 3 => u i) hfij
      simp only [Finsupp.single_eq_same, Finsupp.single_apply] at hval
      by_contra hne
      rw [if_neg (Ne.symm hne)] at hval
      exact one_ne_zero hval
    have : Finite ℤ := Finite.of_injective _ hinj
    exact not_finite ℤ

-- Property 5: No injective homomorphism RatSemidirect m n hm hn →* G
private lemma G_no_ratSemidirect (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0)
    (φ : RatSemidirect m n hm hn →* G) (hinj : Function.Injective φ) : False := by
  let g1 : RatSemidirect m n hm hn := ⟨1, ⟨1, 0, by simp⟩, 0⟩
  let g2 : RatSemidirect m n hm hn := ⟨0, ⟨0, 0, by simp⟩, 1⟩
  let k1 : ℤ := (φ g1).k
  let k2 : ℤ := (φ g2).k
  have hk1_ne : k1 ≠ 0 := by
    intro hk1
    have h3 : φ (g1 ^ 3) = 1 := by rw [map_pow]; exact G_pow3_of_k_zero hk1
    have hg1_3 : g1 ^ 3 = 1 := hinj (h3.trans (map_one φ).symm)
    have hcoeff : (g1 ^ 3).coeff = 3 := by
      have h1 : g1 ^ 3 = g1 * g1 * g1 := by simp only [pow_succ, pow_zero, one_mul]
      rw [h1]
      change (1 + ((m : ℚ) / (n : ℚ)) ^ (0 : ℤ) * 1) + ((m : ℚ) / (n : ℚ)) ^ ((0 : ℤ) + 0) * 1 = 3
      norm_num
    have h1c : (1 : RatSemidirect m n hm hn).coeff = 0 := rfl
    rw [hg1_3, h1c] at hcoeff
    norm_num at hcoeff
  let w : RatSemidirect m n hm hn := g1 ^ k2 * g2 ^ (-k1)
  have hw_k : (φ w).k = 0 := by
    dsimp only [w]
    rw [map_mul, map_zpow, map_zpow, G_mul_k, G_k_zpow, G_k_zpow]
    dsimp only [k1, k2]; ring
  have hw3 : φ (w ^ 3) = 1 := by rw [map_pow]; exact G_pow3_of_k_zero hw_k
  have hw3_eq : w ^ 3 = 1 := hinj (hw3.trans (map_one φ).symm)
  -- Compute w.exp = -k1, so (w ^ 3).exp = -3 * k1 ≠ 0
  have hexp_mul : ∀ x y : RatSemidirect m n hm hn, (x * y).exp = x.exp + y.exp := fun _ _ => rfl
  have hexp_inv : ∀ x : RatSemidirect m n hm hn, (x⁻¹).exp = -x.exp := fun _ => rfl
  have hexp_pow : ∀ (x : RatSemidirect m n hm hn) (r : ℕ), (x ^ r).exp = (r : ℤ) * x.exp := by
    intro x r; induction r with
    | zero => change (0 : ℤ) = 0 * x.exp; simp
    | succ r ih => rw [pow_succ, hexp_mul, ih]; push_cast; ring
  have hexp_zpow : ∀ (x : RatSemidirect m n hm hn) (r : ℤ), (x ^ r).exp = r * x.exp := by
    intro x r; cases r with
    | ofNat r => simpa using hexp_pow x r
    | negSucc r => rw [zpow_negSucc, hexp_inv, hexp_pow, Int.negSucc_eq]; push_cast; ring
  have hw_exp : w.exp = -k1 := by
    dsimp only [w]
    rw [hexp_mul, hexp_zpow, hexp_zpow]
    change k2 * 0 + -k1 * 1 = -k1; ring
  have hw3_exp : (w ^ 3).exp = 3 * (-k1) := by
    simpa [hw_exp] using hexp_pow w 3
  have h1e : (1 : RatSemidirect m n hm hn).exp = 0 := rfl
  rw [hw3_eq, h1e] at hw3_exp
  omega

-- Property 6: No injective homomorphism Lamplighter p →* G for any prime p
private lemma G_no_lamplighter (p : ℕ) (hp : Nat.Prime p)
    (φ : Lamplighter p →* G) (hinj : Function.Injective φ) : False := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp1 : 1 < p := hp.one_lt
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
  let x : Lamplighter p := ⟨Finsupp.single 0 1, 0⟩
  let s : Lamplighter p := ⟨0, 1⟩
  have hpos_mul : ∀ a b : Lamplighter p, (a * b).pos = a.pos + b.pos := fun _ _ => rfl
  have hpos_inv : ∀ a : Lamplighter p, (a⁻¹).pos = -a.pos := fun _ => rfl
  have hpos_pow : ∀ (a : Lamplighter p) (r : ℕ), (a ^ r).pos = (r : ℤ) * a.pos := by
    intro a r; induction r with
    | zero => change (0 : ℤ) = 0 * a.pos; simp
    | succ r ih => rw [pow_succ, hpos_mul, ih]; push_cast; ring
  have hpos_zpow : ∀ (a : Lamplighter p) (r : ℤ), (a ^ r).pos = r * a.pos := by
    intro a r; cases r with
    | ofNat r => simpa using hpos_pow a r
    | negSucc r => rw [zpow_negSucc, hpos_inv, hpos_pow, Int.negSucc_eq]; push_cast; ring
  -- x ^ p = 1 in Lamplighter p
  have hx_pow_p : x ^ p = 1 := by
    have hpow : ∀ r : ℕ, x ^ r = ⟨Finsupp.single 0 (r : ZMod p), 0⟩ := by
      intro r; induction r with
      | zero =>
        rw [pow_zero]
        have h1 : (1 : Lamplighter p) = ⟨0, 0⟩ := rfl
        rw [h1]; simp
      | succ r ih =>
        rw [pow_succ, ih]
        show Lamplighter.mk (Finsupp.single 0 (r : ZMod p) +
            (Finsupp.single 0 (1 : ZMod p)).equivMapDomain (Equiv.addRight 0)) (0 + 0) =
          ⟨Finsupp.single 0 ((r + 1 : ℕ) : ZMod p), 0⟩
        congr 1
        · ext i
          simp only [Finsupp.add_apply, Finsupp.equivMapDomain_apply, Finsupp.single_apply, Nat.cast_add, Nat.cast_one]
          have h0 : (Equiv.addRight (0 : ℤ)).symm i = i := by show i + -0 = i; omega
          rw [h0]
          split_ifs <;> simp
    rw [hpow p, ZMod.natCast_self, Finsupp.single_zero]; rfl
  -- Therefore (φ x).k = 0
  have hxk : (φ x).k = 0 := by
    have h1 : (φ (x ^ p)).k = 0 := by rw [hx_pow_p, map_one]; rfl
    rw [map_pow, G_k_pow] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast hp.ne_zero)
  -- And d := (φ s).k ≠ 0 (since s ^ 3 ≠ 1)
  let d : ℤ := (φ s).k
  have hd_ne : d ≠ 0 := by
    intro hd0
    have h3 : φ (s ^ 3) = 1 := by rw [map_pow]; exact G_pow3_of_k_zero hd0
    have hs3 : s ^ 3 = 1 := hinj (h3.trans (map_one φ).symm)
    have hpos3 : (s ^ 3).pos = 3 := by simpa [s] using hpos_pow s 3
    have h1p : (1 : Lamplighter p).pos = 0 := rfl
    rw [hs3, h1p] at hpos3
    omega
  -- Also (φ x).f ≠ 0 (if (φ x).f = 0, then φ x is central, so s * x * s⁻¹ = x, contradiction!)
  have hxf_ne : (φ x).f ≠ 0 := by
    intro hxf0
    have hcomm : φ s * φ x = φ x * φ s := G_central_of_f_zero_k_zero hxf0 hxk (φ s)
    have hcomm_L : s * x = x * s := hinj (by rw [map_mul, map_mul, hcomm])
    have hlamps := congrArg (fun u : Lamplighter p => u.lamps 1) hcomm_L
    change ((0 : ℤ →₀ ZMod p) + (Finsupp.single (0 : ℤ) (1 : ZMod p)).equivMapDomain (Equiv.addRight (1 : ℤ))) (1 : ℤ) =
      (Finsupp.single (0 : ℤ) (1 : ZMod p) + (0 : ℤ →₀ ZMod p).equivMapDomain (Equiv.addRight (0 : ℤ))) (1 : ℤ) at hlamps
    simp only [Finsupp.add_apply, Finsupp.zero_apply, zero_add, add_zero, Finsupp.equivMapDomain_apply] at hlamps
    have h1 : (Equiv.addRight (1 : ℤ)).symm (1 : ℤ) = 0 := by show (1 : ℤ) + -1 = 0; omega
    rw [h1, Finsupp.single_eq_same] at hlamps
    simp at hlamps
  -- Pick min and max of (φ x).f.support
  set f0 : ℤ →₀ ZMod 3 := (φ x).f
  have hsup_ne : f0.support.Nonempty := Finsupp.support_nonempty_iff.mpr hxf_ne
  let a : ℤ := f0.support.min' hsup_ne
  let b : ℤ := f0.support.max' hsup_ne
  have ha_mem : a ∈ f0.support := Finset.min'_mem _ hsup_ne
  have hb_mem : b ∈ f0.support := Finset.max'_mem _ hsup_ne
  have ha_le : ∀ i ∈ f0.support, a ≤ i := fun i hi => Finset.min'_le _ i hi
  have hle_b : ∀ i ∈ f0.support, i ≤ b := fun i hi => Finset.le_max' _ i hi
  have hab : a ≤ b := ha_le b hb_mem
  -- Choose n : ℤ so that M := n * d > b - a
  let n : ℤ := if 0 < d then b - a + 1 else -(b - a + 1)
  let M : ℤ := n * d
  have hM_gt : b - a < M := by
    dsimp only [M, n]
    split_ifs with hdpos
    · have : 1 ≤ d := by omega
      nlinarith
    · have : d ≤ -1 := by omega
      nlinarith
  -- In Lamplighter p, x commutes with s ^ n * x * s ^ (-n)!
  have hL_comm : x * (s ^ n * x * (s ^ n)⁻¹) = (s ^ n * x * (s ^ n)⁻¹) * x := by
    have hsn_pos : (s ^ n).pos = n := by simpa [s] using hpos_zpow s n
    have hsn_lamps : (s ^ n).lamps = 0 := by
      have hnat : ∀ r : ℕ, (s ^ r).lamps = 0 := by
        intro r; induction r with
        | zero => rfl
        | succ r ih =>
          rw [pow_succ]
          show (s ^ r).lamps + (0 : ℤ →₀ ZMod p).equivMapDomain (Equiv.addRight (s ^ r).pos) = 0
          rw [ih]; simp
      cases n with
      | ofNat r => exact hnat r
      | negSucc r =>
        rw [zpow_negSucc]
        show -((s ^ (r + 1)).lamps.equivMapDomain (Equiv.addRight (-(s ^ (r + 1)).pos))) = 0
        rw [hnat (r + 1)]; simp
    have hconj_pos : (s ^ n * x * (s ^ n)⁻¹).pos = 0 := by
      rw [hpos_mul, hpos_mul, hpos_inv, hsn_pos]; change n + 0 + -n = 0; omega
    -- Any two elements of Lamplighter p with pos = 0 commute!
    have hcomm0 : ∀ u v : Lamplighter p, u.pos = 0 → v.pos = 0 → u * v = v * u := by
      intro u v hu hv
      cases u with | mk ul up =>
      cases v with | mk vl vp =>
      dsimp only at hu hv; subst hu; subst hv
      show Lamplighter.mk (ul + vl.equivMapDomain (Equiv.addRight 0)) (0 + 0) =
        Lamplighter.mk (vl + ul.equivMapDomain (Equiv.addRight 0)) (0 + 0)
      congr 1
      ext i
      simp only [Finsupp.add_apply, Finsupp.equivMapDomain_apply]
      have h0 : (Equiv.addRight (0 : ℤ)).symm i = i := by show i + -0 = i; omega
      rw [h0, add_comm]
    exact hcomm0 x (s ^ n * x * (s ^ n)⁻¹) rfl hconj_pos
  -- Map to G: φ x commutes with y := (φ s)^n * φ x * ((φ s)^n)⁻¹
  let y : G := φ (s ^ n * x * (s ^ n)⁻¹)
  have hG_comm : φ x * y = y * φ x := by
    rw [← map_mul, ← map_mul, hL_comm]
  have hy_eq : y = (φ s ^ n) * φ x * (φ s ^ n)⁻¹ := by
    dsimp only [y]; rw [map_mul, map_mul, map_inv, map_zpow]
  have hyk : y.k = 0 := by rw [hy_eq]; exact G_conj_k hxk
  have hyf : y.f = shift M f0 := by
    rw [hy_eq, G_conj_f hxk, G_k_zpow]
  -- From φ x * y = y * φ x with k = 0, we get beta f0 (shift M f0) = beta (shift M f0) f0
  have hbeta_eq : beta f0 (shift M f0) = beta (shift M f0) f0 := by
    have hz := congrArg G.z hG_comm
    rw [G_mul_z, G_mul_z, hxk, hyk, shift_zero, shift_zero, hyf] at hz
    have hadd : (φ x).z + y.z + beta f0 (shift M f0) = (φ x).z + y.z + beta (shift M f0) f0 := by
      calc (φ x).z + y.z + beta f0 (shift M f0)
          = y.z + (φ x).z + beta (shift M f0) f0 := hz
        _ = (φ x).z + y.z + beta (shift M f0) f0 := by abel
    exact add_left_cancel hadd
  -- Evaluate at m0 := (M + b - a - 1).toNat
  let m0 : ℕ := (M + b - a - 1).toNat
  have hm0_val : (m0 : ℤ) + 1 = M + b - a := by dsimp only [m0]; omega
  have hlhs : beta f0 (shift M f0) m0 = f0 a * f0 b := by
    rw [beta_apply, Finset.sum_eq_single a]
    · rw [shift_apply]
      have : a + (m0 : ℤ) + 1 - M = b := by omega
      rw [this]
    · intro i hi hia
      rw [shift_apply]
      have hgt : b < i + (m0 : ℤ) + 1 - M := by
        have := ha_le i hi; omega
      have hnot : i + (m0 : ℤ) + 1 - M ∉ f0.support := fun hm => by
        have := hle_b _ hm; omega
      rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]
    · intro h; exact False.elim (h ha_mem)
  have hrhs : beta (shift M f0) f0 m0 = 0 := by
    rw [beta_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finsupp.mem_support_iff, shift_apply] at hi
    have hmem : i - M ∈ f0.support := Finsupp.mem_support_iff.mpr hi
    have hge : a ≤ i - M := ha_le _ hmem
    have hgt : b < i + (m0 : ℤ) + 1 := by omega
    have hnot : i + (m0 : ℤ) + 1 ∉ f0.support := fun hm => by
      have := hle_b _ hm; omega
    rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]
  have hprod0 : f0 a * f0 b = 0 := by
    rw [← hlhs, hbeta_eq, hrhs]
  have ha_nz : f0 a ≠ 0 := Finsupp.mem_support_iff.mp ha_mem
  have hb_nz : f0 b ≠ 0 := Finsupp.mem_support_iff.mp hb_mem
  exact mul_ne_zero ha_nz hb_nz hprod0

end OMA.S_mo_375451.Proof

theorem OMA.solution : type_of% @OMA.S_mo_375451.main := by
  intro hall
  rcases hall OMA.S_mo_375451.Proof.G OMA.S_mo_375451.Proof.G_infinite
      OMA.S_mo_375451.Proof.G_solvable OMA.S_mo_375451.Proof.G_fg
      OMA.S_mo_375451.Proof.G_not_virtually_cyclic with
    ⟨m, n, hm, hn, φ, hinj⟩ | ⟨p, hp, φ, hinj⟩
  · exact OMA.S_mo_375451.Proof.G_no_ratSemidirect m n hm hn φ hinj
  · exact OMA.S_mo_375451.Proof.G_no_lamplighter p hp φ hinj
