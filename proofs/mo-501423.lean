import OMAStatements.S_mo_501423
import Mathlib

namespace OMA.S_mo_501423

section Proof

open scoped RealInnerProductSpace

private noncomputable def mkP3 (x y z : ℝ) : P3 :=
  WithLp.toLp 2 ![x, y, z]

private noncomputable def ofInt (v : Fin 3 → ℤ) : P3 :=
  WithLp.toLp 2 (fun i => (v i : ℝ))

private lemma ofInt_add (u v : Fin 3 → ℤ) : ofInt (u + v) = ofInt u + ofInt v := by
  ext i; simp [ofInt]

private lemma ofInt_sub (u v : Fin 3 → ℤ) : ofInt (u - v) = ofInt u - ofInt v := by
  ext i; simp [ofInt]

private lemma ofInt_smul (c : ℤ) (v : Fin 3 → ℤ) :
    ofInt (fun i => c * v i) = (c : ℝ) • ofInt v := by
  ext i; simp [ofInt]

private lemma sum_ofInt {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → Fin 3 → ℤ) :
    ∑ x ∈ s, ofInt (g x) = ofInt (fun i => ∑ x ∈ s, g x i) := by
  induction s using Finset.induction_on with
  | empty => ext i; simp [ofInt]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← ofInt_add]
    congr 1; funext i; rw [Pi.add_apply, Finset.sum_insert ha]

private lemma ofInt_injective : Function.Injective ofInt := by
  intro u v h
  funext i
  have hi := congrArg (fun p : P3 => p i) h
  simp only [ofInt, PiLp.toLp_apply] at hi
  exact_mod_cast hi

private lemma norm_sq_eq (x : P3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma dist_sq_eq (x y : P3) : dist x y ^ 2 = ‖x - y‖ ^ 2 := by
  rw [dist_eq_norm]

private lemma inner_of_dist_sq {a b c : P3} {r2 : ℝ}
    (hab : dist a c ^ 2 = r2) (hbc : dist b c ^ 2 = r2) (hba : dist a b ^ 2 = r2) :
    ⟪a - c, b - c⟫ = r2 / 2 := by
  have h1 : ‖a - c‖ ^ 2 = r2 := by rwa [← dist_sq_eq]
  have h2 : ‖b - c‖ ^ 2 = r2 := by rwa [← dist_sq_eq]
  have h3 : ‖(a - c) - (b - c)‖ ^ 2 = r2 := by
    rw [sub_sub_sub_cancel_right, ← dist_sq_eq]; exact hba
  have hexp := norm_sub_sq_real (a - c) (b - c)
  linarith

private lemma norm_sq_lincomb {e1 e2 e3 : P3} {r2 : ℝ}
    (h1 : ‖e1‖ ^ 2 = r2) (h2 : ‖e2‖ ^ 2 = r2) (h3 : ‖e3‖ ^ 2 = r2)
    (h12 : ⟪e1, e2⟫ = r2 / 2) (h13 : ⟪e1, e3⟫ = r2 / 2) (h23 : ⟪e2, e3⟫ = r2 / 2)
    (a b c : ℝ) :
    ‖a • e1 + b • e2 + c • e3‖ ^ 2 =
      r2 * (a ^ 2 + b ^ 2 + c ^ 2 + a * b + a * c + b * c) := by
  rw [← real_inner_self_eq_norm_sq]
  have h21 : ⟪e2, e1⟫ = r2 / 2 := by rw [real_inner_comm]; exact h12
  have h31 : ⟪e3, e1⟫ = r2 / 2 := by rw [real_inner_comm]; exact h13
  have h32 : ⟪e3, e2⟫ = r2 / 2 := by rw [real_inner_comm]; exact h23
  have h11 : ⟪e1, e1⟫ = r2 := by rw [real_inner_self_eq_norm_sq]; exact h1
  have h22 : ⟪e2, e2⟫ = r2 := by rw [real_inner_self_eq_norm_sq]; exact h2
  have h33 : ⟪e3, e3⟫ = r2 := by rw [real_inner_self_eq_norm_sq]; exact h3
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, h11, h22, h33, h12, h13, h23, h21, h31, h32]
  ring

private def IsStdTet (T : Finset P3) : Prop :=
  T.card = 4 ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → dist x y ^ 2 = 2

private def StdStack (S₁ S₂ : Finset P3) : Prop :=
  IsStdTet S₁ ∧ IsStdTet S₂ ∧ (S₁ ∩ S₂).card = 3

private noncomputable def u0 : P3 := mkP3 0 0 0
private noncomputable def u1 : P3 := mkP3 0 1 1
private noncomputable def u2 : P3 := mkP3 1 0 1
private noncomputable def u3 : P3 := mkP3 1 1 0

private noncomputable def Tstd : Finset P3 := {u0, u1, u2, u3}

private lemma Tstd_card : Tstd.card = 4 := by
  have h01 : u0 ≠ u1 := fun h => by have := congrArg (fun p : P3 => p 1) h; norm_num [u0, u1, mkP3] at this
  have h02 : u0 ≠ u2 := fun h => by have := congrArg (fun p : P3 => p 0) h; norm_num [u0, u2, mkP3] at this
  have h03 : u0 ≠ u3 := fun h => by have := congrArg (fun p : P3 => p 0) h; norm_num [u0, u3, mkP3] at this
  have h12 : u1 ≠ u2 := fun h => by have := congrArg (fun p : P3 => p 0) h; norm_num [u1, u2, mkP3] at this
  have h13 : u1 ≠ u3 := fun h => by have := congrArg (fun p : P3 => p 0) h; norm_num [u1, u3, mkP3] at this
  have h23 : u2 ≠ u3 := fun h => by have := congrArg (fun p : P3 => p 1) h; norm_num [u2, u3, mkP3] at this
  unfold Tstd
  rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
    Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

private lemma Tstd_sum : ∑ v ∈ Tstd, v = mkP3 2 2 2 := by
  have h01 : u0 ≠ u1 := fun h => by have := congrArg (fun p : P3 => p 1) h; norm_num [u0, u1, mkP3] at this
  have h02 : u0 ≠ u2 := fun h => by have := congrArg (fun p : P3 => p 0) h; norm_num [u0, u2, mkP3] at this
  have h03 : u0 ≠ u3 := fun h => by have := congrArg (fun p : P3 => p 0) h; norm_num [u0, u3, mkP3] at this
  have h12 : u1 ≠ u2 := fun h => by have := congrArg (fun p : P3 => p 0) h; norm_num [u1, u2, mkP3] at this
  have h13 : u1 ≠ u3 := fun h => by have := congrArg (fun p : P3 => p 0) h; norm_num [u1, u3, mkP3] at this
  have h23 : u2 ≠ u3 := fun h => by have := congrArg (fun p : P3 => p 1) h; norm_num [u2, u3, mkP3] at this
  unfold Tstd
  rw [Finset.sum_insert (by simp [h01, h02, h03]),
    Finset.sum_insert (by simp [h12, h13]),
    Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
  ext i; fin_cases i <;> simp [u0, u1, u2, u3, mkP3] <;> norm_num

private lemma exists_similarity_to_Tstd {S : Finset P3} (hS : IsUnitRegTet S) :
    ∃ (e : P3 ≃ₗ[ℝ] P3) (v0 : P3),
      (∀ x y : P3, dist (e.symm (x - v0)) (e.symm (y - v0)) ^ 2 = 2 * dist x y ^ 2) ∧
      S.image (fun x => e.symm (x - v0)) = Tstd := by
  obtain ⟨v0, v1, v2, v3, h01, h02, h03, h12, h13, h23, hSeq⟩ := Finset.card_eq_four.mp hS.1
  have hv0 : v0 ∈ S := by rw [hSeq]; simp
  have hv1 : v1 ∈ S := by rw [hSeq]; simp
  have hv2 : v2 ∈ S := by rw [hSeq]; simp
  have hv3 : v3 ∈ S := by rw [hSeq]; simp
  let e1 : P3 := v1 - v0
  let e2 : P3 := v2 - v0
  let e3 : P3 := v3 - v0
  have he1 : ‖e1‖ ^ 2 = 1 := by rw [← dist_sq_eq, hS.2 v1 hv1 v0 hv0 h01.symm]; norm_num
  have he2 : ‖e2‖ ^ 2 = 1 := by rw [← dist_sq_eq, hS.2 v2 hv2 v0 hv0 h02.symm]; norm_num
  have he3 : ‖e3‖ ^ 2 = 1 := by rw [← dist_sq_eq, hS.2 v3 hv3 v0 hv0 h03.symm]; norm_num
  have h12' : ⟪e1, e2⟫ = 1 / 2 :=
    inner_of_dist_sq (by rw [hS.2 v1 hv1 v0 hv0 h01.symm]; norm_num)
      (by rw [hS.2 v2 hv2 v0 hv0 h02.symm]; norm_num)
      (by rw [hS.2 v1 hv1 v2 hv2 h12]; norm_num)
  have h13' : ⟪e1, e3⟫ = 1 / 2 :=
    inner_of_dist_sq (by rw [hS.2 v1 hv1 v0 hv0 h01.symm]; norm_num)
      (by rw [hS.2 v3 hv3 v0 hv0 h03.symm]; norm_num)
      (by rw [hS.2 v1 hv1 v3 hv3 h13]; norm_num)
  have h23' : ⟪e2, e3⟫ = 1 / 2 :=
    inner_of_dist_sq (by rw [hS.2 v2 hv2 v0 hv0 h02.symm]; norm_num)
      (by rw [hS.2 v3 hv3 v0 hv0 h03.symm]; norm_num)
      (by rw [hS.2 v2 hv2 v3 hv3 h23]; norm_num)
  let M : P3 →ₗ[ℝ] P3 :=
    { toFun := fun x =>
        ((-x 0 + x 1 + x 2) / 2) • e1 + ((x 0 - x 1 + x 2) / 2) • e2 + ((x 0 + x 1 - x 2) / 2) • e3
      map_add' := fun x y => by
        simp only [PiLp.add_apply]
        have hA : (-(x 0 + y 0) + (x 1 + y 1) + (x 2 + y 2)) / 2 =
            (-x 0 + x 1 + x 2) / 2 + (-y 0 + y 1 + y 2) / 2 := by ring
        have hB : (x 0 + y 0 - (x 1 + y 1) + (x 2 + y 2)) / 2 =
            (x 0 - x 1 + x 2) / 2 + (y 0 - y 1 + y 2) / 2 := by ring
        have hC : (x 0 + y 0 + (x 1 + y 1) - (x 2 + y 2)) / 2 =
            (x 0 + x 1 - x 2) / 2 + (y 0 + y 1 - y 2) / 2 := by ring
        rw [hA, hB, hC, add_smul, add_smul, add_smul]
        abel
      map_smul' := fun r x => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
        congr 1; congr 1
        · congr 1; ring
        · congr 1; ring
        · congr 1; ring }
  have hM_norm : ∀ x : P3, ‖M x‖ ^ 2 = ‖x‖ ^ 2 / 2 := by
    intro x
    change ‖((-x 0 + x 1 + x 2) / 2) • e1 + ((x 0 - x 1 + x 2) / 2) • e2 +
      ((x 0 + x 1 - x 2) / 2) • e3‖ ^ 2 = ‖x‖ ^ 2 / 2
    rw [norm_sq_lincomb he1 he2 he3 h12' h13' h23', norm_sq_eq]
    ring
  have hM_inj : Function.Injective M := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hnx : ‖x‖ ^ 2 = 0 := by
      have := hM_norm x
      rw [hx, norm_zero, zero_pow (by norm_num)] at this
      linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnx)
  have hM_bij : Function.Bijective M :=
    ⟨hM_inj, LinearMap.injective_iff_surjective.mp hM_inj⟩
  let e : P3 ≃ₗ[ℝ] P3 := LinearEquiv.ofBijective M hM_bij
  refine ⟨e, v0, ?_, ?_⟩
  · intro x y
    have hsub : e.symm (x - v0) - e.symm (y - v0) = e.symm (x - y) := by
      rw [← map_sub, sub_sub_sub_cancel_right]
    rw [dist_sq_eq, dist_sq_eq, hsub]
    have hnorm := hM_norm (e.symm (x - y))
    change ‖e (e.symm (x - y))‖ ^ 2 = ‖e.symm (x - y)‖ ^ 2 / 2 at hnorm
    rw [e.apply_symm_apply] at hnorm
    linarith
  · have hMu0 : e u0 = 0 := by
      change ((-u0 0 + u0 1 + u0 2) / 2) • e1 + ((u0 0 - u0 1 + u0 2) / 2) • e2 +
        ((u0 0 + u0 1 - u0 2) / 2) • e3 = 0
      have h0 : u0 0 = 0 := rfl; have h1 : u0 1 = 0 := rfl; have h2 : u0 2 = 0 := rfl
      rw [h0, h1, h2]; norm_num
    have hMu1 : e u1 = e1 := by
      change ((-u1 0 + u1 1 + u1 2) / 2) • e1 + ((u1 0 - u1 1 + u1 2) / 2) • e2 +
        ((u1 0 + u1 1 - u1 2) / 2) • e3 = e1
      have h0 : u1 0 = 0 := rfl; have h1 : u1 1 = 1 := rfl; have h2 : u1 2 = 1 := rfl
      rw [h0, h1, h2]; norm_num
    have hMu2 : e u2 = e2 := by
      change ((-u2 0 + u2 1 + u2 2) / 2) • e1 + ((u2 0 - u2 1 + u2 2) / 2) • e2 +
        ((u2 0 + u2 1 - u2 2) / 2) • e3 = e2
      have h0 : u2 0 = 1 := rfl; have h1 : u2 1 = 0 := rfl; have h2 : u2 2 = 1 := rfl
      rw [h0, h1, h2]; norm_num
    have hMu3 : e u3 = e3 := by
      change ((-u3 0 + u3 1 + u3 2) / 2) • e1 + ((u3 0 - u3 1 + u3 2) / 2) • e2 +
        ((u3 0 + u3 1 - u3 2) / 2) • e3 = e3
      have h0 : u3 0 = 1 := rfl; have h1 : u3 1 = 1 := rfl; have h2 : u3 2 = 0 := rfl
      rw [h0, h1, h2]; norm_num
    have h0 : e.symm (v0 - v0) = u0 := by rw [sub_self, ← hMu0, e.symm_apply_apply]
    have h1 : e.symm (v1 - v0) = u1 := by change e.symm e1 = u1; rw [← hMu1, e.symm_apply_apply]
    have h2 : e.symm (v2 - v0) = u2 := by change e.symm e2 = u2; rw [← hMu2, e.symm_apply_apply]
    have h3 : e.symm (v3 - v0) = u3 := by change e.symm e3 = u3; rw [← hMu3, e.symm_apply_apply]
    rw [hSeq]
    simp only [Finset.image_insert, Finset.image_singleton, h0, h1, h2, h3]
    rfl

private lemma card_sdiff_eq_one {α : Type*} [DecidableEq α] {A B : Finset α}
    (hA : A.card = 4) (hAB : (A ∩ B).card = 3) :
    ∃ a, A \ B = {a} ∧ a ∈ A ∧ a ∉ B ∧ A = insert a (A ∩ B) := by
  have hcard : (A \ B).card = 1 := by
    have := Finset.card_sdiff_add_card_inter A B
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  have ha_mem : a ∈ A \ B := by rw [ha]; simp
  rw [Finset.mem_sdiff] at ha_mem
  refine ⟨a, ha, ha_mem.1, ha_mem.2, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_inter]
  constructor
  · intro hx
    by_cases hxB : x ∈ B
    · exact Or.inr ⟨hx, hxB⟩
    · have hxs : x ∈ A \ B := Finset.mem_sdiff.mpr ⟨hx, hxB⟩
      rw [ha, Finset.mem_singleton] at hxs
      exact Or.inl hxs
  · rintro (rfl | ⟨hxA, _⟩)
    · exact ha_mem.1
    · exact hxA

private lemma stdStack_reflection {S₁ S₂ : Finset P3} (h : StdStack S₁ S₂)
    {a a' : P3} (ha : S₁ \ S₂ = {a}) (ha' : S₂ \ S₁ = {a'}) :
    (3 : ℝ) • a' = (2 : ℝ) • (∑ v ∈ S₁ ∩ S₂, v) - (3 : ℝ) • a := by
  have ha_mem : a ∈ S₁ ∧ a ∉ S₂ := by
    have : a ∈ S₁ \ S₂ := by rw [ha]; simp
    exact Finset.mem_sdiff.mp this
  have ha'_mem : a' ∈ S₂ ∧ a' ∉ S₁ := by
    have : a' ∈ S₂ \ S₁ := by rw [ha']; simp
    exact Finset.mem_sdiff.mp this
  have ha_ne : a' ≠ a := fun heq => ha'_mem.2 (heq ▸ ha_mem.1)
  obtain ⟨b, c, d, hbc, hbd, hcd, hinter⟩ := Finset.card_eq_three.mp h.2.2
  have hb1 : b ∈ S₁ := (Finset.mem_inter.mp (by rw [hinter]; simp)).1
  have hc1 : c ∈ S₁ := (Finset.mem_inter.mp (by rw [hinter]; simp)).1
  have hd1 : d ∈ S₁ := (Finset.mem_inter.mp (by rw [hinter]; simp)).1
  have hb2 : b ∈ S₂ := (Finset.mem_inter.mp (by rw [hinter]; simp)).2
  have hc2 : c ∈ S₂ := (Finset.mem_inter.mp (by rw [hinter]; simp)).2
  have hd2 : d ∈ S₂ := (Finset.mem_inter.mp (by rw [hinter]; simp)).2
  have hab : a ≠ b := fun heq => ha_mem.2 (heq ▸ hb2)
  have hac : a ≠ c := fun heq => ha_mem.2 (heq ▸ hc2)
  have had : a ≠ d := fun heq => ha_mem.2 (heq ▸ hd2)
  have ha'b : a' ≠ b := fun heq => ha'_mem.2 (heq ▸ hb1)
  have ha'c : a' ≠ c := fun heq => ha'_mem.2 (heq ▸ hc1)
  have ha'd : a' ≠ d := fun heq => ha'_mem.2 (heq ▸ hd1)
  let e1 : P3 := b - d
  let e2 : P3 := c - d
  let e3 : P3 := a - d
  have h1 : ‖e1‖ ^ 2 = 2 := by rw [← dist_sq_eq]; exact h.1.2 b hb1 d hd1 hbd
  have h2 : ‖e2‖ ^ 2 = 2 := by rw [← dist_sq_eq]; exact h.1.2 c hc1 d hd1 hcd
  have h3 : ‖e3‖ ^ 2 = 2 := by rw [← dist_sq_eq]; exact h.1.2 a ha_mem.1 d hd1 had
  have h12 : ⟪e1, e2⟫ = 1 := by
    have := inner_of_dist_sq (h.1.2 b hb1 d hd1 hbd) (h.1.2 c hc1 d hd1 hcd) (h.1.2 b hb1 c hc1 hbc)
    linarith
  have h13 : ⟪e1, e3⟫ = 1 := by
    have := inner_of_dist_sq (h.1.2 b hb1 d hd1 hbd) (h.1.2 a ha_mem.1 d hd1 had) (h.1.2 b hb1 a ha_mem.1 hab.symm)
    linarith
  have h23 : ⟪e2, e3⟫ = 1 := by
    have := inner_of_dist_sq (h.1.2 c hc1 d hd1 hcd) (h.1.2 a ha_mem.1 d hd1 had) (h.1.2 c hc1 a ha_mem.1 hac.symm)
    linarith
  let N : P3 →ₗ[ℝ] P3 :=
    { toFun := fun v => v 0 • e1 + v 1 • e2 + v 2 • e3
      map_add' := fun x y => by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun r x => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  have hN_inj : Function.Injective N := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hnorm : ‖N v‖ ^ 2 = 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 0 * v 1 + v 0 * v 2 + v 1 * v 2) :=
      norm_sq_lincomb h1 h2 h3 (by norm_num; exact h12) (by norm_num; exact h13) (by norm_num; exact h23)
        (v 0) (v 1) (v 2)
    rw [hv, norm_zero, zero_pow (by norm_num)] at hnorm
    have hsum : (v 0 + v 1 + v 2) ^ 2 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0 := by linarith
    have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0 + v 1 + v 2), sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0 + v 1 + v 2), sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have hv2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0 + v 1 + v 2), sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    ext i; fin_cases i <;> assumption
  have hN_surj : Function.Surjective N := LinearMap.injective_iff_surjective.mp hN_inj
  obtain ⟨v, hv⟩ := hN_surj (a' - d)
  set α := v 0
  set β := v 1
  set γ := v 2
  have ha'_eq : a' - d = α • e1 + β • e2 + γ • e3 := hv.symm
  have hdot1 : ⟪a' - d, e1⟫ = 1 := by
    have := inner_of_dist_sq (h.2.1.2 a' ha'_mem.1 d hd2 ha'd) (h.2.1.2 b hb2 d hd2 hbd)
      (h.2.1.2 a' ha'_mem.1 b hb2 ha'b)
    linarith
  have hdot2 : ⟪a' - d, e2⟫ = 1 := by
    have := inner_of_dist_sq (h.2.1.2 a' ha'_mem.1 d hd2 ha'd) (h.2.1.2 c hc2 d hd2 hcd)
      (h.2.1.2 a' ha'_mem.1 c hc2 ha'c)
    linarith
  have h11 : ⟪e1, e1⟫ = 2 := by rw [real_inner_self_eq_norm_sq]; exact h1
  have h22 : ⟪e2, e2⟫ = 2 := by rw [real_inner_self_eq_norm_sq]; exact h2
  have h21 : ⟪e2, e1⟫ = 1 := by rw [real_inner_comm]; exact h12
  have h31 : ⟪e3, e1⟫ = 1 := by rw [real_inner_comm]; exact h13
  have h32 : ⟪e3, e2⟫ = 1 := by rw [real_inner_comm]; exact h23
  have heq1 : 2 * α + β + γ = 1 := by
    rw [ha'_eq] at hdot1
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, h11, h21, h31] at hdot1
    linarith
  have heq2 : α + 2 * β + γ = 1 := by
    rw [ha'_eq] at hdot2
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, h12, h22, h32] at hdot2
    linarith
  have hnorm' : 2 * (α ^ 2 + β ^ 2 + γ ^ 2 + α * β + α * γ + β * γ) = 2 := by
    have hn := norm_sq_lincomb h1 h2 h3 (by norm_num; exact h12) (by norm_num; exact h13)
      (by norm_num; exact h23) α β γ
    rw [← ha'_eq, ← dist_sq_eq, h.2.1.2 a' ha'_mem.1 d hd2 ha'd] at hn
    exact hn.symm
  have hγ_sq : γ ^ 2 = 1 := by nlinarith
  have hγ_neg : γ = -1 := by
    rcases sq_eq_one_iff.mp hγ_sq with hγ1 | hγm1
    · exfalso
      have hα0 : α = 0 := by linarith
      have hβ0 : β = 0 := by linarith
      rw [hα0, hβ0, hγ1, zero_smul, zero_smul, one_smul, zero_add, zero_add] at ha'_eq
      have : a' = a := sub_left_injective ha'_eq
      exact ha_ne this
    · exact hγm1
  have hα : α = 2 / 3 := by linarith
  have hβ : β = 2 / 3 := by linarith
  have hsum_inter : ∑ w ∈ S₁ ∩ S₂, w = b + c + d := by
    rw [hinter, Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_insert (by simp [hcd]),
      Finset.sum_singleton]
    abel
  rw [hsum_inter]
  have hvec : a' - d = (2 / 3 : ℝ) • (b - d) + (2 / 3 : ℝ) • (c - d) + (-1 : ℝ) • (a - d) := by
    rwa [hα, hβ, hγ_neg] at ha'_eq
  have hmul3 := congrArg (fun x : P3 => (3 : ℝ) • x) hvec
  simp only [smul_add, smul_sub, smul_smul] at hmul3
  norm_num at hmul3
  have h3a' : (3 : ℝ) • a' = (2 : ℝ) • b + (2 : ℝ) • c + (2 : ℝ) • d - (3 : ℝ) • a := by
    ext i
    have hi := congrArg (fun p : P3 => p i) hmul3
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.neg_apply] at hi ⊢
    linarith
  rw [h3a', smul_add, smul_add]

private lemma exists_nonbacktracking_walk {α : Type*} {R : α → α → Prop}
    {x y : α} (hreach : Relation.ReflTransGen R x y) (hne : x ≠ y) :
    ∃ (k : ℕ) (f : ℕ → α), 1 ≤ k ∧ f 0 = x ∧ f k = y ∧
      (∀ i < k, R (f i) (f (i + 1))) ∧
      (∀ i, i + 2 ≤ k → f i ≠ f (i + 2)) := by
  have hex : ∃ n : ℕ, ∃ f : ℕ → α, f 0 = x ∧ f n = y ∧ ∀ i < n, R (f i) (f (i + 1)) := by
    clear hne
    induction hreach with
    | refl => exact ⟨0, fun _ => x, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n, f, hf0, hfn, hstep⟩ := ih
      refine ⟨n + 1, fun i => if i ≤ n then f i else c, by simp [hf0], by simp, ?_⟩
      intro i hi
      by_cases hin : i < n
      · have hi1 : i + 1 ≤ n := hin
        simp [hin.le, hi1, hstep i hin]
      · have hin_eq : i = n := by omega
        subst hin_eq
        simp [hfn, hbc]
  classical
  set k := Nat.find hex with hk_def
  obtain ⟨f, hf0, hfk, hstep⟩ := Nat.find_spec hex
  rw [← hk_def] at hfk hstep
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq] at hfk
    exact hne (hf0.symm.trans hfk)
  refine ⟨k, f, hk1, hf0, hfk, hstep, ?_⟩
  intro i hi heq
  have hlt : k - 2 < Nat.find hex := by omega
  apply Nat.find_min hex hlt
  refine ⟨fun j => if j ≤ i then f j else f (j + 2), by simp [hf0], ?_, ?_⟩
  · by_cases hki : k - 2 ≤ i
    · have hik : i = k - 2 := by omega
      have hadd : i + 2 = k := by omega
      dsimp only
      rw [if_pos hki, ← hik, heq, hadd, hfk]
    · simp only [hki, ↓reduceIte]
      have hadd : k - 2 + 2 = k := by omega
      rw [hadd, hfk]
  · intro j hj
    by_cases hji : j < i
    · have hj1 : j + 1 ≤ i := hji
      simp [hji.le, hj1, hstep j (by omega)]
    · by_cases hjeq : j = i
      · subst hjeq
        have hnot : ¬ (j + 1 ≤ j) := by omega
        simp only [le_refl, ↓reduceIte, hnot]
        rw [heq]
        exact hstep (j + 2) (by omega)
      · have hj1 : ¬ (j ≤ i) := by omega
        have hj2 : ¬ (j + 1 ≤ i) := by omega
        simp only [hj1, hj2, ↓reduceIte]
        have hadd : j + 1 + 2 = j + 2 + 1 := by omega
        rw [hadd]
        exact hstep (j + 2) (by omega)

private lemma walk_invariant {k : ℕ} {f : ℕ → Finset P3} (hk : 1 ≤ k)
    (hf0 : f 0 = Tstd)
    (hstep : ∀ i < k, StdStack (f i) (f (i + 1)))
    (hnb : ∀ i, i + 2 ≤ k → f i ≠ f (i + 2)) :
    ∃ w ∈ f k,
      f k \ f (k - 1) = {w} ∧
      (∃ v : Fin 3 → ℤ, (3 ^ k : ℝ) • w = ofInt v ∧ ∃ j : Fin 3, ¬ (3 : ℤ) ∣ v j) ∧
      (∀ u ∈ f k, u ≠ w → ∃ v : Fin 3 → ℤ, (3 ^ (k - 1) : ℝ) • u = ofInt v) := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have hst : StdStack (f 0) (f 1) := hstep 0 (by omega)
      have hst' : StdStack Tstd (f 1) := by rwa [hf0] at hst
      obtain ⟨a, ha_sdiff, ha_in, ha_not_f1, hT_eq⟩ := card_sdiff_eq_one hst'.1.1 hst'.2.2
      obtain ⟨w, hw_sdiff, hw_in, _, h1eq⟩ :=
        card_sdiff_eq_one hst'.2.1.1 (by rw [Finset.inter_comm]; exact hst'.2.2)
      have hrefl := stdStack_reflection hst' ha_sdiff hw_sdiff
      have hsum_inter : ∑ u ∈ Tstd ∩ f 1, u = mkP3 2 2 2 - a := by
        have ha_not : a ∉ Tstd ∩ f 1 := fun hm => ha_not_f1 (Finset.mem_inter.mp hm).2
        have hsum := Tstd_sum
        conv_lhs at hsum => rw [hT_eq]
        rw [Finset.sum_insert ha_not] at hsum
        exact eq_sub_of_add_eq' hsum
      rw [hsum_inter] at hrefl
      have h3w : (3 : ℝ) • w = (2 : ℝ) • mkP3 2 2 2 - (5 : ℝ) • a := by
        ext i
        have hi := congrArg (fun p : P3 => p i) hrefl
        simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hi ⊢
        linarith
      have hw_int : ∃ v : Fin 3 → ℤ, (3 ^ 1 : ℝ) • w = ofInt v ∧ ∃ j : Fin 3, ¬ (3 : ℤ) ∣ v j := by
        rw [pow_one, h3w]
        simp only [Tstd, Finset.mem_insert, Finset.mem_singleton] at ha_in
        rcases ha_in with rfl | rfl | rfl | rfl
        · refine ⟨![4, 4, 4], ?_, 0, by decide⟩
          ext i; fin_cases i <;> simp [ofInt, mkP3, u0] <;> norm_num
        · refine ⟨![4, -1, -1], ?_, 0, by decide⟩
          ext i; fin_cases i <;> simp [ofInt, mkP3, u1] <;> norm_num
        · refine ⟨![-1, 4, -1], ?_, 0, by decide⟩
          ext i; fin_cases i <;> simp [ofInt, mkP3, u2] <;> norm_num
        · refine ⟨![-1, -1, 4], ?_, 0, by decide⟩
          ext i; fin_cases i <;> simp [ofInt, mkP3, u3] <;> norm_num
      refine ⟨w, hw_in, by simpa [hf0] using hw_sdiff, hw_int, ?_⟩
      intro u hu huw
      have huT : u ∈ Tstd := by
        rw [h1eq, Finset.mem_insert] at hu
        rcases hu with rfl | hu'
        · exact absurd rfl huw
        · exact (Finset.mem_inter.mp hu').2
      simp only [Nat.sub_self, pow_zero, one_smul]
      simp only [Tstd, Finset.mem_insert, Finset.mem_singleton] at huT
      rcases huT with rfl | rfl | rfl | rfl
      · exact ⟨![0, 0, 0], by ext i; fin_cases i <;> simp [ofInt, mkP3, u0]⟩
      · exact ⟨![0, 1, 1], by ext i; fin_cases i <;> simp [ofInt, mkP3, u1]⟩
      · exact ⟨![1, 0, 1], by ext i; fin_cases i <;> simp [ofInt, mkP3, u2]⟩
      · exact ⟨![1, 1, 0], by ext i; fin_cases i <;> simp [ofInt, mkP3, u3]⟩
    · have hm1 : 1 ≤ m := by omega
      obtain ⟨w, hw_in, hw_sdiff_prev, ⟨vw, hvw, j0, hj0⟩, hrest⟩ :=
        ih hm1 (fun i hi => hstep i (by omega)) (fun i hi => hnb i (by omega))
      have hst : StdStack (f m) (f (m + 1)) := hstep m (by omega)
      obtain ⟨a, ha_sdiff, ha_in, ha_not, hm_eq⟩ := card_sdiff_eq_one hst.1.1 hst.2.2
      obtain ⟨w', hw'_sdiff, hw'_in, _, hm1_eq⟩ :=
        card_sdiff_eq_one hst.2.1.1 (by rw [Finset.inter_comm]; exact hst.2.2)
      -- Non-backtracking implies a ≠ w
      have haw : a ≠ w := by
        intro heq
        subst heq
        have hst_prev : StdStack (f (m - 1)) (f m) := by
          have hs := hstep (m - 1) (by omega)
          rwa [show m - 1 + 1 = m by omega] at hs
        have hst_prev_sym : StdStack (f m) (f (m - 1)) :=
          ⟨hst_prev.2.1, hst_prev.1, by rw [Finset.inter_comm]; exact hst_prev.2.2⟩
        obtain ⟨a_prev, ha_prev_sdiff, _, _, hprev_eq⟩ :=
          card_sdiff_eq_one hst_prev.1.1 hst_prev.2.2
        have hinter_eq : f m ∩ f (m + 1) = f m ∩ f (m - 1) := by
          ext x
          have h1 : x ∈ f m ∩ f (m + 1) ↔ x ∈ f m ∧ x ≠ a := by
            constructor
            · intro hx; refine ⟨(Finset.mem_inter.mp hx).1, fun hxa => ha_not (hxa ▸ (Finset.mem_inter.mp hx).2)⟩
            · rintro ⟨hxm, hxa⟩
              rw [hm_eq, Finset.mem_insert] at hxm
              exact hxm.resolve_left hxa
          have h2 : x ∈ f m ∩ f (m - 1) ↔ x ∈ f m ∧ x ≠ a := by
            have ha_not_prev : a ∉ f (m - 1) := by
              have hmem : a ∈ f m \ f (m - 1) := by rw [hw_sdiff_prev]; simp
              exact (Finset.mem_sdiff.mp hmem).2
            constructor
            · intro hx; refine ⟨(Finset.mem_inter.mp hx).1, fun hxa => ha_not_prev (hxa ▸ (Finset.mem_inter.mp hx).2)⟩
            · rintro ⟨hxm, hxa⟩
              by_contra hxnot
              have hmem : x ∈ f m \ f (m - 1) := Finset.mem_sdiff.mpr ⟨hxm, fun hm => hxnot (Finset.mem_inter.mpr ⟨hxm, hm⟩)⟩
              rw [hw_sdiff_prev, Finset.mem_singleton] at hmem
              exact hxa hmem
          rw [h1, h2]
        have hrefl1 := stdStack_reflection hst ha_sdiff hw'_sdiff
        have hrefl2 := stdStack_reflection hst_prev_sym hw_sdiff_prev ha_prev_sdiff
        rw [hinter_eq] at hrefl1
        have h3eq : (3 : ℝ) • w' = (3 : ℝ) • a_prev := hrefl1.trans hrefl2.symm
        have hw'_eq : w' = a_prev := smul_right_injective P3 (by norm_num : (3 : ℝ) ≠ 0) h3eq
        have hfeq : f (m - 1) = f (m + 1) := by
          rw [hprev_eq, hm1_eq, hw'_eq, Finset.inter_comm (f (m - 1)), Finset.inter_comm (f (m + 1)), hinter_eq]
        have hidx : m - 1 + 2 = m + 1 := by omega
        exact hnb (m - 1) (by omega) (by rwa [hidx])
      -- So w ∈ f m ∩ f (m + 1)
      have hw_inter : w ∈ f m ∩ f (m + 1) := by
        rw [hm_eq, Finset.mem_insert] at hw_in
        exact hw_in.resolve_left haw.symm
      have hpow_step : (3 : ℝ) ^ m = 3 * (3 : ℝ) ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
      have hrest_3 : ∀ u ∈ f m, u ≠ w → ∃ v : Fin 3 → ℤ, (3 ^ m : ℝ) • u = ofInt (fun i => 3 * v i) := by
        intro u hu huw
        obtain ⟨vu, hvu⟩ := hrest u hu huw
        refine ⟨vu, ?_⟩
        rw [hpow_step, mul_smul, hvu]
        ext i; simp [ofInt]
      -- Express 3^(m+1) • w' using the reflection formula
      have hrefl := stdStack_reflection hst ha_sdiff hw'_sdiff
      have h3m1 : (3 ^ (m + 1) : ℝ) • w' =
          (2 : ℝ) • ∑ u ∈ f m ∩ f (m + 1), (3 ^ m : ℝ) • u - (3 : ℝ) • ((3 ^ m : ℝ) • a) := by
        rw [pow_succ, mul_smul, hrefl, smul_sub, smul_comm ((3 ^ m : ℝ)) (2 : ℝ),
          Finset.smul_sum, smul_comm ((3 ^ m : ℝ)) (3 : ℝ)]
      have hsplit : ∑ u ∈ f m ∩ f (m + 1), (3 ^ m : ℝ) • u =
          (3 ^ m : ℝ) • w + ∑ u ∈ (f m ∩ f (m + 1)).erase w, (3 ^ m : ℝ) • u :=
        (Finset.add_sum_erase _ _ hw_inter).symm
      have hsum_erase : ∃ vs : Fin 3 → ℤ,
          ∑ u ∈ (f m ∩ f (m + 1)).erase w, (3 ^ m : ℝ) • u = ofInt (fun i => 3 * vs i) := by
        have hmem : ∀ u ∈ (f m ∩ f (m + 1)).erase w,
            ∃ vu : Fin 3 → ℤ, (3 ^ m : ℝ) • u = ofInt (fun i => 3 * vu i) := by
          intro u hu
          exact hrest_3 u (Finset.mem_inter.mp (Finset.mem_erase.mp hu).2).1 (Finset.mem_erase.mp hu).1
        choose g hg using hmem
        refine ⟨fun i => ∑ u ∈ ((f m ∩ f (m + 1)).erase w).attach, g u.1 u.2 i, ?_⟩
        rw [← Finset.sum_attach ((f m ∩ f (m + 1)).erase w)]
        have hcongr : ∑ u ∈ ((f m ∩ f (m + 1)).erase w).attach, (3 ^ m : ℝ) • u.1 =
            ∑ u ∈ ((f m ∩ f (m + 1)).erase w).attach, ofInt (fun i => 3 * g u.1 u.2 i) :=
          Finset.sum_congr rfl fun u _ => hg u.1 u.2
        rw [hcongr, sum_ofInt]
        congr 1; funext i; rw [Finset.mul_sum]
      obtain ⟨vs, hvs⟩ := hsum_erase
      obtain ⟨va, hva⟩ := hrest_3 a ha_in haw
      refine ⟨w', hw'_in, by simpa using hw'_sdiff, ?_, ?_⟩
      · refine ⟨fun i => 2 * vw i + 6 * vs i - 9 * va i, ?_, j0, ?_⟩
        · rw [h3m1, hsplit, hvw, hvs, hva]
          ext i
          simp only [ofInt, PiLp.toLp_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
          ring
        · intro hdvd
          obtain ⟨q, hq⟩ := hdvd
          have h2 : (3 : ℤ) ∣ 2 * vw j0 := ⟨q - 2 * vs j0 + 3 * va j0, by linarith⟩
          have hcop : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
          exact hj0 (hcop.dvd_of_dvd_mul_left h2)
      · intro u hu huw'
        have hum : u ∈ f m := by
          rw [hm1_eq, Finset.mem_insert] at hu
          rcases hu with rfl | hu'
          · exact absurd rfl huw'
          · exact (Finset.mem_inter.mp hu').2
        simp only [Nat.add_sub_cancel]
        by_cases huw : u = w
        · subst huw; exact ⟨vw, hvw⟩
        · obtain ⟨vu, hvu⟩ := hrest_3 u hum huw
          exact ⟨fun i => 3 * vu i, hvu⟩

private lemma solution_aux :
    ∀ T₀ : Finset P3, IsUnitRegTet T₀ →
      ∀ S S' : Finset P3, Relation.ReflTransGen Stack T₀ S → Relation.ReflTransGen Stack T₀ S' →
        barycenter S = barycenter S' → S = S' := by
  intro T₀ hT₀ S S' hTS hTS' hbary
  have hStack_symm : ∀ A B : Finset P3, Stack A B → Stack B A :=
    fun _ _ h => ⟨h.2.1, h.1, by rw [Finset.inter_comm]; exact h.2.2⟩
  have hS_unit : IsUnitRegTet S := by
    induction hTS with
    | refl => exact hT₀
    | tail _ hstep _ => exact hstep.2.1
  have hST₀ : Relation.ReflTransGen Stack S T₀ := by
    clear hbary hS_unit hTS'
    induction hTS with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih => exact Relation.ReflTransGen.head (hStack_symm b c hbc) ih
  have hSS' : Relation.ReflTransGen Stack S S' := hST₀.trans hTS'
  by_contra hne
  obtain ⟨k, f, hk1, hf0, hfk, hstep, hnb⟩ := exists_nonbacktracking_walk hSS' hne
  obtain ⟨e, v0, hdist, hSim⟩ := exists_similarity_to_Tstd hS_unit
  let Φ : P3 → P3 := fun x => e.symm (x - v0)
  have hΦ_inj : Function.Injective Φ := fun x y h => by
    have := e.symm.injective h
    exact sub_left_injective this
  let g : ℕ → Finset P3 := fun i => (f i).image Φ
  have hg0 : g 0 = Tstd := by change (f 0).image Φ = Tstd; rw [hf0, hSim]
  have himg_std : ∀ A : Finset P3, IsUnitRegTet A → IsStdTet (A.image Φ) := by
    intro A hA
    refine ⟨by rw [Finset.card_image_of_injective _ hΦ_inj, hA.1], ?_⟩
    intro x hx y hy hxy
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hy
    have hxy0 : x0 ≠ y0 := fun h => hxy (congrArg Φ h)
    rw [hdist, hA.2 x0 hx0 y0 hy0 hxy0]; norm_num
  have hg_step : ∀ i < k, StdStack (g i) (g (i + 1)) := by
    intro i hi
    have hs := hstep i hi
    refine ⟨himg_std _ hs.1, himg_std _ hs.2.1, ?_⟩
    rw [← Finset.image_inter _ _ hΦ_inj, Finset.card_image_of_injective _ hΦ_inj, hs.2.2]
  have hg_nb : ∀ i, i + 2 ≤ k → g i ≠ g (i + 2) := by
    intro i hi heq
    exact hnb i hi ((Finset.image_injective hΦ_inj) heq)
  obtain ⟨w, hw_in, _, ⟨vw, hvw, j0, hj0⟩, hrest⟩ := walk_invariant hk1 hg0 hg_step hg_nb
  have hS'_card : S'.card = 4 := by
    have hs := hstep (k - 1) (by omega)
    have hidx : k - 1 + 1 = k := by omega
    rw [hidx, hfk] at hs
    exact hs.2.1.1
  have hsum_eq : ∑ u ∈ g k, u = mkP3 2 2 2 := by
    have hb : ∑ x ∈ S, x = ∑ x ∈ S', x :=
      smul_right_injective P3 (by norm_num : (1 / 4 : ℝ) ≠ 0) hbary
    have hsum_Φ : ∀ A : Finset P3, A.card = 4 →
        ∑ u ∈ A.image Φ, u = e.symm ((∑ x ∈ A, x) - (4 : ℝ) • v0) := by
      intro A hA
      rw [Finset.sum_image (fun x _ y _ h => hΦ_inj h)]
      simp only [Φ, map_sub, Finset.sum_sub_distrib, Finset.sum_const, hA]
      rw [← map_sum, ← map_nsmul, ← map_sub, ← Nat.cast_smul_eq_nsmul ℝ 4]
      norm_num
    calc ∑ u ∈ g k, u = ∑ u ∈ S'.image Φ, u := by rw [← hfk]
      _ = e.symm ((∑ x ∈ S', x) - (4 : ℝ) • v0) := hsum_Φ S' hS'_card
      _ = e.symm ((∑ x ∈ S, x) - (4 : ℝ) • v0) := by rw [hb]
      _ = ∑ u ∈ S.image Φ, u := (hsum_Φ S hS_unit.1).symm
      _ = mkP3 2 2 2 := by rw [hSim, Tstd_sum]
  have hsplit := (Finset.add_sum_erase (g k) (fun u => (3 ^ k : ℝ) • u) hw_in).symm
  have hmul : ∑ u ∈ g k, (3 ^ k : ℝ) • u = (3 ^ k : ℝ) • mkP3 2 2 2 := by
    rw [← Finset.smul_sum, hsum_eq]
  rw [hsplit] at hmul
  have hpow_step : (3 : ℝ) ^ k = 3 * (3 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  have hsum_erase : ∃ vs : Fin 3 → ℤ,
      ∑ u ∈ (g k).erase w, (3 ^ k : ℝ) • u = ofInt (fun i => 3 * vs i) := by
    have hmem : ∀ u ∈ (g k).erase w, ∃ vu : Fin 3 → ℤ, (3 ^ k : ℝ) • u = ofInt (fun i => 3 * vu i) := by
      intro u hu
      obtain ⟨vu, hvu⟩ := hrest u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)
      refine ⟨vu, ?_⟩
      rw [hpow_step, mul_smul, hvu]
      ext i; simp [ofInt]
    choose c hc using hmem
    refine ⟨fun i => ∑ u ∈ ((g k).erase w).attach, c u.1 u.2 i, ?_⟩
    rw [← Finset.sum_attach ((g k).erase w)]
    have hcongr : ∑ u ∈ ((g k).erase w).attach, (3 ^ k : ℝ) • u.1 =
        ∑ u ∈ ((g k).erase w).attach, ofInt (fun i => 3 * c u.1 u.2 i) :=
      Finset.sum_congr rfl fun u _ => hc u.1 u.2
    rw [hcongr, sum_ofInt]
    congr 1; funext i; rw [Finset.mul_sum]
  obtain ⟨vs, hvs⟩ := hsum_erase
  rw [hvw, hvs] at hmul
  have hj_real := congrArg (fun p : P3 => p j0) hmul
  have hmk2 : (mkP3 2 2 2) j0 = 2 := by fin_cases j0 <;> rfl
  simp only [ofInt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hmk2,
    Int.cast_mul, Int.cast_ofNat] at hj_real
  have hcast : ((vw j0 + 3 * vs j0 : ℤ) : ℝ) = ((3 ^ k * 2 : ℤ) : ℝ) := by
    push_cast; exact hj_real
  have hj_int : vw j0 + 3 * vs j0 = (3 : ℤ) ^ k * 2 := Int.cast_injective hcast
  have hdvd_rhs : (3 : ℤ) ∣ (3 : ℤ) ^ k * 2 := by
    rw [show k = (k - 1) + 1 by omega, pow_succ]
    exact ⟨(3 : ℤ) ^ (k - 1) * 2, by ring⟩
  obtain ⟨q, hq⟩ := hdvd_rhs
  exact hj0 ⟨q - vs j0, by linarith⟩

end Proof

end OMA.S_mo_501423

theorem OMA.solution : type_of% @OMA.S_mo_501423.main := OMA.S_mo_501423.solution_aux
