import OMAStatements.S_mo_457481
import Mathlib

namespace OMA.S_mo_457481.Pf

open OMA.S_mo_457481 Metric Filter

variable (F : Set Plane)

noncomputable def shH (p : Plane) : Plane := (p.1 + infDist p F / 2, p.2)
noncomputable def shV (p : Plane) : Plane := (p.1, p.2 + infDist p F / 2)

theorem infDist_lip (p q : Plane) : |infDist p F - infDist q F| ≤ dist p q := by
  rw [abs_le]
  constructor
  · linarith [infDist_le_infDist_add_dist (x := q) (y := p) (s := F), dist_comm p q]
  · linarith [infDist_le_infDist_add_dist (x := p) (y := q) (s := F)]

theorem dist_prod (p q : Plane) : dist p q = max |p.1 - q.1| |p.2 - q.2| := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]

theorem shH_cont : Continuous (shH F) := by
  unfold shH
  exact (continuous_fst.add ((continuous_infDist_pt F).div_const 2)).prodMk continuous_snd

theorem shV_cont : Continuous (shV F) := by
  unfold shV
  exact continuous_fst.prodMk (continuous_snd.add ((continuous_infDist_pt F).div_const 2))

theorem shH_anti : AntilipschitzWith 2 (shH F) := by
  refine AntilipschitzWith.of_le_mul_dist fun p q => ?_
  have hl := infDist_lip F p q
  rw [dist_prod] at hl ⊢
  rw [dist_prod]
  simp only [shH]
  set a := p.1 - q.1
  set b := p.2 - q.2
  have e : p.1 + infDist p F / 2 - (q.1 + infDist q F / 2) = a + (infDist p F - infDist q F) / 2 := by
    simp only [a]; ring
  rw [e]
  set δ := infDist p F - infDist q F
  push_cast
  rcases le_total |a| |b| with h | h
  · rw [max_eq_right h]
    have := le_max_right |a + δ / 2| |b|
    linarith [abs_nonneg b]
  · rw [max_eq_left h] at hl ⊢
    have h1 : |a| - |δ| / 2 ≤ |a + δ / 2| := by
      have := abs_add_le (a + δ / 2) (-(δ / 2))
      simp only [add_neg_cancel_right, abs_neg, abs_div] at this
      norm_num at this
      linarith
    have := le_max_left |a + δ / 2| |b|
    linarith

theorem shV_anti : AntilipschitzWith 2 (shV F) := by
  refine AntilipschitzWith.of_le_mul_dist fun p q => ?_
  have hl := infDist_lip F p q
  rw [dist_prod] at hl ⊢
  rw [dist_prod]
  simp only [shV]
  set a := p.2 - q.2
  set b := p.1 - q.1
  have e : p.2 + infDist p F / 2 - (q.2 + infDist q F / 2) = a + (infDist p F - infDist q F) / 2 := by
    simp only [a]; ring
  rw [e]
  set δ := infDist p F - infDist q F
  push_cast
  rcases le_total |a| |b| with h | h
  · rw [max_eq_left h]
    have := le_max_left |b| |a + δ / 2|
    linarith [abs_nonneg b]
  · rw [max_eq_right h] at hl ⊢
    have h1 : |a| - |δ| / 2 ≤ |a + δ / 2| := by
      have := abs_add_le (a + δ / 2) (-(δ / 2))
      simp only [add_neg_cancel_right, abs_neg, abs_div] at this
      norm_num at this
      linarith
    have := le_max_right |b| |a + δ / 2|
    linarith

theorem infDist_le_abs (h0 : (0 : Plane) ∈ F) (p : Plane) : infDist p F ≤ |p.1| + |p.2| := by
  have := infDist_le_dist_of_mem (x := p) h0
  rw [dist_prod] at this
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at this
  have := max_le_add_of_nonneg (abs_nonneg p.1) (abs_nonneg p.2)
  linarith

theorem shH_surj (h0 : (0 : Plane) ∈ F) : Function.Surjective (shH F) := by
  intro c
  have hc : Continuous fun x : ℝ => x + infDist (x, c.2) F / 2 :=
    continuous_id.add (((continuous_infDist_pt F).comp (continuous_id.prodMk continuous_const)).div_const 2)
  have htop : Tendsto (fun x : ℝ => x + infDist (x, c.2) F / 2) atTop atTop := by
    refine tendsto_atTop_mono (fun x => ?_) tendsto_id
    have := infDist_nonneg (x := ((x, c.2) : Plane)) (s := F)
    simp only [id]; linarith
  have hbot : Tendsto (fun x : ℝ => x + infDist (x, c.2) F / 2) atBot atBot := by
    have hlin : Tendsto (fun x : ℝ => x / 2 + |c.2| / 2) atBot atBot :=
      tendsto_atBot_add_const_right _ _ (tendsto_id.atBot_div_const (by norm_num))
    refine tendsto_atBot_mono' _ ?_ hlin
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    have := infDist_le_abs F h0 (x, c.2)
    simp only at this
    rw [abs_of_nonpos hx] at this
    linarith
  obtain ⟨x, hx⟩ := hc.surjective htop hbot c.1
  exact ⟨(x, c.2), by simp only [shH]; exact Prod.ext hx rfl⟩

theorem shV_surj (h0 : (0 : Plane) ∈ F) : Function.Surjective (shV F) := by
  intro c
  have hc : Continuous fun y : ℝ => y + infDist (c.1, y) F / 2 :=
    continuous_id.add (((continuous_infDist_pt F).comp (continuous_const.prodMk continuous_id)).div_const 2)
  have htop : Tendsto (fun y : ℝ => y + infDist (c.1, y) F / 2) atTop atTop := by
    refine tendsto_atTop_mono (fun y => ?_) tendsto_id
    have := infDist_nonneg (x := ((c.1, y) : Plane)) (s := F)
    simp only [id]; linarith
  have hbot : Tendsto (fun y : ℝ => y + infDist (c.1, y) F / 2) atBot atBot := by
    have hlin : Tendsto (fun y : ℝ => y / 2 + |c.1| / 2) atBot atBot :=
      tendsto_atBot_add_const_right _ _ (tendsto_id.atBot_div_const (by norm_num))
    refine tendsto_atBot_mono' _ ?_ hlin
    filter_upwards [eventually_le_atBot (0 : ℝ)] with y hy
    have := infDist_le_abs F h0 (c.1, y)
    simp only at this
    rw [abs_of_nonpos hy] at this
    linarith
  obtain ⟨y, hy⟩ := hc.surjective htop hbot c.2
  exact ⟨(c.1, y), by simp only [shV]; exact Prod.ext rfl hy⟩

noncomputable def homH (h0 : (0 : Plane) ∈ F) : Plane ≃ₜ Plane :=
  let e := Equiv.ofBijective (shH F) ⟨(shH_anti F).injective, shH_surj F h0⟩
  { e with
    continuous_toFun := shH_cont F
    continuous_invFun := ((shH_anti F).to_rightInverse e.right_inv).continuous }

noncomputable def homV (h0 : (0 : Plane) ∈ F) : Plane ≃ₜ Plane :=
  let e := Equiv.ofBijective (shV F) ⟨(shV_anti F).injective, shV_surj F h0⟩
  { e with
    continuous_toFun := shV_cont F
    continuous_invFun := ((shV_anti F).to_rightInverse e.right_inv).continuous }

theorem homH_apply (h0 : (0 : Plane) ∈ F) (p : Plane) : homH F h0 p = shH F p := rfl
theorem homV_apply (h0 : (0 : Plane) ∈ F) (p : Plane) : homV F h0 p = shV F p := rfl

theorem shH_fix (hF : IsClosed F) (h0 : (0 : Plane) ∈ F) (p : Plane) :
    shH F p = p ↔ p ∈ F := by
  rw [hF.mem_iff_infDist_zero ⟨0, h0⟩]
  simp only [shH, Prod.ext_iff, and_true]
  constructor <;> intro h <;> linarith

theorem shV_fix (hF : IsClosed F) (h0 : (0 : Plane) ∈ F) (p : Plane) :
    shV F p = p ↔ p ∈ F := by
  rw [hF.mem_iff_infDist_zero ⟨0, h0⟩]
  simp only [shV, Prod.ext_iff, true_and]
  constructor <;> intro h <;> linarith

theorem shH_out (hF : IsClosed F) (h0 : (0 : Plane) ∈ F) (p : Plane) (hp : p ∉ F) :
    shH F p ∉ F ∧ p.1 < (shH F p).1 := by
  have hpos : 0 < infDist p F := by
    rw [hF.notMem_iff_infDist_pos ⟨0, h0⟩] at hp; exact hp
  constructor
  · rw [hF.notMem_iff_infDist_pos ⟨0, h0⟩]
    have h1 := infDist_le_infDist_add_dist (x := p) (y := shH F p) (s := F)
    have h2 : dist p (shH F p) = infDist p F / 2 := by
      rw [dist_prod]; simp only [shH]
      rw [show p.1 - (p.1 + infDist p F / 2) = -(infDist p F / 2) by ring, sub_self, abs_neg,
        abs_zero, abs_of_pos (by positivity)]
      exact max_eq_left (by positivity)
    linarith
  · simp only [shH]; linarith

end OMA.S_mo_457481.Pf

open OMA.S_mo_457481 OMA.S_mo_457481.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_457481.main := by
  intro U hU
  set F := MulAction.fixedPoints U Plane with hFdef
  have hsmul : ∀ (g : OriginGroup) (q : Plane), g • q = (g : Plane ≃ₜ Plane) q := fun _ _ => rfl
  have hF0 : (0 : Plane) ∈ F := by
    intro u
    exact MulAction.mem_stabilizer_iff.1 (u : OriginGroup).2
  have hFc : IsClosed F := by
    have : F = ⋂ u : U, {p : Plane | ((u : OriginGroup) : Plane ≃ₜ Plane) p = p} := by
      ext p
      simp only [Set.mem_iInter, Set.mem_setOf_eq]
      exact Iff.rfl
    rw [this]
    exact isClosed_iInter fun u => isClosed_eq (Homeomorph.continuous _) continuous_id
  have hmemU : ∀ g : OriginGroup, g ∈ U ↔ ∀ y ∈ F, g • y = y := by
    intro g
    rw [← hU]
    unfold galoisClosure
    rw [mem_fixingSubgroup_iff]
  have closure_eq : ∀ W : OriginGroup, (∀ q, (W : Plane ≃ₜ Plane) q = q ↔ q ∈ F) →
      Subgroup.zpowers W ≤ U ∧ galoisClosure (Subgroup.zpowers W) = U := by
    intro W hW
    have hWU : W ∈ U := (hmemU W).2 fun y hy => (hW y).2 hy
    refine ⟨Subgroup.zpowers_le.2 hWU, ?_⟩
    conv_rhs => rw [← hU]
    unfold galoisClosure
    congr 1
    ext q
    rw [MulAction.mem_fixedPoints]
    constructor
    · intro hq
      exact (hW q).1 (hq ⟨W, Subgroup.mem_zpowers W⟩)
    · intro hq g
      have hst : W ∈ MulAction.stabilizer OriginGroup q := by
        rw [MulAction.mem_stabilizer_iff]; exact (hW q).2 hq
      have := Subgroup.zpowers_le.2 hst g.2
      exact MulAction.mem_stabilizer_iff.1 this
  by_cases hFu : ∀ q, q ∈ F
  · refine le_antisymm ?_ bot_le
    refine sInf_le_of_le (b := U) ⟨le_rfl, hU⟩ ?_
    intro g hg
    rw [Subgroup.mem_bot]
    have h := (hmemU g).1 hg
    apply Subtype.ext
    apply Homeomorph.ext
    intro q
    exact h q (hFu q)
  · push Not at hFu
    obtain ⟨p, hp⟩ := hFu
    have hH0 : homH F hF0 ∈ MulAction.stabilizer (Plane ≃ₜ Plane) (0 : Plane) := by
      rw [MulAction.mem_stabilizer_iff]
      exact (shH_fix F hFc hF0 0).2 hF0
    have hV0 : homV F hF0 ∈ MulAction.stabilizer (Plane ≃ₜ Plane) (0 : Plane) := by
      rw [MulAction.mem_stabilizer_iff]
      exact (shV_fix F hFc hF0 0).2 hF0
    set H : OriginGroup := ⟨homH F hF0, hH0⟩ with hHdef
    set V : OriginGroup := ⟨homV F hF0, hV0⟩ with hVdef
    obtain ⟨hHU, hHc⟩ := closure_eq H (shH_fix F hFc hF0)
    obtain ⟨hVU, hVc⟩ := closure_eq V (shV_fix F hFc hF0)
    -- the subgroup preserving first coordinates
    let S1 : Subgroup OriginGroup :=
      { carrier := {g | ∀ q, ((g : Plane ≃ₜ Plane) q).1 = q.1}
        mul_mem' := by
          intro a b ha hb q
          change (((a : Plane ≃ₜ Plane) * (b : Plane ≃ₜ Plane)) q).1 = q.1
          rw [Homeomorph.mul_apply, ha, hb]
        one_mem' := fun q => rfl
        inv_mem' := by
          intro a ha q
          have h1 := ha (((a⁻¹ : OriginGroup) : Plane ≃ₜ Plane) q)
          have h2 : (a : Plane ≃ₜ Plane) (((a⁻¹ : OriginGroup) : Plane ≃ₜ Plane) q) = q := by
            change (((a : Plane ≃ₜ Plane) * ((a : Plane ≃ₜ Plane))⁻¹) q) = q
            rw [mul_inv_cancel]; rfl
          rw [h2] at h1
          exact h1.symm }
    have hVS : V ∈ S1 := fun q => rfl
    have hmove : ∀ n : ℕ, ∀ q, q ∉ F → (H ^ (n + 1)) • q ∉ F ∧ q.1 < ((H ^ (n + 1)) • q).1 := by
      intro n
      induction n with
      | zero =>
        intro q hq
        rw [zero_add, pow_one, hsmul]
        exact shH_out F hFc hF0 q hq
      | succ n ih =>
        intro q hq
        obtain ⟨h1, h2⟩ := ih q hq
        rw [pow_succ', mul_smul]
        obtain ⟨h3, h4⟩ := shH_out F hFc hF0 _ h1
        rw [hsmul H]
        exact ⟨h3, lt_trans h2 h4⟩
    refine le_antisymm ?_ bot_le
    calc sInf {V' : Subgroup OriginGroup | V' ≤ U ∧ galoisClosure V' = U}
        ≤ Subgroup.zpowers H ⊓ Subgroup.zpowers V := le_inf (sInf_le ⟨hHU, hHc⟩) (sInf_le ⟨hVU, hVc⟩)
      _ ≤ ⊥ := by
        rintro g ⟨hg1, hg2⟩
        rw [Subgroup.mem_bot]
        have hgS : g ∈ S1 := Subgroup.zpowers_le.2 hVS hg2
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg1
        rcases k with n | m
        · rcases n with _ | n
          · simp
          · exfalso
            have := (hmove n p hp).2
            have h2 := hgS p
            rw [← hsmul] at h2
            simp only [Int.ofNat_eq_natCast, zpow_natCast] at h2
            linarith
        · exfalso
          rw [zpow_negSucc] at hgS
          have hgS' := S1.inv_mem hgS
          rw [inv_inv] at hgS'
          have := (hmove m p hp).2
          have h2 := hgS' p
          rw [← hsmul] at h2
          linarith
