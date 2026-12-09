import OMAStatements.S_mo_448401
import Mathlib

namespace HZ
variable {G : Type} [Group G]

def Law (e : G ≃ ℤ × ℤ × ℤ) : Prop := ∀ g h : G, e (g * h) =
      ((e g).1 + (e h).1, (e g).2.1 + (e h).2.1, (e g).2.2 + (e h).2.2 + (e g).1 * (e h).2.1)

theorem e_one {e : G ≃ ℤ × ℤ × ℤ} (he : Law e) : e 1 = (0, 0, 0) := by
  have h := he 1 1
  rw [mul_one] at h
  rcases hx : e 1 with ⟨a, b, c⟩
  rw [hx] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  subst ha hb
  have hc : c = 0 := by omega
  subst hc
  rfl

theorem e_inv {e : G ≃ ℤ × ℤ × ℤ} (he : Law e) (g : G) (ha : (e g).1 = 0) (hb : (e g).2.1 = 0) :
    e g⁻¹ = (0, 0, -(e g).2.2) := by
  have h := he g g⁻¹
  rw [mul_inv_cancel, e_one he] at h
  rcases hx : e g⁻¹ with ⟨a, b, c⟩
  rw [hx] at h
  rw [ha, hb] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have : a = 0 := by omega
  have : b = 0 := by omega
  subst_vars
  simp only [Prod.mk.injEq]
  refine ⟨trivial, trivial, ?_⟩
  linarith

theorem central_zpow {e : G ≃ ℤ × ℤ × ℤ} (he : Law e) (g : G) (ha : (e g).1 = 0)
    (hb : (e g).2.1 = 0) (n : ℤ) : e (g ^ n) = (0, 0, n * (e g).2.2) := by
  induction n using Int.induction_on with
  | zero => simp [e_one he]
  | succ i ih =>
    rw [zpow_add_one, he, ih]
    simp [ha, hb]
    ring
  | pred i ih =>
    rw [zpow_sub_one, he, ih, e_inv he g ha hb]
    simp
    ring

theorem comm_lem {e : G ≃ ℤ × ℤ × ℤ} (he : Law e) (k g : G) :
    ∃ z : G, (e z).1 = 0 ∧ (e z).2.1 = 0 ∧
      (e z).2.2 = (e k).1 * (e g).2.1 - (e g).1 * (e k).2.1 ∧ z * (g * k) = k * g := by
  refine ⟨k * g * (g * k)⁻¹, ?_⟩
  have hz : (k * g * (g * k)⁻¹) * (g * k) = k * g := by group
  generalize k * g * (g * k)⁻¹ = z at hz ⊢
  have h1 := he z (g * k)
  rw [hz, he g k, he k g] at h1
  simp only [Prod.mk.injEq] at h1
  obtain ⟨h1, h2, h3⟩ := h1
  have ha : (e z).1 = 0 := by omega
  have hb : (e z).2.1 = 0 := by omega
  refine ⟨ha, hb, ?_, hz⟩
  rw [ha] at h3
  linarith


def piHom {e : G ≃ ℤ × ℤ × ℤ} (he : Law e) : G →* Multiplicative (ℤ × ℤ) where
  toFun g := Multiplicative.ofAdd ((e g).1, (e g).2.1)
  map_one' := by
    rw [e_one he]
    rfl
  map_mul' g h := by
    rw [he]
    rfl

theorem pi_tors {e : G ≃ ℤ × ℤ × ℤ} (he : Law e) (u : G) (d : ℤ) (hd : d ≠ 0) (h : u ^ d = 1) :
    (e u).1 = 0 ∧ (e u).2.1 = 0 := by
  have h1 : (piHom he u) ^ d = 1 := by rw [← map_zpow, h, map_one]
  have h2 : d • (Multiplicative.toAdd (piHom he u)) = 0 := by
    have := congrArg Multiplicative.toAdd h1
    simpa using this
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 hd
  · have h4 : (piHom he u) = 1 := by
      apply Multiplicative.toAdd.injective
      simpa using h3
    have h5 := congrArg (fun x => Multiplicative.toAdd x) h4
    simp only [piHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_one, Prod.mk_eq_zero] at h5
    exact h5

theorem pi_cancel {e : G ≃ ℤ × ℤ × ℤ} (he : Law e) (x z : G) (p : ℤ) (hp : p ≠ 0)
    (h : (piHom he x) ^ p = (piHom he z) ^ p) : piHom he x = piHom he z := by
  have h2 : p • (Multiplicative.toAdd (piHom he x)) = p • (Multiplicative.toAdd (piHom he z)) := by
    have := congrArg Multiplicative.toAdd h
    simpa using this
  have h3 : Multiplicative.toAdd (piHom he x) = Multiplicative.toAdd (piHom he z) :=
    smul_right_injective _ hp h2
  exact Multiplicative.toAdd.injective h3

theorem central_one {e : G ≃ ℤ × ℤ × ℤ} (he : Law e) (u : G) (ha : (e u).1 = 0) (hb : (e u).2.1 = 0)
    (hc : (e u).2.2 = 0) : u = 1 := by
  apply e.injective
  rw [e_one he]
  rcases hx : e u with ⟨a, b, c⟩
  rw [hx] at ha hb hc
  simp only at ha hb hc
  subst ha hb hc
  rfl

theorem kills_center {e : G ≃ ℤ × ℤ × ℤ} (he : Law e) (r : G →* G) (hr : ∀ g, r (r g) = r g)
    (hne : ∃ g, r g ≠ g) (g : G) (ha : (e g).1 = 0) (hb : (e g).2.1 = 0) : r g = 1 := by
  obtain ⟨k, hk1, hrk⟩ : ∃ k, k ≠ 1 ∧ r k = 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨g0, hg0⟩ := hne
    have h1 : r (r g0 * g0⁻¹) = 1 := by
      rw [map_mul, map_inv, hr]; simp
    by_cases h2 : r g0 * g0⁻¹ = 1
    · exact hg0 (mul_inv_eq_one.mp h2)
    · exact hcon _ h2 h1
  have key : ∀ g' : G, ∃ z : G, (e z).1 = 0 ∧ (e z).2.1 = 0 ∧
      (e z).2.2 = (e k).1 * (e g').2.1 - (e g').1 * (e k).2.1 ∧ r z = 1 := by
    intro g'
    obtain ⟨z, hz1, hz2, hz3, hz4⟩ := comm_lem he k g'
    refine ⟨z, hz1, hz2, hz3, ?_⟩
    have := congrArg r hz4
    rw [map_mul, map_mul, map_mul, hrk] at this
    simpa using this
  obtain ⟨z0, hz1, hz2, hz3, hz4⟩ : ∃ z0 : G, (e z0).1 = 0 ∧ (e z0).2.1 = 0 ∧ (e z0).2.2 ≠ 0 ∧ r z0 = 1 := by
    by_cases hk : (e k).1 = 0 ∧ (e k).2.1 = 0
    · refine ⟨k, hk.1, hk.2, ?_, hrk⟩
      intro hc
      exact hk1 (central_one he k hk.1 hk.2 hc)
    · by_cases hka : (e k).1 = 0
      · have hkb : (e k).2.1 ≠ 0 := fun h => hk ⟨hka, h⟩
        obtain ⟨z, a1, a2, a3, a4⟩ := key (e.symm (1, 0, 0))
        simp only [Equiv.apply_symm_apply] at a3
        refine ⟨z, a1, a2, ?_, a4⟩
        rw [a3]; simpa using hkb
      · obtain ⟨z, a1, a2, a3, a4⟩ := key (e.symm (0, 1, 0))
        simp only [Equiv.apply_symm_apply] at a3
        refine ⟨z, a1, a2, ?_, a4⟩
        rw [a3]; simpa using hka
  set d := (e z0).2.2 with hd
  set c := (e g).2.2 with hc
  have e1 : g ^ d = z0 ^ c := by
    apply e.injective
    rw [central_zpow he g ha hb, central_zpow he z0 hz1 hz2]
    simp only [← hd, ← hc]
    rw [mul_comm]
  have e2 : (r g) ^ d = 1 := by
    rw [← map_zpow, e1, map_zpow, hz4, one_zpow]
  obtain ⟨u1, u2⟩ := pi_tors he (r g) d hz3 e2
  have e3 := central_zpow he (r g) u1 u2 d
  rw [e2, e_one he] at e3
  have e4 : d * (e (r g)).2.2 = 0 := by
    have := congrArg (fun p => p.2.2) e3
    simpa using this
  have e5 : (e (r g)).2.2 = 0 := by
    rcases mul_eq_zero.mp e4 with h | h
    · exact absurd h hz3
    · exact h
  exact central_one he _ u1 u2 e5


theorem pi_one {e : G ≃ ℤ × ℤ × ℤ} (he : Law e) (u : G) (h : piHom he u = 1) :
    (e u).1 = 0 ∧ (e u).2.1 = 0 := by
  have h5 := congrArg (fun x => Multiplicative.toAdd x) h
  simp only [piHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_one, Prod.mk_eq_zero] at h5
  exact h5

end HZ

open HZ in
theorem fin_main : ∀ (G : Type) [Group G] (e : G ≃ ℤ × ℤ × ℤ),
    (∀ g h : G, e (g * h) =
      ((e g).1 + (e h).1, (e g).2.1 + (e h).2.1, (e g).2.2 + (e h).2.2 + (e g).1 * (e h).2.1)) →
    ¬ ∃ H₁ H₂ : Subgroup G, (∃ r : G →* G, (∀ g, r g ∈ H₁) ∧ ∀ h ∈ H₁, r h = h) ∧
      (∃ r : G →* G, (∀ g, r g ∈ H₂) ∧ ∀ h ∈ H₂, r h = h) ∧ ⊥ < H₁ ∧ H₁ < H₂ ∧ H₂ < ⊤ := by
  intro G _ e he0
  have he : Law e := he0
  rintro ⟨H1, H2, ⟨r1, hr1, hr1'⟩, ⟨r2, hr2, hr2'⟩, h0, h12, h2⟩
  have idem : ∀ g, r2 (r2 g) = r2 g := fun g => hr2' _ (hr2 g)
  have hne2 : ∃ g, r2 g ≠ g := by
    by_contra hcon
    push Not at hcon
    apply h2.ne
    rw [eq_top_iff]
    intro g _
    rw [← hcon g]
    exact hr2 g
  have kc := kills_center he r2 idem hne2
  have cin : ∀ h ∈ H2, (e h).1 = 0 → (e h).2.1 = 0 → h = 1 := by
    intro h hm ha hb
    rw [← hr2' h hm]
    exact kc h ha hb
  obtain ⟨x, hx2, hx1⟩ := SetLike.exists_of_lt h12
  obtain ⟨w, hw1, hwb⟩ := SetLike.exists_of_lt h0
  have hw0 : w ≠ 1 := fun h => hwb (by rw [h]; exact Subgroup.one_mem _)
  have hw2 : w ∈ H2 := h12.le hw1
  -- collinearity
  obtain ⟨z', c1, c2, c3, c4⟩ := comm_lem he x w
  have hz' : z' = x * w * (w * x)⁻¹ := eq_mul_inv_of_mul_eq c4
  have hz'm : z' ∈ H2 := by
    rw [hz']
    exact H2.mul_mem (H2.mul_mem hx2 hw2) (H2.inv_mem (H2.mul_mem hw2 hx2))
  have hz'1 : z' = 1 := cin z' hz'm c1 c2
  have hcol : (e x).1 * (e w).2.1 = (e w).1 * (e x).2.1 := by
    rw [hz'1, e_one he] at c3
    simp at c3
    linarith
  have hwne : ¬ ((e w).1 = 0 ∧ (e w).2.1 = 0) := by
    rintro ⟨h1, h2'⟩
    exact hw0 (cin w hw2 h1 h2')
  obtain ⟨p, q, hp, hpa, hpb⟩ : ∃ p q : ℤ, p ≠ 0 ∧ p * (e x).1 = q * (e w).1 ∧
      p * (e x).2.1 = q * (e w).2.1 := by
    by_cases ha' : (e w).1 = 0
    · have hb' : (e w).2.1 ≠ 0 := fun h => hwne ⟨ha', h⟩
      refine ⟨(e w).2.1, (e x).2.1, hb', ?_, by ring⟩
      rw [ha'] at hcol ⊢
      simp at hcol ⊢
      rcases hcol with h | h
      · rw [h]; simp
      · exact absurd h hb'
    · refine ⟨(e w).1, (e x).1, ha', by ring, ?_⟩
      linarith
  have hpi : (piHom he x) ^ p = (piHom he w) ^ q := by
    have e1 : piHom he x = Multiplicative.ofAdd ((e x).1, (e x).2.1) := rfl
    have e2 : piHom he w = Multiplicative.ofAdd ((e w).1, (e w).2.1) := rfl
    rw [e1, e2, ← ofAdd_zsmul, ← ofAdd_zsmul]
    congr 1
    ext
    · simp [hpa]
    · simp [hpb]
  have hu : x ^ p * (w ^ q)⁻¹ = 1 := by
    have hum : x ^ p * (w ^ q)⁻¹ ∈ H2 :=
      H2.mul_mem (H2.zpow_mem hx2 p) (H2.inv_mem (H2.zpow_mem hw2 q))
    have : piHom he (x ^ p * (w ^ q)⁻¹) = 1 := by
      rw [map_mul, map_inv, map_zpow, map_zpow, hpi]; simp
    obtain ⟨u1, u2⟩ := pi_one he _ this
    exact cin _ hum u1 u2
  have hxw : x ^ p = w ^ q := mul_inv_eq_one.mp hu
  have hz1 : r1 x ∈ H1 := hr1 x
  have hzp : (r1 x) ^ p = x ^ p := by
    rw [← map_zpow, hxw, map_zpow, hr1' w hw1]
  have hpz : (piHom he x) = (piHom he (r1 x)) := by
    apply pi_cancel he x (r1 x) p hp
    rw [← map_zpow, ← map_zpow, hzp]
  have hv : x * (r1 x)⁻¹ = 1 := by
    have hvm : x * (r1 x)⁻¹ ∈ H2 := H2.mul_mem hx2 (H2.inv_mem (h12.le hz1))
    have : piHom he (x * (r1 x)⁻¹) = 1 := by
      rw [map_mul, map_inv, ← hpz]; simp
    obtain ⟨u1, u2⟩ := pi_one he _ this
    exact cin _ hvm u1 u2
  have : x = r1 x := mul_inv_eq_one.mp hv
  exact hx1 (this ▸ hz1)

theorem OMA.solution : type_of% @OMA.S_mo_448401.main := by
  intro G _ e he
  exact fin_main G e he
