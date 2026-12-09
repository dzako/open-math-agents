import OMAStatements.S_mo_331136
import Mathlib

open OMA.S_mo_331136 in
theorem OMA.solution : type_of% @OMA.S_mo_331136.main := by
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  have memSt : ∀ w : Fin 3 → ℚ, w ∈ St ↔ w 0 + w 1 + w 2 = 0 := by
    intro w
    simp [St, LinearMap.mem_ker, Fin.sum_univ_three]
  -- the two generators
  let g1 : V ≃ₗ[ZMod 2] V := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.swap 0 1)
  have hz : ∀ x y : ZMod 2, x + y + y = x := by decide
  let f2 : V →ₗ[ZMod 2] V :=
    { toFun := fun v => ![v 0 + v 1, v 1]
      map_add' := fun v w => by
        funext j; fin_cases j <;> simp <;> ring
      map_smul' := fun c v => by
        funext j; fin_cases j <;> simp <;> ring }
  let g2 : V ≃ₗ[ZMod 2] V := LinearEquiv.ofInvolutive f2 (fun v => by
    funext j; fin_cases j <;> simp [f2, hz])
  have hg1 : ∀ i, g1 (point i) = point (Equiv.swap 0 1 i) := by
    intro i; fin_cases i <;> funext j <;> fin_cases j <;> rfl
  have hg2 : ∀ i, g2 (point i) = point (Equiv.swap 1 2 i) := by
    intro i; fin_cases i <;> funext j <;> fin_cases j <;> rfl
  have gen : ∀ (g : V ≃ₗ[ZMod 2] V) (e : Equiv.Perm (Fin 3)), (∀ i, g (point i) = point (e i)) →
      ∀ u : Fin 3 → ℚ, u ∈ St → u ∘ e ∈ St → ∀ hu hv,
        (⟨u, hu⟩ : St) - ⟨u ∘ e, hv⟩ ∈ rel := by
    intro g e hg u _ _ hu hv
    apply Submodule.subset_span
    exact ⟨g, e, ⟨u, hu⟩, ⟨u ∘ e, hv⟩, hg, fun i => rfl, rfl⟩
  have htop : rel = ⊤ := by
    rw [Submodule.eq_top_iff']
    rintro ⟨w, hw⟩
    have hw' := (memSt w).1 hw
    set a := w 0
    set b := w 1
    let u1 : Fin 3 → ℚ := ![a / 2, -(a / 2), 0]
    let u2 : Fin 3 → ℚ := ![0, (a + b) / 2, -((a + b) / 2)]
    have hu1 : u1 ∈ St := by rw [memSt]; simp [u1]
    have hu1' : u1 ∘ Equiv.swap 0 1 ∈ St := by
      rw [memSt]; simp [u1, Equiv.swap_apply_of_ne_of_ne]
    have hu2 : u2 ∈ St := by rw [memSt]; simp [u2]
    have hu2' : u2 ∘ Equiv.swap 1 2 ∈ St := by
      rw [memSt]; simp [u2, Equiv.swap_apply_of_ne_of_ne]
    have d1 := gen g1 _ hg1 u1 hu1 hu1' hu1 hu1'
    have d2 := gen g2 _ hg2 u2 hu2 hu2' hu2 hu2'
    have hsum := rel.add_mem d1 d2
    convert hsum using 1
    apply Subtype.ext
    funext i
    simp only [Submodule.coe_add, Submodule.coe_sub, Pi.add_apply, Pi.sub_apply,
      Function.comp_apply]
    have s0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := rfl
    have s1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := rfl
    have s2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := rfl
    have t0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := rfl
    have t1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := rfl
    have t2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := rfl
    have h0 : w 0 = u1 0 - u1 ((Equiv.swap (0 : Fin 3) 1) 0) +
        (u2 0 - u2 ((Equiv.swap (1 : Fin 3) 2) 0)) := by
      rw [s0, t0]; simp [u1, u2, a]
    have h1 : w 1 = u1 1 - u1 ((Equiv.swap (0 : Fin 3) 1) 1) +
        (u2 1 - u2 ((Equiv.swap (1 : Fin 3) 2) 1)) := by
      rw [s1, t1]; simp [u1, u2, a, b]; ring
    have h2 : w 2 = u1 2 - u1 ((Equiv.swap (0 : Fin 3) 1) 2) +
        (u2 2 - u2 ((Equiv.swap (1 : Fin 3) 2) 2)) := by
      rw [s2, t2]; simp [u1, u2, a, b]; linarith
    fin_cases i
    exacts [h0, h1, h2]
  rintro ⟨φ⟩
  have hs : Subsingleton (St ⧸ rel) := Submodule.Quotient.subsingleton_iff.2 htop
  have : (1 : ℚ) = 0 := φ.symm.injective (Subsingleton.elim _ _)
  exact one_ne_zero this
