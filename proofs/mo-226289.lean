import OMAStatements.S_mo_226289

namespace OMA.S_mo_226289

open Polynomial MvPolynomial
open scoped Polynomial BigOperators

private lemma esymmAlgEquiv_val_eq {n : ℕ} (q : MvPolynomial (Fin n) ℂ[X]) :
    ((MvPolynomial.esymmAlgEquiv (Fin n) ℂ[X] (Fintype.card_fin n) q :
      MvPolynomial.symmetricSubalgebra (Fin n) ℂ[X]) : MvPolynomial (Fin n) ℂ[X]) =
    MvPolynomial.aeval (fun j : Fin n => MvPolynomial.esymm (Fin n) ℂ[X] (j.val + 1)) q :=
  MvPolynomial.esymmAlgHom_apply q

private lemma eval_complementCoeffs {n : ℕ} (x : Fin (n + 1) → ℂ)
    (σ : Equiv.Perm (Fin (n + 1))) (j : Fin n) :
    Polynomial.eval (x (σ 0)) (complementCoeffs x j) =
      MvPolynomial.eval (fun i : Fin n => x (σ i.succ))
        (MvPolynomial.esymm (Fin n) ℂ (j.val + 1)) := by
  let ev : ℂ[X] →+* ℂ := Polynomial.evalRingHom (x (σ 0))
  change ev (complementCoeffs x j) = _
  dsimp [complementCoeffs]
  rw [← Polynomial.coeff_map]
  have hmonic : (Polynomial.X + Polynomial.C (Polynomial.X : ℂ[X])).Monic :=
    Polynomial.monic_X_add_C _
  rw [Polynomial.map_divByMonic _ hmonic]
  have hmapD : (Polynomial.X + Polynomial.C (Polynomial.X : ℂ[X])).map ev =
      Polynomial.X + Polynomial.C (x (σ 0)) := by
    simp [ev]
  have hmapF : (∏ i : Fin (n + 1), (Polynomial.X + Polynomial.C (Polynomial.C (x i)))).map ev =
      (Polynomial.X + Polynomial.C (x (σ 0))) *
        ∏ i : Fin n, (Polynomial.X + Polynomial.C (x (σ i.succ))) := by
    rw [Polynomial.map_prod]
    rw [← Fintype.prod_equiv σ _
      (fun i => Polynomial.map ev (Polynomial.X + Polynomial.C (Polynomial.C (x i))))
      (fun _ => rfl)]
    rw [Fin.prod_univ_succ]
    simp [ev]
  rw [hmapD, hmapF, Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_add_C _)]
  have hle : n - (j.val + 1) ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_fin]
    exact Nat.sub_le n (j.val + 1)
  rw [Finset.prod_X_add_C_coeff Finset.univ (fun i : Fin n => x (σ i.succ)) hle]
  have hcard : (Finset.univ : Finset (Fin n)).card - (n - (j.val + 1)) = j.val + 1 := by
    rw [Finset.card_fin]
    have hj : j.val + 1 ≤ n := j.isLt
    omega
  rw [hcard]
  simp [MvPolynomial.esymm]

private lemma prod_X_sub_C_dvd_iff_isRoot {R : ℂ[X]} {s : Finset ℂ} :
    (∏ z ∈ s, (Polynomial.X - Polynomial.C z)) ∣ R ↔ ∀ z ∈ s, R.IsRoot z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.forall_mem_insert]
    constructor
    · rintro ⟨Q, hQ⟩
      refine ⟨?_, ih.mp ⟨(Polynomial.X - Polynomial.C a) * Q, by rw [hQ]; ring⟩⟩
      simp [Polynomial.IsRoot, hQ]
    · rintro ⟨ha, hs⟩
      have hcop : IsCoprime (Polynomial.X - Polynomial.C a)
          (∏ z ∈ s, (Polynomial.X - Polynomial.C z)) := by
        refine IsCoprime.prod_right fun z hz => ?_
        have hne : a ≠ z := fun h => has (h ▸ hz)
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit
      exact hcop.mul_dvd (Polynomial.dvd_iff_isRoot.mpr ha) (ih.mpr hs)

end OMA.S_mo_226289

open OMA.S_mo_226289 Polynomial MvPolynomial
open scoped Polynomial BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_226289.main := by
  intro n p hp
  let q : MvPolynomial (Fin n) ℂ[X] :=
    (MvPolynomial.esymmAlgEquiv (Fin n) ℂ[X] (Fintype.card_fin n)).symm ⟨p, hp⟩
  refine ⟨q, fun x => ?_⟩
  have hq : p = MvPolynomial.aeval
      (fun j : Fin n => MvPolynomial.esymm (Fin n) ℂ[X] (j.val + 1)) q := by
    have h1 := congrArg Subtype.val
      ((MvPolynomial.esymmAlgEquiv (Fin n) ℂ[X] (Fintype.card_fin n)).apply_symm_apply ⟨p, hp⟩)
    rw [esymmAlgEquiv_val_eq] at h1
    exact h1.symm
  have key : ∀ σ : Equiv.Perm (Fin (n + 1)),
      Polynomial.eval (x (σ 0))
        (MvPolynomial.aeval (fun i : Fin n => Polynomial.C (x (σ i.succ))) p) =
      Polynomial.eval (x (σ 0)) (MvPolynomial.eval (complementCoeffs x) q) := by
    intro σ
    let ev : ℂ[X] →+* ℂ := Polynomial.evalRingHom (x (σ 0))
    change ev (MvPolynomial.aeval (fun i : Fin n => Polynomial.C (x (σ i.succ))) p) =
      ev (MvPolynomial.eval (complementCoeffs x) q)
    have hq2 : p = MvPolynomial.eval₂ MvPolynomial.C
        (fun j : Fin n => MvPolynomial.esymm (Fin n) ℂ[X] (j.val + 1)) q := hq
    rw [hq2]
    change ev (MvPolynomial.eval₂ (RingHom.id ℂ[X])
        (fun i : Fin n => Polynomial.C (x (σ i.succ)))
        (MvPolynomial.eval₂ MvPolynomial.C
          (fun j : Fin n => MvPolynomial.esymm (Fin n) ℂ[X] (j.val + 1)) q)) =
      ev (MvPolynomial.eval₂ (RingHom.id ℂ[X]) (complementCoeffs x) q)
    rw [← MvPolynomial.eval₂_assoc]
    rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
    congr 1
    funext j
    rw [MvPolynomial.hom_eval₂]
    change MvPolynomial.eval₂ ev (fun i : Fin n => ev (Polynomial.C (x (σ i.succ))))
        (MvPolynomial.esymm (Fin n) ℂ[X] (j.val + 1)) =
      ev (complementCoeffs x j)
    rw [← MvPolynomial.eval_map, MvPolynomial.map_esymm]
    have hfun : (fun i : Fin n => ev (Polynomial.C (x (σ i.succ)))) =
        (fun i : Fin n => x (σ i.succ)) := by
      funext i
      exact Polynomial.eval_C
    rw [hfun]
    exact (eval_complementCoeffs x σ j).symm
  rw [prod_X_sub_C_dvd_iff_isRoot]
  constructor
  · intro hσ z hz
    rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
    have h0 := hσ (Equiv.swap 0 k)
    rw [Equiv.swap_apply_left] at h0
    have hk := key (Equiv.swap 0 k)
    rw [Equiv.swap_apply_left] at hk
    rw [hk] at h0
    exact h0
  · intro hz σ
    rw [key σ]
    exact hz (x (σ 0)) (Finset.mem_image_of_mem x (Finset.mem_univ (σ 0)))
