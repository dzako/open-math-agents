import OMAStatements.S_mo_256366

open Matrix OMA.S_mo_256366

private lemma inputInterval (p β : ℝ) (a : ℤ) :
    Inputs p β a ↔ ⌊β*p⌋ + 1 ≤ a ∧ a ≤ ⌈p⌉ - 1 := by
  rw [Inputs, ← Int.floor_lt, ← Int.lt_ceil]
  omega

private lemma smallOfAllOrders {p β : ℝ} {n : ℕ} (h : AllOrders n p β) :
    ⌈p⌉ - 1 < ⌊β*p⌋ + 1 ∨ ⌈p⌉ - 1 ≤ ⌊Real.sqrt p⌋ := by
  rcases h with ⟨A, i, b, _, h⟩
  by_cases hsmall : ⌈p⌉ - 1 < ⌊β*p⌋ + 1
  · exact Or.inl hsmall
  · right
    let u : ℤ := ⌈p⌉ - 1
    have hu : Inputs p β u := (inputInterval p β u).mpr ⟨le_of_not_gt hsmall, le_rfl⟩
    let r : Fin 1 ↪ Fin n := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
    let c : Fin 1 ↪ Option (Fin n) := ⟨fun _ => none, fun _ _ _ => Subsingleton.elim _ _⟩
    have hm := h u hu 1 (by decide) r c
    have heq : ((aug A (Function.update b i u)).submatrix r c).det = u := by
      rw [Matrix.det_fin_one]
      change Function.update b i u i = u
      simp
    rw [heq] at hm
    exact (le_abs_self u).trans hm

private lemma allOrdersOne {p β : ℝ} (hβp : 0 ≤ β*p)
    (hsmall : ⌈p⌉ - 1 < ⌊β*p⌋ + 1 ∨ ⌈p⌉ - 1 ≤ ⌊Real.sqrt p⌋) :
    AllOrders 1 p β := by
  refine ⟨1, 0, 0, by simp, ?_⟩
  intro a ha k hk r c
  have ha' := (inputInterval p β a).mp ha
  have hfloor : 0 ≤ ⌊β*p⌋ := Int.floor_nonneg.mpr hβp
  have ha1 : 1 ≤ a := by omega
  have haB : a ≤ ⌊Real.sqrt p⌋ := by omega
  have hB1 : 1 ≤ ⌊Real.sqrt p⌋ := ha1.trans haB
  have hk' : k ≤ 1 := by
    simpa using Fintype.card_le_of_injective r r.injective
  have hk1 : k = 1 := by omega
  subst k
  rw [Matrix.det_fin_one]
  have hr : r 0 = 0 := Subsingleton.elim _ _
  change |aug (1 : Mat 1) (Function.update 0 (0 : Fin 1) a) (r 0) (c 0)| ≤ _
  rw [hr]
  cases hc : c 0 with
  | none => simpa [aug, abs_of_nonneg (zero_le_one.trans ha1)] using haB
  | some j =>
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simpa [aug] using hB1

private lemma fullOne {p β : ℝ} (hβp : 0 ≤ β*p) :
    Full 1 p β ↔ (⌈p⌉ - 1 < ⌊β*p⌋ + 1 ∨ ⌈p⌉ - 1 ≤ ⌊Real.sqrt p⌋) := by
  constructor
  · rintro ⟨A, i, b, _, h⟩
    by_cases hs : ⌈p⌉ - 1 < ⌊β*p⌋ + 1
    · exact Or.inl hs
    · right
      let u : ℤ := ⌈p⌉ - 1
      have hu : Inputs p β u := (inputInterval p β u).mpr ⟨le_of_not_gt hs, le_rfl⟩
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      have h' := (h u hu).2 0
      simp only [Matrix.det_fin_one, Matrix.updateCol_self, Function.update_self] at h'
      exact (le_abs_self u).trans h'
  · intro hs
    refine ⟨1, 0, 0, by simp, fun a ha => ?_⟩
    have ha' := (inputInterval p β a).mp ha
    have hfloor : 0 ≤ ⌊β*p⌋ := Int.floor_nonneg.mpr hβp
    have ha1 : 1 ≤ a := by omega
    have haB : a ≤ ⌊Real.sqrt p⌋ := by omega
    refine ⟨by simpa using ha1.trans haB, fun j => ?_⟩
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simpa [Matrix.det_fin_one, Matrix.updateCol_self, abs_of_nonneg (zero_le_one.trans ha1)]
      using haB

private lemma fullWidth {p β : ℝ} {n : ℕ}
    (hlh : ⌊β*p⌋ + 1 ≤ ⌈p⌉ - 1) (h : Full n p β) :
    ⌈p⌉ - 1 - (⌊β*p⌋ + 1) ≤ 2 * ⌊Real.sqrt p⌋ := by
  rcases h with ⟨A, i, b, hdet, hbounds⟩
  let l : ℤ := ⌊β*p⌋ + 1
  let u : ℤ := ⌈p⌉ - 1
  let B : ℤ := ⌊Real.sqrt p⌋
  let e : Fin n → ℤ := Pi.single i 1
  let base : Fin n → ℤ := Function.update b i 0
  have hex : ∃ j : Fin n, (A.updateCol j e).det ≠ 0 := by
    by_contra! hz
    have hc : Matrix.cramer A e = 0 := by
      funext j
      exact (Matrix.cramer_apply _ _ _).trans (hz j)
    have hC := Matrix.mulVec_cramer A e
    rw [hc, Matrix.mulVec_zero] at hC
    have h0 := congrFun hC i
    have h0' : (0 : ℤ) = A.det := by simpa [e, Pi.smul_apply, smul_eq_mul] using h0
    exact hdet h0'.symm
  obtain ⟨j, hj⟩ := hex
  let d := (A.updateCol j e).det
  let c := (A.updateCol j base).det
  have hd : d ≠ 0 := hj
  have affine (a : ℤ) : (A.updateCol j (Function.update b i a)).det = a*d + c := by
    have hvec : Function.update b i a = a • e + base := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [e, base, Pi.smul_apply]
      · simp [e, base, hk, Ne.symm hk, Function.update_of_ne]
    rw [hvec, Matrix.det_updateCol_add, Matrix.det_updateCol_smul]
  have hl : |l*d+c| ≤ B := by
    rw [← affine]
    exact (hbounds l ((inputInterval p β l).mpr ⟨le_rfl, hlh⟩)).2 j
  have hu : |u*d+c| ≤ B := by
    rw [← affine]
    exact (hbounds u ((inputInterval p β u).mpr ⟨hlh, le_rfl⟩)).2 j
  change u-l ≤ 2*B
  have hdiff : 0 ≤ u-l := sub_nonneg.mpr hlh
  have hd' : 1 ≤ d ∨ d ≤ -1 := by omega
  obtain ⟨hl₀, hl₁⟩ := abs_le.mp hl
  obtain ⟨hu₀, hu₁⟩ := abs_le.mp hu
  rcases hd' with hp | hn
  · have hm := mul_nonneg hdiff (sub_nonneg.mpr hp)
    nlinarith
  · have hm := mul_nonpos_of_nonneg_of_nonpos hdiff (show d+1 ≤ 0 by omega)
    nlinarith

private lemma fullTwo {p β : ℝ}
    (hl : ⌊β*p⌋ + 1 ≤ ⌈p⌉ - 1) (hB : 1 ≤ ⌊Real.sqrt p⌋)
    (hw : ⌈p⌉ - 1 - (⌊β*p⌋ + 1) ≤ 2 * ⌊Real.sqrt p⌋) : Full 2 p β := by
  let k : ℤ := ⌊β*p⌋ + 1 + ⌊Real.sqrt p⌋
  let A : Mat 2 := !![1, k; 0, 1]
  let b : Fin 2 → ℤ := ![0, 1]
  have hdet : A.det = 1 := by simp [A, Matrix.det_fin_two_of]
  refine ⟨A, 0, b, by simp [hdet], fun a ha => ⟨by simpa [hdet] using hB, ?_⟩⟩
  have hrange := (inputInterval p β a).mp ha
  have hba : |a-k| ≤ ⌊Real.sqrt p⌋ := by
    rw [abs_le]
    dsimp [k]
    omega
  intro j
  fin_cases j
  · simpa [A, b, Matrix.det_fin_two, Matrix.updateCol_apply] using hba
  · simpa [A, b, Matrix.det_fin_two, Matrix.updateCol_apply] using hB

theorem OMA.solution : type_of% @OMA.S_mo_256366.main := by
  intro p β hp hβ _
  dsimp only
  have hβp : 0 ≤ β*p := mul_nonneg hβ.le hp.le
  have Bpos (hlh : ⌊β*p⌋ + 1 ≤ ⌈p⌉ - 1) : 1 ≤ ⌊Real.sqrt p⌋ := by
    have hfloor : 0 ≤ ⌊β*p⌋ := Int.floor_nonneg.mpr hβp
    have ha : Inputs p β (⌈p⌉ - 1) := (inputInterval p β (⌈p⌉ - 1)).mpr ⟨hlh, le_rfl⟩
    have hza : (1 : ℤ) ≤ ⌈p⌉ - 1 := by omega
    have hra : (1 : ℝ) ≤ ((⌈p⌉ - 1 : ℤ) : ℝ) := by exact_mod_cast hza
    have hsqrt : (1 : ℝ) ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by nlinarith [ha.2])
    exact Int.le_floor.mpr (by simpa using hsqrt)
  refine ⟨⟨?_, ?_⟩, allOrdersOne hβp, fullOne hβp, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    exact smallOfAllOrders hn
  · intro hs
    exact ⟨1, allOrdersOne hβp hs⟩
  · intro hns
    have hlh : ⌊β*p⌋ + 1 ≤ ⌈p⌉ - 1 := le_of_not_gt (fun h => hns (Or.inl h))
    exact ⟨fun ⟨n, h⟩ => fullWidth hlh h, fun hw => ⟨2, fullTwo hlh (Bpos hlh) hw⟩⟩
  · intro hns hw
    have hlh : ⌊β*p⌋ + 1 ≤ ⌈p⌉ - 1 := le_of_not_gt (fun h => hns (Or.inl h))
    exact fullTwo hlh (Bpos hlh) hw
