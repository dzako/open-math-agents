import OMAStatements.S_mo_435603
import Mathlib

-- First-step recursion: with Q = width + 3 B'(1) + B''(1), Q(cons k s) = Q k + 8c^2 + 8c + 4 + Q s
-- (c = count k), and (8m^3+4m)/3 is superadditive; equality along the path.

namespace OMA.S_mo_435603.Pf

noncomputable def Dn (k : Forest) (z : ℝ) : ℝ := (width k:ℝ)+1+(-1)*(z*branchSum k z)

noncomputable def B1 : Forest → ℝ → ℝ
  | .nil => fun _ => 0
  | .cons k s => fun z =>
      (Dn k z - z * (-(branchSum k z + z * B1 k z))) / Dn k z ^ 2 + B1 s z

noncomputable def B2 : Forest → ℝ → ℝ
  | .nil => fun _ => 0
  | .cons k s => fun z =>
      (-(z * (-(2 * B1 k z + z * B2 k z)) * Dn k z) -
        2 * (-(branchSum k z + z * B1 k z)) * (Dn k z - z * (-(branchSum k z + z * B1 k z)))) /
        Dn k z ^ 3 + B2 s z

theorem val1 : ∀ f : Forest, branchSum f 1 = width f := by
  intro f
  induction f with
  | nil => simp [branchSum, width]
  | cons k s ihk ihs =>
    simp only [branchSum, width, ihk, ihs]
    have : (width k : ℝ) + 1 + (-1) * (1 * (width k : ℝ)) = 1 := by ring
    rw [this]; push_cast; ring

theorem Dn_one (k : Forest) : Dn k 1 = 1 := by
  simp only [Dn, val1]; ring

theorem deriv_ind : ∀ f : Forest, ∃ U : Set ℝ, IsOpen U ∧ (1:ℝ) ∈ U ∧
    ∀ z ∈ U, HasDerivAt (branchSum f) (B1 f z) z ∧ HasDerivAt (B1 f) (B2 f z) z := by
  intro f
  induction f with
  | nil =>
    refine ⟨Set.univ, isOpen_univ, trivial, fun z _ => ⟨?_, ?_⟩⟩
    · show HasDerivAt (fun _ => (0:ℝ)) 0 z; exact hasDerivAt_const z 0
    · show HasDerivAt (fun _ => (0:ℝ)) 0 z; exact hasDerivAt_const z 0
  | cons k s ihk ihs =>
    obtain ⟨Uk, hUk, h1k, hk⟩ := ihk
    obtain ⟨Us, hUs, h1s, hs⟩ := ihs
    have hDn : ∀ z ∈ Uk, HasDerivAt (Dn k) (-(branchSum k z + z * B1 k z)) z := by
      intro z hz
      have := (((hasDerivAt_id z).mul (hk z hz).1).const_mul (-1)).const_add ((width k : ℝ) + 1)
      refine this.congr_deriv ?_
      simp only [id]; ring
    have hcont : ContinuousOn (Dn k) Uk := fun z hz => (hDn z hz).continuousAt.continuousWithinAt
    have hV := hcont.isOpen_inter_preimage hUk (isOpen_compl_singleton (x := (0:ℝ)))
    refine ⟨(Uk ∩ Dn k ⁻¹' {0}ᶜ) ∩ Us, hV.inter hUs, ⟨⟨h1k, ?_⟩, h1s⟩, ?_⟩
    · simp [Dn_one]
    rintro z ⟨⟨hzk, hz0⟩, hzs⟩
    have hD : Dn k z ≠ 0 := hz0
    obtain ⟨hB, hB1⟩ := hk z hzk
    obtain ⟨hBs, hB1s⟩ := hs z hzs
    have hD' := hDn z hzk
    have hDp : HasDerivAt (fun z => -(branchSum k z + z * B1 k z))
        (-(2 * B1 k z + z * B2 k z)) z := by
      have := (hB.add ((hasDerivAt_id z).mul hB1)).neg
      refine this.congr_deriv ?_
      simp only [id]; ring
    constructor
    · show HasDerivAt (fun z => z * (Dn k z)⁻¹ + branchSum s z) _ z
      have := ((hasDerivAt_id z).mul (hD'.inv hD)).add hBs
      refine this.congr_deriv ?_
      simp only [id, B1, Pi.inv_apply]
      field_simp
      ring
    · show HasDerivAt (fun z => (Dn k z - z * (-(branchSum k z + z * B1 k z))) / Dn k z ^ 2
        + B1 s z) _ z
      have hN := hD'.sub ((hasDerivAt_id z).mul hDp)
      have := (hN.div (hD'.pow 2) (pow_ne_zero 2 hD)).add hB1s
      refine this.congr_deriv ?_
      simp only [id, B2, Pi.inv_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
      field_simp
      ring

theorem B1_one : ∀ f : Forest, B1 f 1 = 2 * (count f : ℝ) - width f := by
  intro f
  induction f with
  | nil => simp [B1, count, width]
  | cons k s ihk ihs =>
    simp only [B1, count, width, Dn_one, val1, ihk, ihs]
    push_cast; ring

noncomputable def Q (f : Forest) : ℝ := width f + 3 * B1 f 1 + B2 f 1

theorem Q_nil : Q .nil = 0 := by simp [Q, B1, B2, width]

theorem Q_cons (k s : Forest) :
    Q (.cons k s) = Q k + 8 * (count k : ℝ) ^ 2 + 8 * count k + 4 + Q s := by
  have hk := B1_one k
  have hs := B1_one s
  simp only [Q, B1, B2, width, Dn_one, val1]
  rw [hk, hs]
  push_cast; ring

theorem Q_le : ∀ f : Forest, Q f ≤ (8 * (count f : ℝ) ^ 3 + 4 * count f) / 3 := by
  intro f
  induction f with
  | nil => simp [Q_nil, count]
  | cons k s ihk ihs =>
    rw [Q_cons]
    simp only [count]
    push_cast
    have h1 : (0:ℝ) ≤ count k := Nat.cast_nonneg _
    have h2 : (0:ℝ) ≤ count s := Nat.cast_nonneg _
    nlinarith [mul_nonneg h1 h2, mul_nonneg (mul_nonneg h1 h2) h1, mul_nonneg (mul_nonneg h1 h2) h2]

theorem Q_path : ∀ m : ℕ, Q (path m) = (8 * (m : ℝ) ^ 3 + 4 * m) / 3 := by
  intro m
  induction m with
  | zero => simp [path, Q_nil]
  | succ m ih =>
    simp only [path]
    rw [Q_cons, ih, Q_nil]
    have : count (path m) = m := by
      clear ih
      induction m with
      | zero => rfl
      | succ m ih2 => simp [path, count] at ih2 ⊢; omega
    rw [this]; push_cast; ring

theorem sm_eq (f : Forest) (hw : 0 < width f) : (width f : ℝ) * secondMoment f = Q f := by
  obtain ⟨U, hU, h1, hd⟩ := deriv_ind f
  have hw' : (width f : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  have hG : ∀ z ∈ U, HasDerivAt (returnGen f)
      ((1 / (width f : ℝ)) * (1 * branchSum f z + z * B1 f z)) z := by
    intro z hz
    exact ((hasDerivAt_id z).mul (hd z hz).1).const_mul (1 / (width f : ℝ))
  have hev : deriv (returnGen f) =ᶠ[nhds 1]
      fun z => (1 / (width f : ℝ)) * (1 * branchSum f z + z * B1 f z) :=
    Filter.eventually_of_mem (hU.mem_nhds h1) (fun z hz => (hG z hz).deriv)
  have h2 : HasDerivAt (fun z => (1 / (width f : ℝ)) * (1 * branchSum f z + z * B1 f z))
      ((1 / (width f : ℝ)) * (1 * B1 f 1 + (1 * B1 f 1 + 1 * B2 f 1))) 1 := by
    have := (((hd 1 h1).1.const_mul 1).add ((hasDerivAt_id (1:ℝ)).mul (hd 1 h1).2)).const_mul
      (1 / (width f : ℝ))
    refine this.congr_deriv ?_
    simp only [id]
  unfold secondMoment
  rw [hev.deriv_eq, h2.deriv, (hG 1 h1).deriv, val1, Q]
  field_simp
  ring

end OMA.S_mo_435603.Pf

theorem OMA.solution : type_of% @OMA.S_mo_435603.main := by
  refine ⟨fun f hw => ?_, fun m hm => ?_⟩
  · rw [OMA.S_mo_435603.Pf.sm_eq f hw]; exact OMA.S_mo_435603.Pf.Q_le f
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hw : OMA.S_mo_435603.width (OMA.S_mo_435603.path (m' + 1)) = 1 := by
      simp [OMA.S_mo_435603.path, OMA.S_mo_435603.width]
    have := OMA.S_mo_435603.Pf.sm_eq (OMA.S_mo_435603.path (m' + 1)) (by rw [hw]; norm_num)
    rw [hw, OMA.S_mo_435603.Pf.Q_path] at this
    simpa using this
