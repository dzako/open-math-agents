import OMAStatements.S_mo_125096
import Mathlib

namespace OMA.X125096

theorem sum_aux1 (d : ℕ) (f : Fin d → ℝ) (a b : ℝ) :
    ∑ i, (f i - a) / b = ((∑ i, f i) - d * a) / b := by
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  simp

theorem sum_aux2 (d : ℕ) (c : Fin d → ℝ) (a b : ℝ) :
    ∑ j, (a * c j + b * ∑ i, c i) = a * (∑ i, c i) + d * b * (∑ i, c i) := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp
  ring

noncomputable def E (d : ℕ) (t : ℝ) (ht : 1 - t ≠ 0) (hr : 1 - t + t * d ≠ 0) :
    (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) where
  toFun v := fun i => (v i - t / (1 - t + t * d) * ∑ j, v j) / (1 - t)
  map_add' v w := by
    funext i
    simp only [Pi.add_apply]
    rw [Finset.sum_add_distrib]
    ring
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← Finset.mul_sum]
    ring
  invFun c := fun j => (1 - t) * c j + t * ∑ i, c i
  left_inv v := by
    funext j
    simp only
    rw [sum_aux1]
    field_simp
    ring
  right_inv c := by
    funext j
    simp only
    rw [sum_aux2]
    field_simp
    ring

theorem E_apply (d : ℕ) (t : ℝ) (ht : 1 - t ≠ 0) (hr : 1 - t + t * d ≠ 0) (v : Fin d → ℝ) (i : Fin d) :
    E d t ht hr v i = (v i - t / (1 - t + t * d) * ∑ j, v j) / (1 - t) := rfl

theorem E_symm_apply (d : ℕ) (t : ℝ) (ht : 1 - t ≠ 0) (hr : 1 - t + t * d ≠ 0) (c : Fin d → ℝ)
    (j : Fin d) : (E d t ht hr).symm c j = (1 - t) * c j + t * ∑ i, c i := rfl

theorem pt (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |x - y| ≤ (1 - 2 * y) * x + y := by
  rw [abs_le]
  constructor <;> nlinarith

theorem construct (d : ℕ) (hd : 2 ≤ d) :
    ∃ (b : Module.Basis (Fin d) ℝ (Fin d → ℝ)) (w : ℝ),
      w < (d : ℝ) ∧ (∀ i j, 0 ≤ b i j ∧ b i j ≤ 1) ∧
      ∀ v : Fin d → ℝ, (∀ j, 0 ≤ v j ∧ v j ≤ 1) →
        ∑ i : Fin d, |b.repr v i| ≤ w := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set t : ℝ := 1 / (4 * d) with htdef
  have ht0 : 0 < t := by rw [htdef]; positivity
  have htd : t * d = 1 / 4 := by rw [htdef]; field_simp
  have ht1 : t ≤ 1 / 8 := by
    rw [htdef, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h1t : (0 : ℝ) < 1 - t := by linarith
  set r : ℝ := 1 - t + t * d with hrdef
  have hr1 : 1 < r := by nlinarith
  have hr0 : 0 < r := by linarith
  let e := E d t h1t.ne' hr0.ne'
  refine ⟨Module.Basis.ofEquivFun e, d / r, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hr0]
    nlinarith
  · intro i j
    rw [Module.Basis.coe_ofEquivFun]
    simp only [e, E_symm_apply]
    by_cases hij : i = j
    · subst hij
      simp
      first | done | (constructor <;> linarith)
    · simp [Pi.single_apply, Ne.symm hij]
      constructor <;> linarith
  · intro v hv
    simp only [Module.Basis.ofEquivFun_repr_apply, e, E_apply]
    set S := ∑ j, v j with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg (fun j _ => (hv j).1)
    have hSd : S ≤ d := by
      have : S ≤ ∑ _j : Fin d, (1 : ℝ) := Finset.sum_le_sum (fun j _ => (hv j).2)
      simpa using this
    set y := t / r * S with hy
    have hyr : y * r = t * S := by rw [hy]; field_simp
    have hy0 : 0 ≤ y := by positivity
    have hy1 : y ≤ 1 := by
      have : y * r ≤ 1 * r := by rw [hyr]; nlinarith
      exact le_of_mul_le_mul_right this hr0
    have step1 : ∀ i, |(v i - y) / (1 - t)| ≤ ((1 - 2 * y) * v i + y) / (1 - t) := by
      intro i
      rw [abs_div, abs_of_pos h1t]
      exact div_le_div_of_nonneg_right (pt _ _ (hv i).1 (hv i).2 hy0 hy1) h1t.le
    calc ∑ i, |(v i - y) / (1 - t)| ≤ ∑ i, ((1 - 2 * y) * v i + y) / (1 - t) :=
          Finset.sum_le_sum (fun i _ => step1 i)
      _ = ((1 - 2 * y) * S + d * y) / (1 - t) := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp [hS]
      _ ≤ d / r := by
          rw [div_le_div_iff₀ h1t hr0]
          have hexp : ((1 - 2 * y) * S + d * y) * r = S * r - 2 * (y * r) * S + d * (y * r) := by ring
          rw [hexp, hyr, hrdef]
          nlinarith [mul_nonneg (sub_nonneg.mpr hSd) (show 0 ≤ 1 - t - 2 * t * S by nlinarith)]

theorem no_one (b : Module.Basis (Fin 1) ℝ (Fin 1 → ℝ)) (w : ℝ) (hw : w < 1)
    (hb : ∀ i j, 0 ≤ b i j ∧ b i j ≤ 1)
    (hv : ∀ v : Fin 1 → ℝ, (∀ j, 0 ≤ v j ∧ v j ≤ 1) → ∑ i : Fin 1, |b.repr v i| ≤ w) : False := by
  have h1 := hv (fun _ => 1) (fun _ => ⟨by norm_num, le_refl _⟩)
  have h2 := congrFun (b.sum_repr (fun _ => 1)) 0
  simp only [Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul] at h1 h2
  obtain ⟨hb0, hb1⟩ := hb 0 0
  set c := b.repr (fun _ => (1 : ℝ)) 0
  have hc : 1 ≤ c := by
    by_contra hlt
    push Not at hlt
    rcases le_or_gt 0 c with hc0 | hc0
    · nlinarith [mul_le_mul_of_nonneg_left hb1 hc0]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hc0.le hb0]
  have := le_abs_self c
  linarith

end OMA.X125096

theorem OMA.solution : type_of% @OMA.S_mo_125096.main := by
  intro d hd
  constructor
  · exact OMA.X125096.construct d
  · rintro ⟨b, w, hw, hb, hv⟩
    by_contra hlt
    have h1 : d = 1 := by omega
    subst h1
    exact OMA.X125096.no_one b w (by simpa using hw) hb hv
