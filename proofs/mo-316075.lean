import OMAStatements.S_mo_316075
import Mathlib

open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_316075.main := by
  intro X _ μ f R B C hC hf hfi hsub hr hb hvol hlim
  have hle : ∀ n, OMA.S_mo_316075.mean μ f (R n) ≤ C * OMA.S_mo_316075.mean μ f (B n) := by
    intro n
    unfold OMA.S_mo_316075.mean
    have hI : (∫ x in R n, f x ∂μ) ≤ ∫ x in B n, f x ∂μ :=
      setIntegral_mono_set (hfi n) (Eventually.of_forall hf) (Eventually.of_forall (hsub n))
    have hI0 : 0 ≤ ∫ x in R n, f x ∂μ := setIntegral_nonneg_of_ae_restrict
      (Eventually.of_forall hf) |> fun h => h
    have hr' := hr n
    have hb' := hb n
    have hv := hvol n
    rw [mul_div_assoc', div_le_div_iff₀ hr' hb']
    have hB0 : 0 ≤ ∫ x in B n, f x ∂μ := hI0.trans hI
    nlinarith
  have hnn : ∀ n, 0 ≤ OMA.S_mo_316075.mean μ f (R n) := by
    intro n
    unfold OMA.S_mo_316075.mean
    exact div_nonneg (setIntegral_nonneg_of_ae_restrict (Eventually.of_forall hf))
      ENNReal.toReal_nonneg
  have h2 : Tendsto (fun n => C * OMA.S_mo_316075.mean μ f (B n)) atTop (𝓝 0) := by
    simpa using hlim.const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 hnn hle
