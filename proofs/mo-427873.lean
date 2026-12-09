import OMAStatements.S_mo_427873
import Mathlib

open Topology Filter

def OMA.mo427873_S : Set ℝ := {s | s = 0 ∨ ∃ j : ℕ, s = 1 / ((j : ℝ) + 1)}

def OMA.mo427873_X : Set (ℝ × ℝ) :=
  {p | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ s ∈ OMA.mo427873_S, p = (t, t * s)}

theorem OMA.mo427873_star : StarConvex ℝ (0 : ℝ × ℝ) OMA.mo427873_X := by
  intro p hp a b ha hb hab
  obtain ⟨t, ht, s, hs, rfl⟩ := hp
  refine ⟨b * t, ⟨mul_nonneg hb ht.1, ?_⟩, s, hs, ?_⟩
  · have : b ≤ 1 := by linarith
    calc b * t ≤ 1 * 1 := mul_le_mul this ht.2 ht.1 zero_le_one
      _ = 1 := by ring
  · ext <;> simp <;> ring

theorem OMA.mo427873_mem (s : ℝ) (hs : s ∈ OMA.mo427873_S) : ((1 : ℝ), s) ∈ OMA.mo427873_X :=
  ⟨1, ⟨zero_le_one, le_refl _⟩, s, hs, by simp⟩

theorem OMA.mo427873_noc (k j : ℕ) : (2 : ℝ) / (2 * k + 3) ≠ 1 / ((j : ℝ) + 1) := by
  intro h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have : (2 * (j + 1) : ℕ) = 2 * k + 3 := by exact_mod_cast (by linarith : (2 : ℝ) * (j + 1) = 2 * k + 3)
  omega

theorem OMA.solution : type_of% @OMA.S_mo_427873.main := by
  intro P hP hinv
  let X := TopCat.of OMA.mo427873_X
  have hne : (OMA.mo427873_X).Nonempty := ⟨_, OMA.mo427873_mem 0 (Or.inl rfl)⟩
  have hc : ContractibleSpace OMA.mo427873_X := OMA.mo427873_star.contractibleSpace hne
  refine ⟨X, inferInstanceAs (T2Space OMA.mo427873_X), inferInstanceAs (ParacompactSpace OMA.mo427873_X),
    hc, ?_, ?_⟩
  · obtain ⟨e⟩ := hc.hequiv_unit'
    exact hinv (TopCat.of Unit) X e.symm hP
  · let x : X := ⟨(1, 0), OMA.mo427873_mem 0 (Or.inl rfl)⟩
    let y : ℕ → X := fun k => ⟨(1, 1 / ((k : ℝ) + 1)), OMA.mo427873_mem _ (Or.inr ⟨k, rfl⟩)⟩
    let U : Set X := {p | (1 : ℝ) / 2 < (p : ℝ × ℝ).1}
    have hU : IsOpen U := isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)
    refine ⟨x, U, hU, by simp [U, x]; norm_num, ?_⟩
    intro V hV
    have ht : Tendsto y atTop (𝓝 x) := by
      rw [tendsto_subtype_rng]
      exact tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨k, hk⟩ := (ht.eventually (Filter.mem_of_superset hV fun z hz => hz)).exists
    refine ⟨y k, hk, ?_⟩
    rintro ⟨γ, hγ⟩
    let f : unitInterval → ℝ := fun t => ((γ t : ℝ × ℝ)).2 / ((γ t : ℝ × ℝ)).1
    have hpos : ∀ t, (1 : ℝ) / 2 < ((γ t : ℝ × ℝ)).1 := fun t => hγ t
    have hf : Continuous f := by
      apply Continuous.div
      · exact continuous_snd.comp (continuous_subtype_val.comp γ.continuous)
      · exact continuous_fst.comp (continuous_subtype_val.comp γ.continuous)
      · intro t; linarith [hpos t]
    have h0 : f 0 = 0 := by simp [f, x]
    have h1 : f 1 = 1 / ((k : ℝ) + 1) := by simp [f, y]
    have hmem : (2 : ℝ) / (2 * k + 3) ∈ Set.Icc (f 0) (f 1) := by
      rw [h0, h1]
      constructor
      · positivity
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
    obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hf hmem
    obtain ⟨a, ha, s, hs, hats⟩ := (γ t).2
    have ha0 : 0 < a := by
      have := hpos t
      rw [hats] at this
      simp at this; linarith
    have hfs : f t = s := by
      simp only [f, hats]
      field_simp
    rw [hfs] at ht
    rcases hs with hs | ⟨j, hj⟩
    · rw [hs] at ht
      have : (0 : ℝ) < 2 / (2 * k + 3) := by positivity
      linarith
    · exact OMA.mo427873_noc k j (ht.symm.trans hj)
