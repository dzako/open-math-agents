import OMAStatements.S_arxiv_2204_10924
import Mathlib

namespace OMA.S_arxiv_2204_10924

open scoped nonZeroDivisors

private lemma main_proof : ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    [IsFractionRing R A] [Finite (MaximalSpectrum R)] (I : FractionalIdeal R⁰ A),
    IsUnit I ↔ ∃ a : Aˣ, I = FractionalIdeal.spanSingleton R⁰ (a : A) := by
  classical
  intro R A _ _ _ _ _ I
  constructor
  · intro hU
    obtain ⟨u, hu⟩ := hU
    set J : FractionalIdeal R⁰ A := ↑u⁻¹
    have hIJ : I * J = 1 := by
      rw [← hu]
      exact_mod_cast u.mul_inv
    have hJI : J * I = 1 := by rw [mul_comm, hIJ]
    have h1_mem : (1 : A) ∈ (I * J : FractionalIdeal R⁰ A) := by
      rw [hIJ]
      exact FractionalIdeal.one_mem_one R⁰
    have hinj : Function.Injective (algebraMap R A) := IsFractionRing.injective R A
    have hmul_in_R : ∀ x ∈ I, ∀ y ∈ J, ∃ r : R, algebraMap R A r = x * y := by
      intro x hx y hy
      have hxy : x * y ∈ (I * J : FractionalIdeal R⁰ A) := FractionalIdeal.mul_mem_mul hx hy
      rw [hIJ, FractionalIdeal.mem_one_iff] at hxy
      exact hxy
    have h1_sub : (1 : A) ∈ (I : Submodule R A) * (J : Submodule R A) := by
      rw [← FractionalIdeal.coe_mul]
      exact h1_mem
    have h_exists_pair : ∀ 𝔪 : MaximalSpectrum R,
        ∃ x ∈ I, ∃ y ∈ J, ∃ r : R, algebraMap R A r = x * y ∧ r ∉ 𝔪.asIdeal := by
      intro 𝔪
      by_contra hall
      push Not at hall
      have hle : (I : Submodule R A) * (J : Submodule R A) ≤
          Submodule.map (Algebra.linearMap R A) 𝔪.asIdeal := by
        rw [Submodule.mul_le]
        intro x hx y hy
        obtain ⟨r, hr⟩ := hmul_in_R x hx y hy
        have hrmem : r ∈ 𝔪.asIdeal := hall x hx y hy r hr
        exact ⟨r, hrmem, hr⟩
      have h1m : (1 : A) ∈ Submodule.map (Algebra.linearMap R A) 𝔪.asIdeal := hle h1_sub
      obtain ⟨r, hrm, hr1⟩ := h1m
      have hr_eq : r = 1 := hinj (by simpa using hr1)
      subst hr_eq
      exact 𝔪.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ hrm isUnit_one)
    let _ : Fintype (MaximalSpectrum R) := Fintype.ofFinite (MaximalSpectrum R)
    choose x0 hx0 y0 hy0 r0 hr0_eq hr0_nmem using h_exists_pair
    have hsep : ∀ (i j : MaximalSpectrum R), j ≠ i → ∃ s : R, s ∈ j.asIdeal ∧ s ∉ i.asIdeal := by
      intro i j hji
      by_contra hsub
      push Not at hsub
      have hle : j.asIdeal ≤ i.asIdeal := fun s hs => hsub s hs
      have heq : j.asIdeal = i.asIdeal := j.isMaximal.eq_of_le i.isMaximal.ne_top hle
      exact hji (MaximalSpectrum.ext heq)
    choose sep hsep_in hsep_out using hsep
    let c : MaximalSpectrum R → R := fun i =>
      ∏ j ∈ (Finset.univ.erase i).attach, sep i j.1 (Finset.ne_of_mem_erase j.2)
    have hc_not : ∀ i : MaximalSpectrum R, c i ∉ i.asIdeal := by
      intro i
      have hprime : i.asIdeal.IsPrime := i.isMaximal.isPrime
      intro hmem
      obtain ⟨j, _, hj⟩ := hprime.prod_mem_iff.mp hmem
      exact hsep_out i j.1 (Finset.ne_of_mem_erase j.2) hj
    have hc_in : ∀ (i j : MaximalSpectrum R), j ≠ i → c i ∈ j.asIdeal := by
      intro i j hji
      have hmem : (⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩ :
          {k // k ∈ Finset.univ.erase i}) ∈ (Finset.univ.erase i).attach := Finset.mem_attach _ _
      have hdvd : sep i j hji ∣ c i := Finset.dvd_prod_of_mem _ hmem
      exact j.asIdeal.mem_of_dvd hdvd (hsep_in i j hji)
    let y : A := ∑ i : MaximalSpectrum R, algebraMap R A (c i) * y0 i
    have hy_mem : y ∈ J := by
      refine Submodule.sum_mem (J : Submodule R A) fun i _ => ?_
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem (J : Submodule R A) (c i) (hy0 i)
    let K : Ideal R :=
      { carrier := {r : R | ∃ a ∈ I, algebraMap R A r = y * a}
        add_mem' := by
          rintro r1 r2 ⟨a1, ha1, h1⟩ ⟨a2, ha2, h2⟩
          exact ⟨a1 + a2, Submodule.add_mem _ ha1 ha2, by rw [map_add, h1, h2, mul_add]⟩
        zero_mem' := ⟨0, Submodule.zero_mem _, by simp⟩
        smul_mem' := by
          rintro s r ⟨a, ha, hr⟩
          refine ⟨s • a, Submodule.smul_mem _ s ha, ?_⟩
          rw [smul_eq_mul, map_mul, hr, Algebra.smul_def]
          ring }
    have hK_top : K = ⊤ := by
      by_contra hne
      obtain ⟨𝔪, hmax, hKle⟩ := Ideal.exists_le_maximal K hne
      let i0 : MaximalSpectrum R := ⟨𝔪, hmax⟩
      have hterm : ∀ j : MaximalSpectrum R, ∃ t : R, algebraMap R A t = x0 i0 * y0 j :=
        fun j => hmul_in_R (x0 i0) (hx0 i0) (y0 j) (hy0 j)
      choose t ht using hterm
      let w : R := ∑ j : MaximalSpectrum R, c j * t j
      have hw_map : algebraMap R A w = y * x0 i0 := by
        simp only [w, y, map_sum, map_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ht j]
        ring
      have hw_in_K : w ∈ K := ⟨x0 i0, hx0 i0, hw_map⟩
      have hw_in_m : w ∈ i0.asIdeal := hKle hw_in_K
      have hrest : ∑ j ∈ Finset.univ.erase i0, c j * t j ∈ i0.asIdeal := by
        refine i0.asIdeal.sum_mem fun j hj => ?_
        have hji : j ≠ i0 := (Finset.mem_erase.mp hj).1
        have hcin : c j ∈ i0.asIdeal := hc_in j i0 hji.symm
        exact i0.asIdeal.mul_mem_right (t j) hcin
      have hsplit : w = c i0 * t i0 + ∑ j ∈ Finset.univ.erase i0, c j * t j :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
      have hci0_ti0 : c i0 * t i0 ∈ i0.asIdeal := by
        have hsub : c i0 * t i0 = w - ∑ j ∈ Finset.univ.erase i0, c j * t j := by
          rw [hsplit, add_sub_cancel_right]
        rw [hsub]
        exact i0.asIdeal.sub_mem hw_in_m hrest
      have hti0_eq : t i0 = r0 i0 := hinj (by rw [ht i0, hr0_eq i0])
      rw [hti0_eq] at hci0_ti0
      rcases i0.isMaximal.isPrime.mem_or_mem hci0_ti0 with hc_m | hr_m
      · exact hc_not i0 hc_m
      · exact hr0_nmem i0 hr_m
    have h1K : (1 : R) ∈ K := hK_top.symm ▸ Submodule.mem_top
    obtain ⟨a, ha_mem, hya⟩ := h1K
    have hya1 : y * a = 1 := by simpa using hya.symm
    have hau : IsUnit a := isUnit_iff_exists_inv.mpr ⟨y, mul_comm y a ▸ hya1⟩
    obtain ⟨ua, hua⟩ := hau
    refine ⟨ua, ?_⟩
    ext x
    change x ∈ (I : Submodule R A) ↔ x ∈ (FractionalIdeal.spanSingleton R⁰ (ua : A) : Submodule R A)
    rw [FractionalIdeal.coe_spanSingleton]
    constructor
    · intro hx
      obtain ⟨r, hr⟩ := hmul_in_R x hx y hy_mem
      have hxa : x = r • a := by
        rw [Algebra.smul_def, hr]
        calc x = (y * a) * x := by rw [hya1, one_mul]
          _ = (x * y) * a := by ring
      rw [hxa, ← hua]
      exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton _))
    · intro hx
      have hle : Submodule.span R {(ua : A)} ≤ (I : Submodule R A) := by
        rw [Submodule.span_singleton_le_iff_mem, hua]
        exact ha_mem
      exact hle hx
  · rintro ⟨a, rfl⟩
    refine isUnit_iff_exists_inv.mpr ⟨FractionalIdeal.spanSingleton R⁰ ((a⁻¹ : Aˣ) : A), ?_⟩
    rw [FractionalIdeal.spanSingleton_mul_spanSingleton, Units.mul_inv,
      FractionalIdeal.spanSingleton_one]

end OMA.S_arxiv_2204_10924

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_10924.main := OMA.S_arxiv_2204_10924.main_proof
