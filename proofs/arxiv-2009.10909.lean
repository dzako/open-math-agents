import OMAStatements.S_arxiv_2009_10909
import Mathlib

namespace OMA.P_arxiv_2009_10909

open Module OMA.S_arxiv_2009_10909

variable {U W : Type*} [AddCommGroup U] [AddCommGroup W] [Module ℂ U] [Module ℂ W]

/-- Schur lemma: an endomorphism of a stable representation is a scalar. -/
theorem schur [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] [Nontrivial U]
    (a : Fin 2 → U →ₗ[ℂ] W) (b : Fin 2 → W →ₗ[ℂ] U)
    (c : End ℂ U) (d : End ℂ W) (s t : ℝ) (hS : Stable a b c d s t)
    (f : End ℂ U) (g : End ℂ W)
    (hfa : ∀ i x, g (a i x) = a i (f x)) (hfb : ∀ i y, f (b i y) = b i (g y))
    (hc : ∀ x, f (c x) = c (f x)) (hd : ∀ y, g (d y) = d (g y)) :
    ∃ l : ℂ, (∀ x, f x = l • x) ∧ (∀ y, g y = l • y) := by
  obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue f
  obtain ⟨v, hv⟩ := hl.exists_hasEigenvector
  have hfv : f v = l • v := hv.apply_eq_smul
  have hv0 : v ≠ 0 := (Module.End.hasEigenvector_iff.1 hv).2
  set f' : End ℂ U := f - l • LinearMap.id with hf'
  set g' : End ℂ W := g - l • LinearMap.id with hg'
  have f'_apply : ∀ x, f' x = f x - l • x := fun x => by simp [hf']
  have g'_apply : ∀ y, g' y = g y - l • y := fun y => by simp [hg']
  have ha' : ∀ i x, g' (a i x) = a i (f' x) := by
    intro i x; rw [f'_apply, g'_apply, hfa, map_sub, map_smul]
  have hb' : ∀ i y, f' (b i y) = b i (g' y) := by
    intro i y; rw [f'_apply, g'_apply, hfb, map_sub, map_smul]
  have hc' : ∀ x, f' (c x) = c (f' x) := by
    intro x; rw [f'_apply, f'_apply, hc, map_sub, map_smul]
  have hd' : ∀ y, g' (d y) = d (g' y) := by
    intro y; rw [g'_apply, g'_apply, hd, map_sub, map_smul]
  have hkerbot : LinearMap.ker f' ≠ ⊥ := by
    intro h
    apply hv0
    have hm : v ∈ LinearMap.ker f' := by
      rw [LinearMap.mem_ker, f'_apply, hfv, sub_self]
    rw [h] at hm
    exact (Submodule.mem_bot ℂ).1 hm
  have hrangetop : LinearMap.range f' ≠ ⊤ := by
    intro h
    apply hkerbot
    rw [LinearMap.ker_eq_bot]
    exact LinearMap.injective_iff_surjective.2 (LinearMap.range_eq_top.1 h)
  have key : LinearMap.ker f' = ⊤ ∧ LinearMap.ker g' = ⊤ := by
    by_contra hk
    have hk' : LinearMap.range f' ≠ ⊥ ∨ LinearMap.range g' ≠ ⊥ := by
      rw [Ne, LinearMap.range_eq_bot, Ne, LinearMap.range_eq_bot]
      rw [LinearMap.ker_eq_top, LinearMap.ker_eq_top] at hk
      tauto
    have hk2 : LinearMap.ker f' ≠ ⊤ ∨ LinearMap.ker g' ≠ ⊤ := by tauto
    have h1 := hS.2 (LinearMap.ker f') (LinearMap.ker g')
      (by intro i x hx; rw [LinearMap.mem_ker] at hx ⊢; rw [ha', hx, map_zero])
      (by intro i y hy; rw [LinearMap.mem_ker] at hy ⊢; rw [hb', hy, map_zero])
      (by intro x hx; rw [LinearMap.mem_ker] at hx ⊢; rw [hc', hx, map_zero])
      (by intro y hy; rw [LinearMap.mem_ker] at hy ⊢; rw [hd', hy, map_zero])
      (Or.inl hkerbot) hk2
    have h2 := hS.2 (LinearMap.range f') (LinearMap.range g')
      (by
        rintro i x ⟨z, rfl⟩
        exact ⟨a i z, ha' i z⟩)
      (by
        rintro i y ⟨z, rfl⟩
        exact ⟨b i z, hb' i z⟩)
      (by
        rintro x ⟨z, rfl⟩
        exact ⟨c z, hc' z⟩)
      (by
        rintro y ⟨z, rfl⟩
        exact ⟨d z, hd' z⟩)
      hk' (Or.inl hrangetop)
    have e1 := LinearMap.finrank_range_add_finrank_ker f'
    have e2 := LinearMap.finrank_range_add_finrank_ker g'
    have e1' : (finrank ℂ (LinearMap.range f') : ℝ) + finrank ℂ (LinearMap.ker f')
        = finrank ℂ U := by exact_mod_cast e1
    have e2' : (finrank ℂ (LinearMap.range g') : ℝ) + finrank ℂ (LinearMap.ker g')
        = finrank ℂ W := by exact_mod_cast e2
    have h0 := hS.1
    rw [← e1', ← e2'] at h0
    linarith
  refine ⟨l, ?_, ?_⟩
  · intro x
    have hx : x ∈ LinearMap.ker f' := by rw [key.1]; exact Submodule.mem_top
    rw [LinearMap.mem_ker, f'_apply, sub_eq_zero] at hx
    exact hx
  · intro y
    have hy : y ∈ LinearMap.ker g' := by rw [key.2]; exact Submodule.mem_top
    rw [LinearMap.mem_ker, g'_apply, sub_eq_zero] at hy
    exact hy

theorem solution_main : type_of% @OMA.S_arxiv_2009_10909.main := by
  intro U W _ _ _ _ _ _ a b c d s t aba bab ca db hS
  by_cases ha : a = 0
  · exact Or.inr (Or.inl ha)
  by_cases hb : b = 0
  · exact Or.inr (Or.inr hb)
  left
  have hax : ∃ i x, a i x ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext fun i => LinearMap.ext fun x => h i x)
  have hby : ∃ j y, b j y ≠ 0 := by
    by_contra h
    push Not at h
    exact hb (funext fun i => LinearMap.ext fun x => h i x)
  obtain ⟨i0, x0, hx0⟩ := hax
  obtain ⟨j0, y0, hy0⟩ := hby
  have : Nontrivial U := ⟨⟨x0, 0, fun h => hx0 (by rw [h, map_zero])⟩⟩
  have : Nontrivial W := ⟨⟨y0, 0, fun h => hy0 (by rw [h, map_zero])⟩⟩
  have hL : ∀ i j, ∃ l : ℂ, (∀ x, b j (a i x) = l • x) ∧ (∀ y, a i (b j y) = l • y) := by
    intro i j
    exact schur a b c d s t hS ((b j).comp (a i)) ((a i).comp (b j))
      (by intro k x; simp only [LinearMap.comp_apply]; exact aba i j k x)
      (by intro k y; simp only [LinearMap.comp_apply]; exact bab j i k y)
      (by intro x; simp only [LinearMap.comp_apply]; rw [db, ca])
      (by intro y; simp only [LinearMap.comp_apply]; rw [ca, db])
  choose L hL1 hL2 using hL
  have hnU : 0 < finrank ℂ U := Module.finrank_pos
  have hnW : 0 < finrank ℂ W := Module.finrank_pos
  by_cases hz : ∀ i j, L i j = 0
  · exfalso
    -- the common kernel of the b maps
    have ht : t < 0 := by
      set K : Submodule ℂ W := ⨅ k, LinearMap.ker (b k) with hK
      have hmem : ∀ y, y ∈ K ↔ ∀ k, b k y = 0 := by
        intro y; rw [hK, Submodule.mem_iInf]; simp only [LinearMap.mem_ker]
      have hKne : K ≠ ⊥ := by
        intro h
        apply hx0
        have : a i0 x0 ∈ K := by
          rw [hmem]; intro k; rw [hL1 i0 k, hz, zero_smul]
        rw [h] at this
        exact (Submodule.mem_bot ℂ).1 this
      have h1 := hS.2 ⊥ K
        (by intro i x hx; rw [(Submodule.mem_bot ℂ).1 hx, map_zero]; exact K.zero_mem)
        (by intro i y hy; rw [(hmem y).1 hy i]; exact Submodule.zero_mem _)
        (by intro x hx; rw [(Submodule.mem_bot ℂ).1 hx, map_zero]; exact Submodule.zero_mem _)
        (by intro y hy; rw [hmem] at hy ⊢; intro k; rw [← db, hy k, map_zero])
        (Or.inr hKne) (Or.inl bot_ne_top)
      have hKpos : 0 < finrank ℂ K :=
        Nat.pos_of_ne_zero (fun h0 => hKne (Submodule.finrank_eq_zero.1 h0))
      simp only [finrank_bot, Nat.cast_zero, mul_zero, zero_add] at h1
      have hKpos' : (0 : ℝ) < finrank ℂ K := by exact_mod_cast hKpos
      nlinarith
    have hs : s < 0 := by
      set K : Submodule ℂ U := ⨅ k, LinearMap.ker (a k) with hK
      have hmem : ∀ x, x ∈ K ↔ ∀ k, a k x = 0 := by
        intro x; rw [hK, Submodule.mem_iInf]; simp only [LinearMap.mem_ker]
      have hKne : K ≠ ⊥ := by
        intro h
        apply hy0
        have : b j0 y0 ∈ K := by
          rw [hmem]; intro k; rw [hL2 k j0, hz, zero_smul]
        rw [h] at this
        exact (Submodule.mem_bot ℂ).1 this
      have h1 := hS.2 K ⊥
        (by intro i x hx; rw [(hmem x).1 hx i]; exact Submodule.zero_mem _)
        (by intro i y hy; rw [(Submodule.mem_bot ℂ).1 hy, map_zero]; exact K.zero_mem)
        (by intro x hx; rw [hmem] at hx ⊢; intro k; rw [← ca, hx k, map_zero])
        (by intro y hy; rw [(Submodule.mem_bot ℂ).1 hy, map_zero]; exact Submodule.zero_mem _)
        (Or.inl hKne) (Or.inr bot_ne_top)
      have hKpos : 0 < finrank ℂ K :=
        Nat.pos_of_ne_zero (fun h0 => hKne (Submodule.finrank_eq_zero.1 h0))
      simp only [finrank_bot, Nat.cast_zero, mul_zero, add_zero] at h1
      have hKpos' : (0 : ℝ) < finrank ℂ K := by exact_mod_cast hKpos
      nlinarith
    have h0 := hS.1
    have hnU' : (0 : ℝ) < finrank ℂ U := by exact_mod_cast hnU
    have hnW' : (0 : ℝ) < finrank ℂ W := by exact_mod_cast hnW
    nlinarith
  · push Not at hz
    obtain ⟨i, j, hij⟩ := hz
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue c
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hcv : c v = μ • v := hv.apply_eq_smul
    have hv0 : v ≠ 0 := (Module.End.hasEigenvector_iff.1 hv).2
    have haiv : a i v ≠ 0 := by
      intro h
      have h1 := hL1 i j v
      rw [h, map_zero] at h1
      exact hv0 ((smul_eq_zero.1 h1.symm).resolve_left hij)
    have hinjA : Function.Injective (a i) := by
      intro x x' hxx
      have h1 := congrArg (b j) hxx
      rw [hL1, hL1] at h1
      exact smul_right_injective U hij h1
    have hinjB : Function.Injective (b j) := by
      intro y y' hyy
      have h1 := congrArg (a i) hyy
      rw [hL2, hL2] at h1
      exact smul_right_injective W hij h1
    have hnm : finrank ℂ U = finrank ℂ W :=
      le_antisymm (LinearMap.finrank_le_finrank_of_injective hinjA)
        (LinearMap.finrank_le_finrank_of_injective hinjB)
    have hak : ∀ k, a k v = (L i j)⁻¹ • (L k j • a i v) := by
      intro k
      have h : L i j • a k v = L k j • a i v := by
        rw [← map_smul, ← hL1 i j v, hL2 k j]
      rw [← h, smul_smul, inv_mul_cancel₀ hij, one_smul]
    set P : Submodule ℂ U := ℂ ∙ v with hP
    set Q : Submodule ℂ W := ℂ ∙ a i v with hQ
    have hvP : v ∈ P := Submodule.mem_span_singleton_self v
    have hvQ : a i v ∈ Q := Submodule.mem_span_singleton_self (a i v)
    have hPr : finrank ℂ P = 1 := finrank_span_singleton hv0
    have hQr : finrank ℂ Q = 1 := finrank_span_singleton haiv
    by_contra hne
    have hPQ : P ≠ ⊤ ∨ Q ≠ ⊤ := by
      by_contra h
      push Not at h
      apply hne
      constructor
      · rw [← hPr, h.1, finrank_top]
      · rw [← hQr, h.2, finrank_top]
    have hPne : P ≠ ⊥ := by
      intro h
      rw [h] at hvP
      exact hv0 ((Submodule.mem_bot ℂ).1 hvP)
    have h1 := hS.2 P Q
      (by
        intro k x hx
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
        rw [map_smul, hak]
        exact Q.smul_mem _ (Q.smul_mem _ (Q.smul_mem _ hvQ)))
      (by
        intro k y hy
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
        rw [map_smul, hL1]
        exact P.smul_mem _ (P.smul_mem _ hvP))
      (by
        intro x hx
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
        rw [map_smul, hcv]
        exact P.smul_mem _ (P.smul_mem _ hvP))
      (by
        intro y hy
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
        rw [map_smul, ca, hcv, map_smul]
        exact Q.smul_mem _ (Q.smul_mem _ hvQ))
      (Or.inl hPne) hPQ
    rw [hPr, hQr] at h1
    have h0 := hS.1
    rw [hnm] at h0
    have hnW' : (0 : ℝ) < finrank ℂ W := by exact_mod_cast hnW
    nlinarith

end OMA.P_arxiv_2009_10909

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_10909.main :=
  OMA.P_arxiv_2009_10909.solution_main
