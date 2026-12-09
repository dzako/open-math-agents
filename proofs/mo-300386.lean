import OMAStatements.S_mo_300386

/-!
# Proof of `mo-300386` (Kostant slice transversality `g = g_e ⊕ [x, g]`)

Given a finite-dimensional complex semisimple Lie algebra `L`, an `sl₂`-triple `(h, e, f)` with
`e` regular (`finrank ℂ (ker (ad e)) = rank ℂ L`), and `x ∈ f + ker (ad e)`:
1. `L` has nondegenerate Killing form (`LieAlgebra.HasTrivialRadical.instIsKilling ℂ L`).
2. Using `ad h` generalized eigenspaces and `IsSl2Triple.HasPrimitiveVectorWith.exists_nat`,
   we prove `(ad e).range ⊓ (ad f).ker = ⊥`, and then `(ad e).range ⊓ (ad x).ker = ⊥` by
   taking a minimal real-part generalized `ad h`-weight of a nonzero vector in the intersection.
3. Killing-form duality gives `(ad e).ker ⊔ (ad x).range = ⊤`.
4. Regularity of a generic element `y` (`engel ℂ y` is an abelian Cartan subalgebra, so
   `finrank (ad y).ker = rank L`) together with polynomial minor / `polyCharpoly` perturbation
   along `x + t • (y - x)` yields `rank ℂ L ≤ finrank ℂ (ad x).ker`, hence
   `finrank (ad e).ker + finrank (ad x).range ≤ finrank L`, establishing `IsCompl`.
-/

section Helpers

open LieAlgebra Module

private lemma mem_maxGenEigenspace_lie {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (h : L) (c μ : ℂ) {a v : L}
    (ha : a ∈ (ad ℂ L h).maxGenEigenspace c)
    (hv : v ∈ (ad ℂ L h).maxGenEigenspace μ) :
    ⁅a, v⁆ ∈ (ad ℂ L h).maxGenEigenspace (μ + c) := by
  rw [Module.End.mem_maxGenEigenspace] at ha hv ⊢
  rcases ha with ⟨k₁, hk₁⟩
  rcases hv with ⟨k₂, hk₂⟩
  have hmain : ∀ m k₁ k₂ (a v : L),
      (((ad ℂ L h - c • (1 : Module.End ℂ L)) ^ k₁) a = 0) →
      (((ad ℂ L h - μ • (1 : Module.End ℂ L)) ^ k₂) v = 0) →
      k₁ + k₂ ≤ m →
      (((ad ℂ L h - (μ + c) • (1 : Module.End ℂ L)) ^ m) ⁅a, v⁆ = 0) := by
    intro m
    induction m with
    | zero =>
      intro k₁ k₂ a v ha hv hle
      have hk10 : k₁ = 0 := by omega
      subst hk10
      simp only [pow_zero, Module.End.one_apply] at ha
      simp [ha]
    | succ m ih =>
      intro k₁ k₂ a v ha hv hle
      cases k₁ with
      | zero =>
        simp only [pow_zero, Module.End.one_apply] at ha
        simp [ha]
      | succ k₁ =>
        cases k₂ with
        | zero =>
          simp only [pow_zero, Module.End.one_apply] at hv
          simp [hv]
        | succ k₂ =>
          have hstep : (ad ℂ L h - (μ + c) • 1) ⁅a, v⁆ =
              ⁅(ad ℂ L h - c • 1) a, v⁆ + ⁅a, (ad ℂ L h - μ • 1) v⁆ := by
            simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
              ad_apply, lie_sub, sub_lie, lie_smul, smul_lie, lie_lie]
            rw [add_smul]
            abel
          rw [pow_succ, Module.End.mul_apply, hstep, map_add]
          have h1 : ((ad ℂ L h - (μ + c) • 1) ^ m) ⁅(ad ℂ L h - c • 1) a, v⁆ = 0 := by
            apply ih k₁ (k₂ + 1) _ v
            · simpa [pow_succ] using ha
            · exact hv
            · omega
          have h2 : ((ad ℂ L h - (μ + c) • 1) ^ m) ⁅a, (ad ℂ L h - μ • 1) v⁆ = 0 := by
            apply ih (k₁ + 1) k₂ a _
            · exact ha
            · simpa [pow_succ] using hv
            · omega
          rw [h1, h2, add_zero]
  exact ⟨k₁ + k₂, hmain (k₁ + k₂) k₁ k₂ a v hk₁ hk₂ le_rfl⟩

private lemma eq_zero_of_sum_mem_maxGenEigenspace {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (H : Module.End ℂ L) (s : Finset ℂ) (g : ℂ → L)
    (hg : ∀ μ ∈ s, g μ ∈ H.maxGenEigenspace μ)
    (hsum : ∑ μ ∈ s, g μ = 0) :
    ∀ μ ∈ s, g μ = 0 := by
  intro μ hμ
  have hind : iSupIndep H.maxGenEigenspace := Module.End.independent_maxGenEigenspace H
  have hdisj : Disjoint (H.maxGenEigenspace μ) (⨆ ν ≠ μ, H.maxGenEigenspace ν) :=
    (iSupIndep_def.mp hind) μ
  have hmem1 : g μ ∈ H.maxGenEigenspace μ := hg μ hμ
  have hneg : g μ = - ∑ ν ∈ s.erase μ, g ν := by
    have hsplit := Finset.add_sum_erase s g hμ
    rw [hsum] at hsplit
    exact eq_neg_of_add_eq_zero_left hsplit
  have hmem2 : g μ ∈ ⨆ ν ≠ μ, H.maxGenEigenspace ν := by
    rw [hneg]
    apply Submodule.neg_mem
    apply Submodule.sum_mem
    intro ν hν
    rw [Finset.mem_erase] at hν
    exact Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem hν.1 (hg ν hν.2))
  exact Submodule.disjoint_def.mp hdisj (g μ) hmem1 hmem2

private lemma range_e_inf_ker_f_eq_bot {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [Module.Finite ℂ L] {h e f : L} (ht : IsSl2Triple h e f) :
    (LinearMap.range (ad ℂ L e) ⊓ LinearMap.ker (ad ℂ L f) : Submodule ℂ L) = ⊥ := by
  by_contra hne
  let E := ad ℂ L e
  let F := ad ℂ L f
  let H := ad ℂ L h
  let S : Submodule ℂ L := LinearMap.range E ⊓ LinearMap.ker F
  have hS_ne : S ≠ ⊥ := hne
  have hS_inv : ∀ v ∈ S, H v ∈ S := by
    intro v hv
    rcases hv with ⟨⟨u, hu⟩, hFv⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker] at hFv
    refine ⟨⟨2 • u + H u, ?_⟩, ?_⟩
    · simp only [E, ad_apply, map_add, map_nsmul] at hu ⊢
      have hhe : ⁅h, e⁆ = 2 • e := ht.lie_h_e_nsmul
      rw [← hu]
      simp only [H, ad_apply]
      have hj : ⁅h, ⁅e, u⁆⁆ = ⁅⁅h, e⁆, u⁆ + ⁅e, ⁅h, u⁆⁆ := leibniz_lie h e u
      rw [hj, hhe, nsmul_lie]
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, F, H, ad_apply] at hFv ⊢
      have hj : ⁅f, ⁅h, v⁆⁆ = ⁅⁅f, h⁆, v⁆ + ⁅h, ⁅f, v⁆⁆ := leibniz_lie f h v
      have hfh : ⁅f, h⁆ = 2 • f := by
        rw [← lie_skew f h, ht.lie_h_f_nsmul, neg_neg]
      rw [hj, hfh, hFv, lie_zero, add_zero, nsmul_lie, hFv, smul_zero]
  let H_S : Module.End ℂ S := H.restrict hS_inv
  have hNontriv : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS_ne
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue H_S
  rw [Module.End.hasEigenvalue_iff] at hμ
  obtain ⟨⟨v, hvS⟩, hv_eig, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  have hv0 : v ≠ 0 := by
    intro h0
    apply hv_ne
    ext
    exact h0
  have hHv : ⁅h, v⁆ = μ • v := by
    have := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv_eig)
    simpa [H_S, H] using this
  have hFv : ⁅f, v⁆ = 0 := by
    have := hvS.2
    simpa [F] using this
  have hprim : ht.symm.HasPrimitiveVectorWith v (-μ) :=
    { ne_zero := hv0
      lie_e := hFv
      lie_h := by
        simp only [neg_lie, hHv, neg_smul] }
  obtain ⟨n, hn⟩ := hprim.exists_nat (R := ℂ)
  have hμ_eq : μ = -(n : ℂ) := by
    linear_combination -hn
  obtain ⟨w', hw'⟩ := hvS.1
  have hw'_mem : w' ∈ ⨆ ν, H.maxGenEigenspace ν := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top]
    trivial
  obtain ⟨cw, hcw_mem, hcw_sum⟩ := Submodule.mem_iSup_iff_exists_finsupp _ _ |>.mp hw'_mem
  let w : L := cw (-((n : ℂ) + 2))
  have hw_mem : w ∈ H.maxGenEigenspace (-((n : ℂ) + 2)) := hcw_mem _
  have he_mem : e ∈ H.maxGenEigenspace 2 := by
    apply Module.End.eigenspace_le_maxGenEigenspace
    rw [Module.End.mem_eigenspace_iff]
    change ⁅h, e⁆ = (2 : ℂ) • e
    rw [ht.lie_h_e_nsmul, two_smul, two_smul]
  have hv_mem : v ∈ H.maxGenEigenspace (-(n : ℂ)) := by
    apply Module.End.eigenspace_le_maxGenEigenspace
    rw [Module.End.mem_eigenspace_iff, ← hμ_eq]
    exact hHv
  have hew_eq_v : ⁅e, w⁆ = v := by
    let s := insert (-((n : ℂ) + 2)) cw.support
    have hsum_w' : ∑ ν ∈ s, cw ν = w' := by
      rw [← hcw_sum, Finsupp.sum]
      exact (Finset.sum_subset (Finset.subset_insert _ _) fun ν _ hν => by
        simp [Finsupp.notMem_support_iff.mp hν]).symm
    have hEsum : (∑ ν ∈ s, ⁅e, cw ν⁆) - v = 0 := by
      have h1 : ∑ ν ∈ s, ⁅e, cw ν⁆ = ⁅e, w'⁆ := by
        rw [← lie_sum, hsum_w']
      rw [h1]
      have hw'e : ⁅e, w'⁆ = v := hw'
      rw [hw'e, sub_self]
    let g : ℂ → L := fun α =>
      if α = -(n : ℂ) then ⁅e, w⁆ - v else ⁅e, cw (α - 2)⁆
    let t := s.image (fun ν => ν + 2)
    have hts : -(n : ℂ) ∈ t := by
      rw [Finset.mem_image]
      refine ⟨-((n : ℂ) + 2), Finset.mem_insert_self _ _, ?_⟩
      ring
    have hg_mem : ∀ α ∈ t, g α ∈ H.maxGenEigenspace α := by
      intro α hα
      by_cases hα0 : α = -(n : ℂ)
      · subst hα0
        simp only [g, ↓reduceIte]
        have h1 : ⁅e, w⁆ ∈ H.maxGenEigenspace (-(n : ℂ)) := by
          have := mem_maxGenEigenspace_lie h 2 (-((n : ℂ) + 2)) he_mem hw_mem
          rwa [show -((n : ℂ) + 2) + 2 = -(n : ℂ) by ring] at this
        exact Submodule.sub_mem _ h1 hv_mem
      · simp only [g, hα0, ↓reduceIte]
        have := mem_maxGenEigenspace_lie h 2 (α - 2) he_mem (hcw_mem (α - 2))
        rwa [show α - 2 + 2 = α by ring] at this
    have hg_sum : ∑ α ∈ t, g α = 0 := by
      have hsplit := Finset.add_sum_erase t g hts
      have hg0 : g (-(n : ℂ)) = ⁅e, w⁆ - v := by simp [g]
      have herase : ∑ α ∈ t.erase (-(n : ℂ)), g α =
          ∑ ν ∈ s.erase (-((n : ℂ) + 2)), ⁅e, cw ν⁆ := by
        refine Finset.sum_bij (fun α _ => α - 2) ?_ ?_ ?_ ?_
        · intro α hα
          rw [Finset.mem_erase] at hα ⊢
          rcases hα with ⟨hne, hmem⟩
          rw [Finset.mem_image] at hmem
          rcases hmem with ⟨ν, hνs, rfl⟩
          refine ⟨?_, ?_⟩
          · intro heq
            apply hne
            rw [sub_eq_iff_eq_add] at heq
            rw [heq]; ring
          · simpa using hνs
        · intro α₁ _ α₂ _ h
          linear_combination h
        · intro ν hν
          rw [Finset.mem_erase] at hν
          refine ⟨ν + 2, Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr ⟨ν, hν.2, rfl⟩⟩, ?_⟩
          · intro heq
            apply hν.1
            linear_combination heq
          · ring
        · intro α hα
          rw [Finset.mem_erase] at hα
          simp [g, hα.1]
      rw [hg0, herase] at hsplit
      have hjoin : ⁅e, w⁆ - v + ∑ ν ∈ s.erase (-((n : ℂ) + 2)), ⁅e, cw ν⁆ =
          (∑ ν ∈ s, ⁅e, cw ν⁆) - v := by
        have hs1 := Finset.add_sum_erase s (fun ν => ⁅e, cw ν⁆) (Finset.mem_insert_self _ _)
        dsimp only [w]
        rw [← hs1]
        abel
      rw [← hsplit, hjoin, hEsum]
    have h0 := eq_zero_of_sum_mem_maxGenEigenspace H t g hg_mem hg_sum (-(n : ℂ)) hts
    simp only [g, ↓reduceIte] at h0
    exact sub_eq_zero.mp h0
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hv0
    rw [← hew_eq_v, h0, lie_zero]
  have hEF : ∀ j : ℕ, 1 ≤ j →
      ⁅e, (F ^ j) w⁆ = (j : ℂ) • (H ((F ^ (j - 1)) w) + ((j - 1 : ℕ) : ℂ) • (F ^ (j - 1)) w) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      simp only [pow_one, Nat.sub_self, pow_zero, Module.End.one_apply, Nat.cast_one,
        one_smul, Nat.cast_zero, zero_smul, add_zero]
      have hjc : ⁅e, ⁅f, w⁆⁆ = ⁅⁅e, f⁆, w⁆ + ⁅f, ⁅e, w⁆⁆ := leibniz_lie e f w
      change ⁅e, ⁅f, w⁆⁆ = ⁅h, w⁆
      rw [hjc, ht.lie_e_f, hew_eq_v, hFv, add_zero]
    | succ j hj ih =>
      have h1 : (j + 1 - 1 : ℕ) = j := by omega
      rw [h1, pow_succ', Module.End.mul_apply]
      change ⁅e, ⁅f, (F ^ j) w⁆⁆ = _
      have hjc : ⁅e, ⁅f, (F ^ j) w⁆⁆ = ⁅⁅e, f⁆, (F ^ j) w⁆ + ⁅f, ⁅e, (F ^ j) w⁆⁆ :=
        leibniz_lie e f ((F ^ j) w)
      rw [hjc, ht.lie_e_f, ih]
      have hj_sub : (j - 1 + 1 : ℕ) = j := by omega
      have hF_pow : ⁅f, (F ^ (j - 1)) w⁆ = (F ^ j) w := by
        rw [← hj_sub, pow_succ', Module.End.mul_apply]
        rfl
      have hFH : ⁅f, H ((F ^ (j - 1)) w)⁆ = H ((F ^ j) w) + (2 : ℂ) • (F ^ j) w := by
        have hfh : ⁅f, h⁆ = 2 • f := by
          rw [← lie_skew f h, ht.lie_h_f_nsmul, neg_neg]
        change ⁅f, ⁅h, (F ^ (j - 1)) w⁆⁆ = ⁅h, (F ^ j) w⁆ + (2 : ℂ) • (F ^ j) w
        rw [leibniz_lie f h ((F ^ (j - 1)) w), hfh, nsmul_lie, hF_pow]
        simp only [two_smul]
        abel
      rw [lie_smul, lie_add, lie_smul, hFH, hF_pow]
      change H ((F ^ j) w) + (j : ℂ) • (H ((F ^ j) w) + (2 : ℂ) • (F ^ j) w +
        ((j - 1 : ℕ) : ℂ) • (F ^ j) w) =
        ((j + 1 : ℕ) : ℂ) • (H ((F ^ j) w) + (j : ℂ) • (F ^ j) w)
      have hj_cast : ((j - 1 : ℕ) : ℂ) = (j : ℂ) - 1 := by
        rw [Nat.cast_sub hj, Nat.cast_one]
      rw [hj_cast]
      simp only [Nat.cast_add, Nat.cast_one]
      match_scalars <;> ring
  have hF_mem : ∀ j : ℕ, (F ^ j) w ∈ H.maxGenEigenspace (-((n : ℂ) + 2) - 2 * (j : ℂ)) := by
    intro j
    induction j with
    | zero => simpa using hw_mem
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply]
      have hf_mem : f ∈ H.maxGenEigenspace (-2) := by
        apply Module.End.eigenspace_le_maxGenEigenspace
        rw [Module.End.mem_eigenspace_iff]
        change ⁅h, f⁆ = (-2 : ℂ) • f
        rw [ht.lie_h_f_nsmul]
        simp only [neg_smul, two_smul]
      have hstep := mem_maxGenEigenspace_lie h (-2) (-((n : ℂ) + 2) - 2 * (j : ℂ)) hf_mem ih
      have hscalar : -((n : ℂ) + 2) - 2 * (j : ℂ) + (-2) = -((n : ℂ) + 2) - 2 * ((j + 1 : ℕ) : ℂ) := by
        push_cast; ring
      rw [hscalar] at hstep
      exact hstep
  have hF_nil : ∃ k : ℕ, (F ^ k) w = 0 := by
    by_contra hne_all
    push Not at hne_all
    let N := Module.finrank ℂ L + 1
    have hind : LinearIndependent ℂ (fun i : Fin N => (F ^ (i : ℕ)) w) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      let g : ℂ → L := fun α =>
        if hα : ∃ j : Fin N, α = -((n : ℂ) + 2) - 2 * (j : ℕ) then
          c hα.choose • (F ^ (hα.choose : ℕ)) w
        else 0
      let s : Finset ℂ := Finset.univ.image (fun j : Fin N => -((n : ℂ) + 2) - 2 * (j : ℕ))
      have hinj : Function.Injective (fun j : Fin N => -((n : ℂ) + 2) - 2 * ((j : ℕ) : ℂ)) := by
        intro j₁ j₂ heq
        apply Fin.ext
        have hnat : ((j₁ : ℕ) : ℂ) = ((j₂ : ℕ) : ℂ) := by linear_combination -heq / 2
        exact Nat.cast_injective hnat
      have hg_mem : ∀ α ∈ s, g α ∈ H.maxGenEigenspace α := by
        intro α hα
        rw [Finset.mem_image] at hα
        rcases hα with ⟨j, _, rfl⟩
        have hex : ∃ j' : Fin N, -((n : ℂ) + 2) - 2 * (j : ℕ) = -((n : ℂ) + 2) - 2 * (j' : ℕ) :=
          ⟨j, rfl⟩
        simp only [g, dif_pos hex]
        have hjeq : hex.choose = j := hinj hex.choose_spec.symm
        rw [hjeq]
        exact Submodule.smul_mem _ _ (hF_mem (j : ℕ))
      have hg_sum : ∑ α ∈ s, g α = 0 := by
        rw [Finset.sum_image (fun j₁ _ j₂ _ heq => hinj heq)]
        convert hc using 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hex : ∃ j' : Fin N, -((n : ℂ) + 2) - 2 * (j : ℕ) = -((n : ℂ) + 2) - 2 * (j' : ℕ) :=
          ⟨j, rfl⟩
        simp only [g, dif_pos hex, hinj hex.choose_spec.symm]
      have hi_mem : -((n : ℂ) + 2) - 2 * ((i : ℕ) : ℂ) ∈ s :=
        Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have hzero := eq_zero_of_sum_mem_maxGenEigenspace H s g hg_mem hg_sum _ hi_mem
      have hex : ∃ j' : Fin N, -((n : ℂ) + 2) - 2 * (i : ℕ) = -((n : ℂ) + 2) - 2 * (j' : ℕ) :=
        ⟨i, rfl⟩
      simp only [g, dif_pos hex, hinj hex.choose_spec.symm] at hzero
      rcases smul_eq_zero.mp hzero with hc0 | hw0
      · exact hc0
      · exact absurd hw0 (hne_all (i : ℕ))
    have hcard := hind.fintype_card_le_finrank
    simp only [Fintype.card_fin, N] at hcard
    omega
  classical
  let k := Nat.find hF_nil
  have hk_spec : (F ^ k) w = 0 := Nat.find_spec hF_nil
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq, pow_zero, Module.End.one_apply] at hk_spec
    exact hw_ne hk_spec
  let u₀ : L := (F ^ (k - 1)) w
  have hu₀_ne : u₀ ≠ 0 := Nat.find_min hF_nil (by omega : k - 1 < k)
  have hEu₀ := hEF k hk_pos
  rw [hk_spec, lie_zero] at hEu₀
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hHu₀ : H u₀ + ((k - 1 : ℕ) : ℂ) • u₀ = 0 :=
    (smul_eq_zero.mp hEu₀.symm).resolve_left hk_ne
  have hHu₀_eq : H u₀ = -((k - 1 : ℕ) : ℂ) • u₀ := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hHu₀
  have hu₀_mem1 : u₀ ∈ H.maxGenEigenspace (-((k - 1 : ℕ) : ℂ)) := by
    apply Module.End.eigenspace_le_maxGenEigenspace
    rw [Module.End.mem_eigenspace_iff]
    exact hHu₀_eq
  have hu₀_mem2 : u₀ ∈ H.maxGenEigenspace (-((n : ℂ) + 2) - 2 * ((k - 1 : ℕ) : ℂ)) :=
    hF_mem (k - 1)
  have hdisj := (iSupIndep_def.mp (Module.End.independent_maxGenEigenspace H)) (-((k - 1 : ℕ) : ℂ))
  have hne_ev : -((k - 1 : ℕ) : ℂ) ≠ -((n : ℂ) + 2) - 2 * ((k - 1 : ℕ) : ℂ) := by
    intro heq
    have hsum_zero : ((n : ℂ) + ((k - 1 : ℕ) : ℂ) + 2) = 0 := by
      calc (n : ℂ) + ((k - 1 : ℕ) : ℂ) + 2
        _ = (-((n : ℂ) + 2) - 2 * ((k - 1 : ℕ) : ℂ)) * (-1) + (-((k - 1 : ℕ) : ℂ)) := by ring
        _ = (-((k - 1 : ℕ) : ℂ)) * (-1) + (-((k - 1 : ℕ) : ℂ)) := by rw [← heq]
        _ = 0 := by ring
    have hre := congrArg Complex.re hsum_zero
    have hre2 : (2 : ℂ).re = 2 := rfl
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re, hre2] at hre
    linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n,
              show (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) from Nat.cast_nonneg (k - 1)]
  have hu₀_le : u₀ ∈ ⨆ ν ≠ -((k - 1 : ℕ) : ℂ), H.maxGenEigenspace ν :=
    Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hne_ev.symm hu₀_mem2)
  exact hu₀_ne (Submodule.disjoint_def.mp hdisj u₀ hu₀_mem1 hu₀_le)

private lemma sum_ite_add_mem {L : Type*} [AddCommMonoid L]
    (A B S : Finset ℂ) (φ : ℂ → ℂ → L)
    (hS : ∀ ν ∈ A, ∀ μ ∈ B, μ + ν ∈ S) :
    ∑ α ∈ S, ∑ ν ∈ A, ∑ μ ∈ B, (if μ + ν = α then φ ν μ else 0) =
      ∑ ν ∈ A, ∑ μ ∈ B, φ ν μ := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν hν => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [Finset.sum_eq_single (μ + ν)]
  · simp
  · intro α _ hne
    simp [Ne.symm hne]
  · intro hnot
    exfalso
    exact hnot (hS ν hν μ hμ)

private lemma range_e_inf_ker_x_eq_bot {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [Module.Finite ℂ L] {h e f x : L} (ht : IsSl2Triple h e f)
    (hx : x - f ∈ (ad ℂ L e).ker) :
    (LinearMap.range (ad ℂ L e) ⊓ LinearMap.ker (ad ℂ L x) : Submodule ℂ L) = ⊥ := by
  by_contra hne
  let E := ad ℂ L e
  let F := ad ℂ L f
  let H := ad ℂ L h
  let z : L := x - f
  have hz_ker : E z = 0 := by simpa [E, z] using hx
  have hz_mem : z ∈ ⨆ ν, H.maxGenEigenspace ν := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top]; trivial
  obtain ⟨cz, hcz_mem, hcz_sum⟩ := Submodule.mem_iSup_iff_exists_finsupp _ _ |>.mp hz_mem
  have hcz_ker : ∀ ν ∈ cz.support, E (cz ν) = 0 := by
    have hEcz : ∑ ν ∈ cz.support, ⁅e, cz ν⁆ = 0 := by
      have hsum_cz : ∑ ν ∈ cz.support, cz ν = z := hcz_sum
      rw [← lie_sum, hsum_cz]
      exact hz_ker
    let tz := cz.support.image (fun ν => ν + 2)
    have hinj2 : Function.Injective (fun ν : ℂ => ν + 2) := fun _ _ h => by linear_combination h
    let gz : ℂ → L := fun α => ⁅e, cz (α - 2)⁆
    have he_mem : e ∈ H.maxGenEigenspace 2 := by
      apply Module.End.eigenspace_le_maxGenEigenspace
      rw [Module.End.mem_eigenspace_iff]
      change ⁅h, e⁆ = (2 : ℂ) • e
      rw [ht.lie_h_e_nsmul, two_smul, two_smul]
    have hgz_mem : ∀ α ∈ tz, gz α ∈ H.maxGenEigenspace α := by
      intro α _
      have := mem_maxGenEigenspace_lie h 2 (α - 2) he_mem (hcz_mem (α - 2))
      rwa [show α - 2 + 2 = α by ring] at this
    have hgz_sum : ∑ α ∈ tz, gz α = 0 := by
      rw [Finset.sum_image (fun a _ b _ h => hinj2 h)]
      simpa [gz] using hEcz
    intro ν hν
    have h0 := eq_zero_of_sum_mem_maxGenEigenspace H tz gz hgz_mem hgz_sum (ν + 2)
      (Finset.mem_image_of_mem _ hν)
    simpa [gz, E] using h0
  have hcz_nat : ∀ ν ∈ cz.support, ∃ n : ℕ, ν = (n : ℂ) := by
    intro ν hν
    let K : Submodule ℂ L := E.ker ⊓ H.maxGenEigenspace ν
    have hK_ne : K ≠ ⊥ := by
      intro hbot
      have hmem : cz ν ∈ K := ⟨hcz_ker ν hν, hcz_mem ν⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact Finsupp.mem_support_iff.mp hν hmem
    have hK_inv : ∀ v ∈ K, H v ∈ K := by
      intro v hv
      have hh_mem : h ∈ H.maxGenEigenspace 0 := by
        apply Module.End.eigenspace_le_maxGenEigenspace
        rw [Module.End.mem_eigenspace_iff]
        change ⁅h, h⁆ = (0 : ℂ) • h
        rw [lie_self, zero_smul]
      refine ⟨?_, ?_⟩
      · simp only [SetLike.mem_coe, LinearMap.mem_ker]
        have hEv : ⁅e, v⁆ = 0 := hv.1
        change ⁅e, ⁅h, v⁆⁆ = 0
        have hj : ⁅h, ⁅e, v⁆⁆ = ⁅⁅h, e⁆, v⁆ + ⁅e, ⁅h, v⁆⁆ := leibniz_lie h e v
        rw [hEv, lie_zero, ht.lie_h_e_nsmul, nsmul_lie, hEv, smul_zero, zero_add] at hj
        exact hj.symm
      · have h0 := mem_maxGenEigenspace_lie h 0 ν hh_mem hv.2
        rwa [add_zero] at h0
    have hNontriv : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr hK_ne
    obtain ⟨lam₀, hlam₀⟩ := Module.End.exists_eigenvalue (H.restrict hK_inv)
    rw [Module.End.hasEigenvalue_iff] at hlam₀
    obtain ⟨⟨w, hwK⟩, hw_eig, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hlam₀
    have hw0 : w ≠ 0 := fun h0 => hw_ne (Subtype.ext h0)
    have hHw : ⁅h, w⁆ = lam₀ • w := by
      have := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw_eig)
      simpa [H] using this
    have hEw : ⁅e, w⁆ = 0 := hwK.1
    have hw_eig_mem : w ∈ H.maxGenEigenspace lam₀ := by
      apply Module.End.eigenspace_le_maxGenEigenspace
      rw [Module.End.mem_eigenspace_iff]
      exact hHw
    have hlam_eq_ν : lam₀ = ν := by
      by_contra hne
      have hdisj := (iSupIndep_def.mp (Module.End.independent_maxGenEigenspace H)) lam₀
      have hw_sup : w ∈ ⨆ α ≠ lam₀, H.maxGenEigenspace α :=
        Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem (Ne.symm hne) hwK.2)
      exact hw0 (Submodule.disjoint_def.mp hdisj w hw_eig_mem hw_sup)
    rw [← hlam_eq_ν]
    have hprim : ht.HasPrimitiveVectorWith w lam₀ :=
      { ne_zero := hw0
        lie_e := hEw
        lie_h := hHw }
    exact hprim.exists_nat (R := ℂ)
  obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hy_E : y ∈ LinearMap.range E := hy_mem.1
  have hy_x : ⁅x, y⁆ = 0 := by simpa using hy_mem.2
  have hy_top : y ∈ ⨆ ν, H.maxGenEigenspace ν := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top]; trivial
  obtain ⟨cy, hcy_mem, hcy_sum⟩ := Submodule.mem_iSup_iff_exists_finsupp _ _ |>.mp hy_top
  have hcy_supp : cy.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hy_ne
    rw [← hcy_sum, Finsupp.sum, hemp, Finset.sum_empty]
  obtain ⟨μ₀, hμ₀_mem, hμ₀_min⟩ := cy.support.exists_min_image Complex.re hcy_supp
  have hf_mem : f ∈ H.maxGenEigenspace (-2) := by
    apply Module.End.eigenspace_le_maxGenEigenspace
    rw [Module.End.mem_eigenspace_iff]
    change ⁅h, f⁆ = (-2 : ℂ) • f
    rw [ht.lie_h_f_nsmul]
    simp only [neg_smul, two_smul]
  have hxy_eq : ⁅f, y⁆ + ⁅z, y⁆ = 0 := by
    have hx_split : x = f + z := by simp [z]
    rw [hx_split, add_lie] at hy_x
    exact hy_x
  have hFy₀ : ⁅f, cy μ₀⁆ = 0 := by
    have hexpand : ∑ μ ∈ cy.support, ⁅f, cy μ⁆ +
        ∑ ν ∈ cz.support, ∑ μ ∈ cy.support, ⁅cz ν, cy μ⁆ = 0 := by
      have h1 : ∑ μ ∈ cy.support, ⁅f, cy μ⁆ = ⁅f, y⁆ := by
        rw [← lie_sum]; exact congrArg (fun t => ⁅f, t⁆) hcy_sum
      have h2 : ∑ ν ∈ cz.support, ∑ μ ∈ cy.support, ⁅cz ν, cy μ⁆ = ⁅z, y⁆ := by
        calc ∑ ν ∈ cz.support, ∑ μ ∈ cy.support, ⁅cz ν, cy μ⁆
          _ = ∑ ν ∈ cz.support, ⁅cz ν, y⁆ := by
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [← lie_sum]; exact congrArg (fun t => ⁅cz ν, t⁆) hcy_sum
          _ = ⁅z, y⁆ := by
            rw [← sum_lie]; exact congrArg (fun t => ⁅t, y⁆) hcz_sum
      rw [h1, h2]
      exact hxy_eq
    let S_all : Finset ℂ :=
      (cy.support.image (fun μ => μ - 2)) ∪
      (cz.support.biUnion fun ν => cy.support.image fun μ => μ + ν)
    let g : ℂ → L := fun α =>
      (if α + 2 ∈ cy.support then ⁅f, cy (α + 2)⁆ else 0) +
      ∑ ν ∈ cz.support, ∑ μ ∈ cy.support, if μ + ν = α then ⁅cz ν, cy μ⁆ else 0
    have hg_mem : ∀ α ∈ S_all, g α ∈ H.maxGenEigenspace α := by
      intro α _
      apply Submodule.add_mem
      · split_ifs with h_in
        · have ht1 := mem_maxGenEigenspace_lie h (-2) (α + 2) hf_mem (hcy_mem (α + 2))
          rw [show α + 2 + (-2) = α by ring] at ht1
          exact ht1
        · exact Submodule.zero_mem _
      · apply Submodule.sum_mem; intro ν _
        apply Submodule.sum_mem; intro μ _
        split_ifs with heq
        · have ht2 := mem_maxGenEigenspace_lie h ν μ (hcz_mem ν) (hcy_mem μ)
          rw [heq] at ht2
          exact ht2
        · exact Submodule.zero_mem _
    have hg_sum : ∑ α ∈ S_all, g α = 0 := by
      rw [Finset.sum_add_distrib]
      have hA : ∑ α ∈ S_all, (if α + 2 ∈ cy.support then ⁅f, cy (α + 2)⁆ else 0) =
          ∑ μ ∈ cy.support, ⁅f, cy μ⁆ := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun α _ => α + 2) ?_ ?_ ?_ ?_
        · intro α hα; exact (Finset.mem_filter.mp hα).2
        · intro α₁ _ α₂ _ h; linear_combination h
        · intro μ hμ
          refine ⟨μ - 2, Finset.mem_filter.mpr ⟨Finset.mem_union_left _
            (Finset.mem_image_of_mem _ hμ), by simpa using hμ⟩, by ring⟩
        · intro _ _; rfl
      have hB : ∑ α ∈ S_all, ∑ ν ∈ cz.support, ∑ μ ∈ cy.support,
            (if μ + ν = α then ⁅cz ν, cy μ⁆ else 0) =
          ∑ ν ∈ cz.support, ∑ μ ∈ cy.support, ⁅cz ν, cy μ⁆ :=
        sum_ite_add_mem cz.support cy.support S_all (fun ν μ => ⁅cz ν, cy μ⁆) fun ν hν μ hμ =>
          Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨ν, hν, Finset.mem_image_of_mem _ hμ⟩)
      rw [hA, hB, hexpand]
    have hμ_in_S : μ₀ - 2 ∈ S_all :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hμ₀_mem)
    have h0 := eq_zero_of_sum_mem_maxGenEigenspace H S_all g hg_mem hg_sum (μ₀ - 2) hμ_in_S
    have hg_at : g (μ₀ - 2) = ⁅f, cy μ₀⁆ := by
      dsimp only [g]
      have h1 : (μ₀ - 2) + 2 = μ₀ := by ring
      rw [h1, if_pos hμ₀_mem]
      have h2 : ∑ ν ∈ cz.support, ∑ μ ∈ cy.support,
          (if μ + ν = μ₀ - 2 then ⁅cz ν, cy μ⁆ else 0) = 0 := by
        apply Finset.sum_eq_zero; intro ν hν
        apply Finset.sum_eq_zero; intro μ hμ
        obtain ⟨n, hn⟩ := hcz_nat ν hν
        have hne : μ + ν ≠ μ₀ - 2 := by
          intro heq
          have hre := congrArg Complex.re heq
          rw [hn] at hre
          have hre2 : (2 : ℂ).re = 2 := rfl
          simp only [Complex.add_re, Complex.natCast_re, Complex.sub_re, hre2] at hre
          have := hμ₀_min μ hμ
          linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
        simp [hne]
      rw [h2, add_zero]
    rw [hg_at] at h0
    exact h0
  have hy₀_E : cy μ₀ ∈ LinearMap.range E := by
    obtain ⟨w, hw⟩ := hy_E
    have hw_mem : w ∈ ⨆ ν, H.maxGenEigenspace ν := by
      rw [Module.End.iSup_maxGenEigenspace_eq_top]; trivial
    obtain ⟨cw, hcw_mem, hcw_sum⟩ := Submodule.mem_iSup_iff_exists_finsupp _ _ |>.mp hw_mem
    let S_w := cw.support ∪ cy.support.image (fun μ => μ - 2)
    let T_w := S_w.image (fun ν => ν + 2)
    have hsum_cw : ∑ ν ∈ S_w, cw ν = w := by
      rw [← hcw_sum, Finsupp.sum]
      refine (Finset.sum_subset Finset.subset_union_left ?_).symm
      intro ν _ hν
      simp [Finsupp.notMem_support_iff.mp hν]
    have hsum_cy : ∑ μ ∈ T_w, (if μ ∈ cy.support then cy μ else 0) = y := by
      rw [← hcy_sum, Finsupp.sum, ← Finset.sum_filter]
      refine Finset.sum_bij (fun μ _ => μ) ?_ ?_ ?_ ?_
      · intro μ hμ; exact (Finset.mem_filter.mp hμ).2
      · intro _ _ _ _ h; exact h
      · intro μ hμ
        refine ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
          ⟨μ - 2, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hμ), by ring⟩, hμ⟩, rfl⟩
      · intro _ _; rfl
    have he_mem : e ∈ H.maxGenEigenspace 2 := by
      apply Module.End.eigenspace_le_maxGenEigenspace
      rw [Module.End.mem_eigenspace_iff]
      change ⁅h, e⁆ = (2 : ℂ) • e
      rw [ht.lie_h_e_nsmul, two_smul, two_smul]
    let d : ℂ → L := fun α => ⁅e, cw (α - 2)⁆ - (if α ∈ cy.support then cy α else 0)
    have hd_mem : ∀ α ∈ T_w, d α ∈ H.maxGenEigenspace α := by
      intro α _
      apply Submodule.sub_mem
      · have := mem_maxGenEigenspace_lie h 2 (α - 2) he_mem (hcw_mem (α - 2))
        rwa [show α - 2 + 2 = α by ring] at this
      · split_ifs with h
        · exact hcy_mem α
        · exact Submodule.zero_mem _
    have hd_sum : ∑ α ∈ T_w, d α = 0 := by
      rw [Finset.sum_sub_distrib, hsum_cy, Finset.sum_image (fun a _ b _ h => by linear_combination h)]
      have hEcw : ∑ x ∈ S_w, ⁅e, cw (x + 2 - 2)⁆ = y := by
        have h1 : (fun x : ℂ => ⁅e, cw (x + 2 - 2)⁆) = (fun x => ⁅e, cw x⁆) := by
          ext x; ring_nf
        rw [h1, ← lie_sum, hsum_cw]
        exact hw
      rw [hEcw, sub_self]
    have hμ_in_T : μ₀ ∈ T_w :=
      Finset.mem_image.mpr ⟨μ₀ - 2, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hμ₀_mem),
        by ring⟩
    have h0 := eq_zero_of_sum_mem_maxGenEigenspace H T_w d hd_mem hd_sum μ₀ hμ_in_T
    simp only [d, if_pos hμ₀_mem] at h0
    refine ⟨cw (μ₀ - 2), ?_⟩
    exact sub_eq_zero.mp h0
  have hy₀_in : cy μ₀ ∈ LinearMap.range E ⊓ LinearMap.ker F := ⟨hy₀_E, hFy₀⟩
  have hbot := range_e_inf_ker_f_eq_bot ht
  rw [hbot, Submodule.mem_bot] at hy₀_in
  exact (Finsupp.mem_support_iff.mp hμ₀_mem) hy₀_in

private lemma ker_e_sup_range_x_eq_top {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [Module.Finite ℂ L] [Module.Free ℂ L] [IsSemisimple ℂ L] {h e f x : L}
    (ht : IsSl2Triple h e f) (hx : x - f ∈ (ad ℂ L e).ker) :
    (ad ℂ L e).ker ⊔ LinearMap.range (ad ℂ L x) = ⊤ := by
  by_contra hne
  let : LieAlgebra.IsKilling ℂ L := LieAlgebra.HasTrivialRadical.instIsKilling ℂ L
  let S : Submodule ℂ L := (ad ℂ L e).ker ⊔ LinearMap.range (ad ℂ L x)
  have hNontriv : Nontrivial (L ⧸ S) := Submodule.Quotient.nontrivial_iff.mpr hne
  obtain ⟨u, hu_ne⟩ := exists_ne (0 : L ⧸ S)
  let bq := Module.finBasis ℂ (L ⧸ S)
  have hcoord : ∃ i, bq.repr u i ≠ 0 := by
    by_contra hAll
    push Not at hAll
    apply hu_ne
    rw [← bq.repr.injective.eq_iff, map_zero]
    ext i
    exact hAll i
  obtain ⟨i₀, hi₀⟩ := hcoord
  let φ : Module.Dual ℂ L := (bq.coord i₀).comp S.mkQ
  have hφ_ne : φ ≠ 0 := by
    obtain ⟨u₀, rfl⟩ := Submodule.mkQ_surjective S u
    intro h0
    have := LinearMap.congr_fun h0 u₀
    simp only [φ, LinearMap.comp_apply, Module.Basis.coord_apply, LinearMap.zero_apply] at this
    exact hi₀ this
  have hφ_S : ∀ s ∈ S, φ s = 0 := by
    intro s hs
    simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hs,
      map_zero]
  let κ : L →ₗ[ℂ] Module.Dual ℂ L := killingForm ℂ L
  have hκ_inj : LinearMap.ker κ = ⊥ := LieAlgebra.IsKilling.ker_killingForm_eq_bot ℂ L
  have hκ_surj : LinearMap.range κ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := LinearMap.finrank_range_add_finrank_ker κ
    rw [hκ_inj, finrank_bot, add_zero] at h1
    rw [h1, Subspace.dual_finrank_eq]
  obtain ⟨y, hy_eq⟩ := Submodule.eq_top_iff'.mp hκ_surj φ
  have hy_ne : y ≠ 0 := by
    intro h0
    apply hφ_ne
    rw [← hy_eq, h0, map_zero]
  have hy_ker_x : y ∈ (ad ℂ L x).ker := by
    rw [LinearMap.mem_ker]
    have hky : ⁅x, y⁆ ∈ LinearMap.ker κ := by
      rw [LinearMap.mem_ker]
      ext v
      have h1 : κ ⁅x, y⁆ v = - κ ⁅y, x⁆ v := by
        rw [← lie_skew x y, map_neg, LinearMap.neg_apply]
      have h2 : κ ⁅y, x⁆ v = κ y ⁅x, v⁆ := LieModule.traceForm_apply_lie_apply ℂ L L y x v
      have h3 : κ y ⁅x, v⁆ = φ ⁅x, v⁆ := by rw [hy_eq]
      have h4 : φ ⁅x, v⁆ = 0 := hφ_S ⁅x, v⁆ (Submodule.mem_sup_right ⟨v, rfl⟩)
      simp [h1, h2, h3, h4]
    rw [hκ_inj, Submodule.mem_bot] at hky
    exact hky
  have hy_range_e : y ∈ LinearMap.range (ad ℂ L e) := by
    let W : Submodule ℂ (Module.Dual ℂ L) := ((ad ℂ L e).ker).map κ
    have hW_fin : Module.finrank ℂ W = Module.finrank ℂ (ad ℂ L e).ker := by
      have h_inj : Function.Injective κ := LinearMap.ker_eq_bot.mp hκ_inj
      have hr : W = LinearMap.range (κ.domRestrict (ad ℂ L e).ker) := by
        ext ψ
        simp [W, Submodule.mem_map]
      rw [hr, LinearMap.finrank_range_of_inj (fun a b hab => Subtype.ext (h_inj hab))]
    have hW_co : Module.finrank ℂ W + Module.finrank ℂ (Submodule.dualCoannihilator W) =
        Module.finrank ℂ L :=
      Subspace.finrank_add_finrank_dualCoannihilator_eq W
    have he_rk := LinearMap.finrank_range_add_finrank_ker (ad ℂ L e)
    have hE_le : LinearMap.range (ad ℂ L e) ≤ Submodule.dualCoannihilator W := by
      rintro _ ⟨t, rfl⟩
      rw [Submodule.mem_dualCoannihilator]
      rintro ψ ⟨w, hw, rfl⟩
      have hw_e : ⁅e, w⁆ = 0 := hw
      have h1 : κ w ⁅e, t⁆ = κ ⁅w, e⁆ t := (LieModule.traceForm_apply_lie_apply ℂ L L w e t).symm
      change κ w ⁅e, t⁆ = 0
      rw [h1, ← lie_skew w e, hw_e, neg_zero, map_zero, LinearMap.zero_apply]
    have hfin_eq : Module.finrank ℂ (Submodule.dualCoannihilator W) =
        Module.finrank ℂ (LinearMap.range (ad ℂ L e)) := by
      omega
    have heq_sub : LinearMap.range (ad ℂ L e) = Submodule.dualCoannihilator W :=
      Submodule.eq_of_le_of_finrank_eq hE_le hfin_eq.symm
    rw [heq_sub, Submodule.mem_dualCoannihilator]
    rintro ψ ⟨w, hw, rfl⟩
    rw [LieModule.traceForm_comm, hy_eq]
    exact hφ_S w (Submodule.mem_sup_left hw)
  have hy_in : y ∈ LinearMap.range (ad ℂ L e) ⊓ LinearMap.ker (ad ℂ L x) := ⟨hy_range_e, hy_ker_x⟩
  rw [range_e_inf_ker_x_eq_bot ht hx, Submodule.mem_bot] at hy_in
  exact hy_ne hy_in

private lemma engel_cartan_of_isRegular {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [Module.Finite ℂ L] [Module.Free ℂ L] {y : L} (hy : IsRegular ℂ y) :
    (LieSubalgebra.engel ℂ y).IsCartanSubalgebra := by
  let U : LieSubalgebra ℂ L := LieSubalgebra.engel ℂ y
  let S_type := {x : LieSubalgebra ℂ L | ∃ u ∈ U, LieSubalgebra.engel ℂ u = x}
  let E : S_type := ⟨LieSubalgebra.engel ℂ y, ⟨y, LieSubalgebra.self_mem_engel ℂ y, rfl⟩⟩
  have hE_min : IsMin E := by
    intro F hFE
    rcases F with ⟨F_alg, ⟨z, _, hzF⟩⟩
    subst hzF
    have hle : LieSubalgebra.engel ℂ z ≤ LieSubalgebra.engel ℂ y := hFE
    have hrk_z : LieAlgebra.rank ℂ L ≤ Module.finrank ℂ (LieSubalgebra.engel ℂ z) :=
      LieAlgebra.rank_le_finrank_engel ℂ z
    have hrk_y : Module.finrank ℂ (LieSubalgebra.engel ℂ y) = LieAlgebra.rank ℂ L :=
      (LieAlgebra.isRegular_iff_finrank_engel_eq_rank ℂ y).mp hy
    have hfin_le : Module.finrank ℂ (LieSubalgebra.engel ℂ y) ≤
        Module.finrank ℂ (LieSubalgebra.engel ℂ z) := by omega
    have heq : (LieSubalgebra.engel ℂ z : Submodule ℂ L) =
        (LieSubalgebra.engel ℂ y : Submodule ℂ L) :=
      Submodule.eq_of_le_of_finrank_le hle hfin_le
    have hsub : LieSubalgebra.engel ℂ z = LieSubalgebra.engel ℂ y := by
      ext w
      exact SetLike.ext_iff.mp heq w
    change LieSubalgebra.engel ℂ y ≤ LieSubalgebra.engel ℂ z
    rw [hsub]
  have hcard : (Module.finrank ℂ L : Cardinal) ≤ Cardinal.mk ℂ :=
    (Cardinal.natCast_lt_aleph0).le.trans (Cardinal.aleph0_le_mk ℂ)
  have hbot : IsBot E :=
    LieAlgebra.engel_isBot_of_isMin hcard U E le_rfl hE_min
  have hforall : ∀ z ∈ LieSubalgebra.engel ℂ y, LieSubalgebra.engel ℂ y ≤ LieSubalgebra.engel ℂ z := by
    intro z hz
    exact hbot ⟨LieSubalgebra.engel ℂ z, ⟨z, hz, rfl⟩⟩
  exact
    { nilpotent := LieSubalgebra.isNilpotent_of_forall_le_engel _ hforall
      self_normalizing := LieSubalgebra.normalizer_eq_self_of_engel_le _ y le_rfl }

private lemma finrank_ker_ad_eq_rank_of_isRegular {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [Module.Finite ℂ L] [Module.Free ℂ L] [IsSemisimple ℂ L] {y : L} (hy : IsRegular ℂ y) :
    Module.finrank ℂ (ad ℂ L y).ker = LieAlgebra.rank ℂ L := by
  have : LieAlgebra.IsKilling ℂ L := LieAlgebra.HasTrivialRadical.instIsKilling ℂ L
  have : (LieSubalgebra.engel ℂ y).IsCartanSubalgebra := engel_cartan_of_isRegular hy
  have habel : LieModule.IsTrivial (LieSubalgebra.engel ℂ y) (LieSubalgebra.engel ℂ y) :=
    LieAlgebra.IsKilling.instIsLieAbelianOfIsCartanSubalgebra ℂ L (LieSubalgebra.engel ℂ y)
  have hker_eq : (ad ℂ L y).ker = (LieSubalgebra.engel ℂ y).toLieSubmodule := by
    ext v
    constructor
    · intro hv
      rw [LinearMap.mem_ker] at hv
      change ⁅y, v⁆ = 0 at hv
      change v ∈ LieSubalgebra.engel ℂ y
      rw [LieSubalgebra.mem_engel_iff]
      exact ⟨1, by simpa using hv⟩
    · intro hv
      change v ∈ LieSubalgebra.engel ℂ y at hv
      rw [LinearMap.mem_ker]
      have hy_mem : y ∈ LieSubalgebra.engel ℂ y := LieSubalgebra.self_mem_engel ℂ y
      have hcomm : ⁅(⟨y, hy_mem⟩ : LieSubalgebra.engel ℂ y),
          (⟨v, hv⟩ : LieSubalgebra.engel ℂ y)⁆ = 0 :=
        habel.trivial ⟨y, hy_mem⟩ ⟨v, hv⟩
      exact congrArg Subtype.val hcomm
  rw [hker_eq]
  exact (LieAlgebra.isRegular_iff_finrank_engel_eq_rank ℂ y).mp hy

private lemma rank_le_finrank_ker_ad {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [Module.Finite ℂ L] [Module.Free ℂ L] [IsSemisimple ℂ L] (x : L) :
    LieAlgebra.rank ℂ L ≤ Module.finrank ℂ (ad ℂ L x).ker := by
  by_contra hlt
  push Not at hlt
  obtain ⟨y, hy_reg⟩ := LieAlgebra.exists_isRegular ℂ L
  let r := LieAlgebra.rank ℂ L
  let k := Module.finrank ℂ (LinearMap.range (ad ℂ L x))
  have hr_le : r ≤ Module.finrank ℂ L := by
    change LieAlgebra.rank ℂ L ≤ Module.finrank ℂ L
    rw [← (LieAlgebra.isRegular_iff_finrank_engel_eq_rank ℂ y).mp hy_reg]
    exact Submodule.finrank_le _
  have hrk_x := LinearMap.finrank_range_add_finrank_ker (ad ℂ L x)
  have hk_gt : Module.finrank ℂ L - r < k := by dsimp [r, k] at hr_le hrk_x ⊢; omega
  let bx := Module.finBasis ℂ (LinearMap.range (ad ℂ L x))
  have hv_ex : ∀ j : Fin k, ∃ u : L, (ad ℂ L x) u = (bx j).1 := fun j => (bx j).2
  choose v hv using hv_ex
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl (LinearMap.range (ad ℂ L x))
  let proj := Submodule.projectionOnto _ _ hST
  let φ : Fin k → Module.Dual ℂ L := fun i => (bx.coord i).comp proj
  have hφ_id : ∀ i j : Fin k, φ i ((ad ℂ L x) (v j)) = if i = j then 1 else 0 := by
    intro i j
    simp only [φ, LinearMap.comp_apply, hv, proj]
    have hp : Submodule.projectionOnto (LinearMap.range (ad ℂ L x)) T hST (bx j).1 = bx j :=
      Submodule.projectionOnto_apply_left hST (bx j)
    rw [hp, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  let A : Matrix (Fin k) (Fin k) (Polynomial ℂ) :=
    fun i j => Polynomial.C (φ i ((ad ℂ L x) (v j))) +
      Polynomial.X * Polynomial.C (φ i ((ad ℂ L (y - x)) (v j)))
  have hA_det0 : Polynomial.eval 0 A.det = 1 := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    have hmap : (Polynomial.evalRingHom 0).mapMatrix A = (1 : Matrix (Fin k) (Fin k) ℂ) := by
      ext i j
      change Polynomial.eval 0 (A i j) = (1 : Matrix (Fin k) (Fin k) ℂ) i j
      simp only [A, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, zero_mul, add_zero, Matrix.one_apply, hφ_id]
    rw [hmap, Matrix.det_one]
  have hA_det_ne : A.det ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hA_det0
    exact zero_ne_one hA_det0
  let bL := Module.finBasis ℂ L
  let P := (((ad ℂ L : L →ₗ[ℂ] Module.End ℂ L).polyCharpoly bL).coeff (LieAlgebra.rank ℂ L))
  let fpoly : Fin (Module.finrank ℂ L) → Polynomial ℂ :=
    fun i => Polynomial.C (bL.repr x i) + Polynomial.X * Polynomial.C (bL.repr (y - x) i)
  let pQ : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C fpoly P
  have hpQ_eval1 : Polynomial.eval 1 pQ = MvPolynomial.eval (⇑(bL.repr y)) P := by
    rw [← Polynomial.coe_evalRingHom]
    change (Polynomial.evalRingHom 1) (MvPolynomial.eval₂ Polynomial.C fpoly P) =
      MvPolynomial.eval₂ (RingHom.id ℂ) (⇑(bL.repr y)) P
    rw [MvPolynomial.hom_eval₂]
    congr 1
    · ext c
      simp
    · ext i
      simp only [fpoly, map_add, map_mul, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Polynomial.eval_X, one_mul]
      have hy_eq : x + (y - x) = y := by abel
      rw [← Finsupp.add_apply, ← map_add, hy_eq]
  have hpQ_ne : pQ ≠ 0 := by
    intro h0
    have hne := (LieAlgebra.isRegular_iff_coeff_polyCharpoly_rank_ne_zero ℂ bL y).mp hy_reg
    rw [h0, Polynomial.eval_zero] at hpQ_eval1
    exact hne hpQ_eval1.symm
  have hprod_ne : A.det * pQ ≠ 0 := mul_ne_zero hA_det_ne hpQ_ne
  obtain ⟨t, ht_notMem⟩ := Infinite.exists_notMem_finset (A.det * pQ).roots.toFinset
  have ht_eval : Polynomial.eval t (A.det * pQ) ≠ 0 := by
    intro h0
    apply ht_notMem
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hprod_ne).mpr h0)
  rw [Polynomial.eval_mul, mul_ne_zero_iff] at ht_eval
  let z := x + t • (y - x)
  have hz_reg : IsRegular ℂ z := by
    rw [LieAlgebra.isRegular_iff_coeff_polyCharpoly_rank_ne_zero ℂ bL z]
    have hev : Polynomial.eval t pQ = MvPolynomial.eval (⇑(bL.repr z)) P := by
      rw [← Polynomial.coe_evalRingHom]
      change (Polynomial.evalRingHom t) (MvPolynomial.eval₂ Polynomial.C fpoly P) =
        MvPolynomial.eval₂ (RingHom.id ℂ) (⇑(bL.repr z)) P
      rw [MvPolynomial.hom_eval₂]
      congr 1
      · ext c
        simp
      · ext i
        simp only [fpoly, map_add, map_mul, Polynomial.coe_evalRingHom,
          Polynomial.eval_C, Polynomial.eval_X]
        rw [← smul_eq_mul, ← Finsupp.smul_apply, ← Finsupp.add_apply, ← map_smul, ← map_add]
    rw [← hev]
    exact ht_eval.2
  have hz_ker : Module.finrank ℂ (ad ℂ L z).ker = r :=
    finrank_ker_ad_eq_rank_of_isRegular hz_reg
  have hz_range : Module.finrank ℂ (LinearMap.range (ad ℂ L z)) < k := by
    have hrk_z := LinearMap.finrank_range_add_finrank_ker (ad ℂ L z)
    omega
  let M : Matrix (Fin k) (Fin k) ℂ := fun i j => φ i ((ad ℂ L z) (v j))
  have hM_det : M.det ≠ 0 := by
    have h1 : M = (Polynomial.evalRingHom t).mapMatrix A := by
      ext i j
      change φ i ((ad ℂ L z) (v j)) = Polynomial.eval t (A i j)
      simp only [A, z, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
    rw [h1, ← RingHom.map_det, Polynomial.coe_evalRingHom]
    exact ht_eval.1
  have hM_indep : LinearIndependent ℂ (fun j : Fin k => (ad ℂ L z) (v j)) := by
    have hcols : LinearIndependent ℂ (fun j : Fin k => fun i : Fin k => M i j) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hmul : M.mulVec c = 0 := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        have hci := congrFun hc i
        simpa [mul_comm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hci
      have h0 := Matrix.eq_zero_of_mulVec_eq_zero hM_det hmul
      exact congrFun h0 j
    let Ψ : L →ₗ[ℂ] (Fin k → ℂ) := LinearMap.pi (fun i => φ i)
    exact LinearIndependent.of_comp Ψ hcols
  have hle_range : k ≤ Module.finrank ℂ (LinearMap.range (ad ℂ L z)) := by
    have hsp : Submodule.span ℂ (Set.range fun j : Fin k => (ad ℂ L z) (v j)) ≤
        LinearMap.range (ad ℂ L z) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨v j, rfl⟩
    have hcard := hM_indep.fintype_card_le_finrank
    have hfin_sp : Module.finrank ℂ (Submodule.span ℂ (Set.range fun j : Fin k => (ad ℂ L z) (v j))) = k := by
      rw [finrank_span_eq_card hM_indep, Fintype.card_fin]
    have hmono := Submodule.finrank_mono hsp
    omega
  omega

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_300386.main := by
  intro L _ _ _ _ _ h e f ht hreg x hx
  have hsup : OMA.S_mo_300386.centralizerOf ℂ L e ⊔ LinearMap.range (LieAlgebra.ad ℂ L x) = ⊤ :=
    ker_e_sup_range_x_eq_top ht hx
  have hker_le : LieAlgebra.rank ℂ L ≤ Module.finrank ℂ (LieAlgebra.ad ℂ L x).ker :=
    rank_le_finrank_ker_ad x
  have hdisj : Disjoint (OMA.S_mo_300386.centralizerOf ℂ L e) (LinearMap.range (LieAlgebra.ad ℂ L x)) := by
    rw [disjoint_iff]
    have hdim_sum : Module.finrank ℂ (OMA.S_mo_300386.centralizerOf ℂ L e) +
        Module.finrank ℂ (LinearMap.range (LieAlgebra.ad ℂ L x)) ≤ Module.finrank ℂ L := by
      have hrk := LinearMap.finrank_range_add_finrank_ker (LieAlgebra.ad ℂ L x)
      omega
    have hinf_add := Submodule.finrank_sup_add_finrank_inf_eq
      (OMA.S_mo_300386.centralizerOf ℂ L e) (LinearMap.range (LieAlgebra.ad ℂ L x))
    rw [hsup, finrank_top] at hinf_add
    have hinf0 : Module.finrank ℂ ↥((OMA.S_mo_300386.centralizerOf ℂ L e) ⊓
        LinearMap.range (LieAlgebra.ad ℂ L x)) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hinf0
  exact ⟨hdisj, codisjoint_iff.mpr hsup⟩

