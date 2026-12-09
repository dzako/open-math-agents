import OMAReductions.R_aist_arithmetic_kakeya_conjecture_R2
import Mathlib

namespace OMA.R_aist_arithmetic_kakeya_conjecture_R2_H1_Proof

open scoped BigOperators
open OMA.S_aist_arithmetic_kakeya_conjecture

/-- Shannon entropy for an arbitrary codomain with decidable equality. -/
private noncomputable def H {n : ℕ} {α : Type*} [DecidableEq α]
    (w : Fin n → ℝ) (f : Fin n → α) : ℝ :=
  -∑ z ∈ Finset.univ.image f,
    let m := ∑ i ∈ Finset.univ.filter (fun i => f i = z), w i
    m * Real.log m

/-- `H` agrees with `OMA.S_aist_arithmetic_kakeya_conjecture.entropy` on `ℝ`-valued maps. -/
private lemma H_eq_entropy {n : ℕ} [DecidableEq ℝ] (w f : Fin n → ℝ) :
    H w f = entropy w f := by
  unfold H entropy
  congr 1
  refine Finset.sum_congr ?_ ?_
  · ext z
    simp
  · intro z _
    have hfilt :
        Finset.univ.filter (fun i => f i = z) =
        @Finset.filter (Fin n) (fun i => f i = z) (fun _ => Classical.propDecidable _) Finset.univ := by
      ext i
      simp
    simp only [hfilt]

/-- `H` is invariant under replacing `f` by any map with the same fibers. -/
private lemma H_congr_fibers {n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : Fin n → ℝ) (f : Fin n → α) (g : Fin n → β)
    (hfg : ∀ i j : Fin n, f i = f j ↔ g i = g j) :
    H w f = H w g := by
  unfold H
  congr 1
  refine Finset.sum_bij
    (fun z hz => g (Classical.choose (Finset.mem_image.mp hz)))
    ?_ ?_ ?_ ?_
  · intro z hz
    exact Finset.mem_image_of_mem g (Finset.mem_univ _)
  · intro z₁ hz₁ z₂ hz₂ hEq
    have h1 := (Classical.choose_spec (Finset.mem_image.mp hz₁)).2
    have h2 := (Classical.choose_spec (Finset.mem_image.mp hz₂)).2
    rw [← h1, ← h2]
    exact (hfg _ _).mpr hEq
  · intro u hu
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hu
    refine ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i), ?_⟩
    have hc := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem f (Finset.mem_univ i)))).2
    rw [← hi]
    exact (hfg _ _).mp hc
  · intro z hz
    have hc := (Classical.choose_spec (Finset.mem_image.mp hz)).2
    generalize Classical.choose (Finset.mem_image.mp hz) = c at hc ⊢
    have hfilt :
        Finset.univ.filter (fun i => f i = z) =
        Finset.univ.filter (fun i => g i = g c) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hc]
      exact hfg i c
    simp only [hfilt]

/-- Entropy of a constant map on a probability space is `0`. -/
private lemma H_const {n : ℕ} (w : Fin n → ℝ) (hm : ∑ a, w a = 1) :
    H w (fun _ => ()) = 0 := by
  have hn : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h] at hm
    simp at hm
  unfold H
  have _ : Nonempty (Fin n) := ⟨hn.choose⟩
  have himg : Finset.univ.image (fun _ : Fin n => ()) = {()} := by
    ext x
    simp
  rw [himg, Finset.sum_singleton]
  have hfilt : Finset.univ.filter (fun _ : Fin n => () = ()) = Finset.univ := by
    ext i
    simp
  dsimp only
  rw [hfilt, hm, Real.log_one, mul_zero, neg_zero]

/-- Data processing / monotonicity: if `f` is determined by `g`, then `H w f ≤ H w g`. -/
private lemma H_le_of_factor {n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : Fin n → ℝ) (hw : ∀ a, 0 ≤ w a) (f : Fin n → α) (g : Fin n → β)
    (hfg : ∀ i j : Fin n, g i = g j → f i = f j) :
    H w f ≤ H w g := by
  unfold H
  rw [neg_le_neg_iff]
  have hpart : ∀ z ∈ Finset.univ.image f,
      let M := ∑ i ∈ Finset.univ.filter (fun i => f i = z), w i
      ∑ u ∈ (Finset.univ.filter (fun i => f i = z)).image g,
        (∑ i ∈ Finset.univ.filter (fun i => g i = u), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => g i = u), w i) ≤
      M * Real.log M := by
    intro z _
    dsimp only
    set Fz := Finset.univ.filter (fun i => f i = z) with hFz
    set M := ∑ i ∈ Fz, w i
    have hsub : ∀ u ∈ Fz.image g,
        Finset.univ.filter (fun i => g i = u) ⊆ Fz := by
      intro u hu i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      simp only [hFz, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj ⊢
      rw [← hj]
      exact hfg i j hi
    have hsum_eq :
        ∑ u ∈ Fz.image g, ∑ i ∈ Finset.univ.filter (fun i => g i = u), w i = M := by
      have h1 : ∀ u ∈ Fz.image g,
          Finset.univ.filter (fun i => g i = u) = Fz.filter (fun i => g i = u) := by
        intro u hu
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨hsub u hu (by simp [h]), h⟩, fun h => h.2⟩
      rw [Finset.sum_congr rfl (fun u hu => by rw [h1 u hu])]
      exact (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem g hi) w)
    calc
      ∑ u ∈ Fz.image g,
          (∑ i ∈ Finset.univ.filter (fun i => g i = u), w i) *
            Real.log (∑ i ∈ Finset.univ.filter (fun i => g i = u), w i)
        ≤ ∑ u ∈ Fz.image g,
            (∑ i ∈ Finset.univ.filter (fun i => g i = u), w i) * Real.log M := by
          refine Finset.sum_le_sum fun u hu => ?_
          set mu := ∑ i ∈ Finset.univ.filter (fun i => g i = u), w i
          have hmu0 : 0 ≤ mu := Finset.sum_nonneg fun i _ => hw i
          have hmuM : mu ≤ M := Finset.sum_le_sum_of_subset_of_nonneg (hsub u hu) (fun i _ _ => hw i)
          rcases eq_or_lt_of_le hmu0 with h0 | hpos
          · rw [← h0, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hmuM) hmu0
      _ = (∑ u ∈ Fz.image g, ∑ i ∈ Finset.univ.filter (fun i => g i = u), w i) * Real.log M := by
          rw [Finset.sum_mul]
      _ = M * Real.log M := by rw [hsum_eq]
  have hsum_le := Finset.sum_le_sum hpart
  have hbi :
      ∑ z ∈ Finset.univ.image f,
        ∑ u ∈ (Finset.univ.filter (fun i => f i = z)).image g,
          (∑ i ∈ Finset.univ.filter (fun i => g i = u), w i) *
            Real.log (∑ i ∈ Finset.univ.filter (fun i => g i = u), w i) =
      ∑ u ∈ Finset.univ.image g,
        (∑ i ∈ Finset.univ.filter (fun i => g i = u), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => g i = u), w i) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨z, _, i, _, rfl⟩
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨f i, ⟨i, rfl⟩, i, rfl, rfl⟩
    · intro z₁ _ z₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hu₁
      obtain ⟨i₂, hi₂, hEq⟩ := Finset.mem_image.mp hu₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact hne (by rw [← hi₁, ← hi₂, hfg i₁ i₂ hEq.symm])
  linarith

/-- Strong subadditivity (submodularity): `H(f, g, h) + H(h) ≤ H(f, h) + H(g, h)`. -/
private lemma H_submodular {n : ℕ} {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (w : Fin n → ℝ) (hw : ∀ a, 0 ≤ w a)
    (f : Fin n → α) (g : Fin n → β) (h : Fin n → γ) :
    H w (fun i => (f i, g i, h i)) + H w h ≤
      H w (fun i => (f i, h i)) + H w (fun i => (g i, h i)) := by
  unfold H
  suffices hmain :
      (∑ z ∈ Finset.univ.image (fun i => (f i, h i)),
        (∑ i ∈ Finset.univ.filter (fun i => (f i, h i) = z), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => (f i, h i) = z), w i)) +
      (∑ z ∈ Finset.univ.image (fun i => (g i, h i)),
        (∑ i ∈ Finset.univ.filter (fun i => (g i, h i) = z), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => (g i, h i) = z), w i)) ≤
      (∑ z ∈ Finset.univ.image (fun i => (f i, g i, h i)),
        (∑ i ∈ Finset.univ.filter (fun i => (f i, g i, h i) = z), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => (f i, g i, h i) = z), w i)) +
      (∑ z ∈ Finset.univ.image h,
        (∑ i ∈ Finset.univ.filter (fun i => h i = z), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => h i = z), w i)) by
    linarith
  set A := Finset.univ.image f
  set B := Finset.univ.image g
  set C := Finset.univ.image h
  let pABC (a : α) (b : β) (c : γ) : ℝ :=
    ∑ i ∈ Finset.univ.filter (fun i => (f i, g i, h i) = (a, b, c)), w i
  let pAC (a : α) (c : γ) : ℝ :=
    ∑ i ∈ Finset.univ.filter (fun i => (f i, h i) = (a, c)), w i
  let pBC (b : β) (c : γ) : ℝ :=
    ∑ i ∈ Finset.univ.filter (fun i => (g i, h i) = (b, c)), w i
  let pC (c : γ) : ℝ :=
    ∑ i ∈ Finset.univ.filter (fun i => h i = c), w i
  have hpABC_nn : ∀ a b c, 0 ≤ pABC a b c := fun a b c => Finset.sum_nonneg fun i _ => hw i
  have hpAC_nn : ∀ a c, 0 ≤ pAC a c := fun a c => Finset.sum_nonneg fun i _ => hw i
  have hpBC_nn : ∀ b c, 0 ≤ pBC b c := fun b c => Finset.sum_nonneg fun i _ => hw i
  have hpC_nn : ∀ c, 0 ≤ pC c := fun c => Finset.sum_nonneg fun i _ => hw i
  have hsumB : ∀ a c, ∑ b ∈ B, pABC a b c = pAC a c := by
    intro a c
    have h1 : ∀ b ∈ B,
        Finset.univ.filter (fun i => (f i, g i, h i) = (a, b, c)) =
        (Finset.univ.filter (fun i => (f i, h i) = (a, c))).filter (fun i => g i = b) := by
      intro b _
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      tauto
    dsimp only [pABC, pAC]
    rw [Finset.sum_congr rfl (fun b hb => by rw [h1 b hb])]
    exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem g (Finset.mem_univ i)) w
  have hsumA : ∀ b c, ∑ a ∈ A, pABC a b c = pBC b c := by
    intro b c
    have h1 : ∀ a ∈ A,
        Finset.univ.filter (fun i => (f i, g i, h i) = (a, b, c)) =
        (Finset.univ.filter (fun i => (g i, h i) = (b, c))).filter (fun i => f i = a) := by
      intro a _
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      tauto
    dsimp only [pABC, pBC]
    rw [Finset.sum_congr rfl (fun a ha => by rw [h1 a ha])]
    exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem f (Finset.mem_univ i)) w
  have hsumAC : ∀ c, ∑ a ∈ A, pAC a c = pC c := by
    intro c
    have h1 : ∀ a ∈ A,
        Finset.univ.filter (fun i => (f i, h i) = (a, c)) =
        (Finset.univ.filter (fun i => h i = c)).filter (fun i => f i = a) := by
      intro a _
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      tauto
    dsimp only [pAC, pC]
    rw [Finset.sum_congr rfl (fun a ha => by rw [h1 a ha])]
    exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem f (Finset.mem_univ i)) w
  have hsumBC : ∀ c, ∑ b ∈ B, pBC b c = pC c := by
    intro c
    have h1 : ∀ b ∈ B,
        Finset.univ.filter (fun i => (g i, h i) = (b, c)) =
        (Finset.univ.filter (fun i => h i = c)).filter (fun i => g i = b) := by
      intro b _
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      tauto
    dsimp only [pBC, pC]
    rw [Finset.sum_congr rfl (fun b hb => by rw [h1 b hb])]
    exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem g (Finset.mem_univ i)) w
  -- Rewrite each of the four sums as a triple sum over `C × A × B`
  have h_eq_ABC :
      ∑ z ∈ Finset.univ.image (fun i => (f i, g i, h i)),
        (∑ i ∈ Finset.univ.filter (fun i => (f i, g i, h i) = z), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => (f i, g i, h i) = z), w i) =
      ∑ c ∈ C, ∑ a ∈ A, ∑ b ∈ B, pABC a b c * Real.log (pABC a b c) := by
    have hsub : Finset.univ.image (fun i => (f i, g i, h i)) ⊆ A ×ˢ (B ×ˢ C) := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ i),
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem g (Finset.mem_univ i),
          Finset.mem_image_of_mem h (Finset.mem_univ i)⟩⟩
    rw [Finset.sum_subset hsub]
    · rw [Finset.sum_product]
      simp_rw [Finset.sum_product]
      refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
      exact Finset.sum_comm
    · intro z _ hnot
      have hempty : Finset.univ.filter (fun i => (f i, g i, h i) = z) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro heq
        exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩)
      simp only [hempty, Finset.sum_empty, zero_mul]
  have h_eq_AC :
      ∑ z ∈ Finset.univ.image (fun i => (f i, h i)),
        (∑ i ∈ Finset.univ.filter (fun i => (f i, h i) = z), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => (f i, h i) = z), w i) =
      ∑ c ∈ C, ∑ a ∈ A, ∑ b ∈ B, pABC a b c * Real.log (pAC a c) := by
    have hsub : Finset.univ.image (fun i => (f i, h i)) ⊆ A ×ˢ C := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ i),
        Finset.mem_image_of_mem h (Finset.mem_univ i)⟩
    rw [Finset.sum_subset hsub]
    · rw [Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_mul, hsumB a c]
    · intro z _ hnot
      have hempty : Finset.univ.filter (fun i => (f i, h i) = z) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro heq
        exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩)
      simp only [hempty, Finset.sum_empty, zero_mul]
  have h_eq_BC :
      ∑ z ∈ Finset.univ.image (fun i => (g i, h i)),
        (∑ i ∈ Finset.univ.filter (fun i => (g i, h i) = z), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => (g i, h i) = z), w i) =
      ∑ c ∈ C, ∑ a ∈ A, ∑ b ∈ B, pABC a b c * Real.log (pBC b c) := by
    have hsub : Finset.univ.image (fun i => (g i, h i)) ⊆ B ×ˢ C := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem g (Finset.mem_univ i),
        Finset.mem_image_of_mem h (Finset.mem_univ i)⟩
    rw [Finset.sum_subset hsub]
    · rw [Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_mul, hsumA b c]
    · intro z _ hnot
      have hempty : Finset.univ.filter (fun i => (g i, h i) = z) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro heq
        exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩)
      simp only [hempty, Finset.sum_empty, zero_mul]
  have h_eq_C :
      ∑ z ∈ Finset.univ.image h,
        (∑ i ∈ Finset.univ.filter (fun i => h i = z), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => h i = z), w i) =
      ∑ c ∈ C, ∑ a ∈ A, ∑ b ∈ B, pABC a b c * Real.log (pC c) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    change pC c * Real.log (pC c) = ∑ a ∈ A, ∑ b ∈ B, pABC a b c * Real.log (pC c)
    have htot : ∑ a ∈ A, ∑ b ∈ B, pABC a b c = pC c := by
      simp_rw [hsumB]
      exact hsumAC c
    calc
      pC c * Real.log (pC c)
        = (∑ a ∈ A, ∑ b ∈ B, pABC a b c) * Real.log (pC c) := by rw [htot]
      _ = ∑ a ∈ A, (∑ b ∈ B, pABC a b c) * Real.log (pC c) := Finset.sum_mul _ _ _
      _ = ∑ a ∈ A, ∑ b ∈ B, pABC a b c * Real.log (pC c) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_mul _ _ _
  rw [h_eq_ABC, h_eq_AC, h_eq_BC, h_eq_C]
  -- Prove termwise for each `c ∈ C`
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  rcases eq_or_lt_of_le (hpC_nn c) with hc0 | hcpos
  · -- If `pC c = 0`, all `pABC a b c = 0`
    have hall0 : ∀ a ∈ A, ∀ b ∈ B, pABC a b c = 0 := by
      intro a ha b hb
      have hle : pABC a b c ≤ pC c := by
        calc
          pABC a b c ≤ ∑ b' ∈ B, pABC a b' c :=
            Finset.single_le_sum (fun b' _ => hpABC_nn a b' c) hb
          _ = pAC a c := hsumB a c
          _ ≤ ∑ a' ∈ A, pAC a' c :=
            Finset.single_le_sum (fun a' _ => hpAC_nn a' c) ha
          _ = pC c := hsumAC c
      linarith [hpABC_nn a b c]
    have hzero : ∀ (φ : α → β → ℝ), ∑ a ∈ A, ∑ b ∈ B, pABC a b c * φ a b = 0 := by
      intro φ
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
      rw [hall0 a ha b hb, zero_mul]
    rw [hzero, hzero, hzero, hzero]
  · -- `pC c > 0`: apply `Real.log_le_sub_one_of_pos`
    have hpt : ∀ a ∈ A, ∀ b ∈ B,
        pABC a b c * Real.log (pAC a c) + pABC a b c * Real.log (pBC b c) -
          (pABC a b c * Real.log (pABC a b c) + pABC a b c * Real.log (pC c)) ≤
        pAC a c * pBC b c / pC c - pABC a b c := by
      intro a ha b hb
      rcases eq_or_lt_of_le (hpABC_nn a b c) with hp0 | hppos
      · rw [← hp0]
        simp only [zero_mul, add_zero, sub_zero]
        exact div_nonneg (mul_nonneg (hpAC_nn a c) (hpBC_nn b c)) (le_of_lt hcpos)
      · have hac_pos : 0 < pAC a c := by
          have : pABC a b c ≤ pAC a c := by
            rw [← hsumB a c]
            exact Finset.single_le_sum (fun b' _ => hpABC_nn a b' c) hb
          linarith
        have hbc_pos : 0 < pBC b c := by
          have : pABC a b c ≤ pBC b c := by
            rw [← hsumA b c]
            exact Finset.single_le_sum (fun a' _ => hpABC_nn a' b c) ha
          linarith
        set q := (pAC a c * pBC b c) / (pABC a b c * pC c)
        have hqpos : 0 < q := div_pos (mul_pos hac_pos hbc_pos) (mul_pos hppos hcpos)
        have hlogq : Real.log q =
            Real.log (pAC a c) + Real.log (pBC b c) - Real.log (pABC a b c) - Real.log (pC c) := by
          dsimp only [q]
          rw [Real.log_div (ne_of_gt (mul_pos hac_pos hbc_pos)) (ne_of_gt (mul_pos hppos hcpos)),
              Real.log_mul (ne_of_gt hac_pos) (ne_of_gt hbc_pos),
              Real.log_mul (ne_of_gt hppos) (ne_of_gt hcpos)]
          ring
        have hlogle := Real.log_le_sub_one_of_pos hqpos
        have hmul := mul_le_mul_of_nonneg_left hlogle (le_of_lt hppos)
        have hqmul : pABC a b c * (q - 1) = pAC a c * pBC b c / pC c - pABC a b c := by
          dsimp only [q]
          field_simp [ne_of_gt hppos, ne_of_gt hcpos]
        rw [hqmul] at hmul
        have hlogeq :
            pABC a b c * Real.log (pAC a c) + pABC a b c * Real.log (pBC b c) -
              (pABC a b c * Real.log (pABC a b c) + pABC a b c * Real.log (pC c)) =
            pABC a b c * Real.log q := by
          rw [hlogq]
          ring
        linarith
    have hsum_ineq :
        ∑ a ∈ A, ∑ b ∈ B,
          (pABC a b c * Real.log (pAC a c) + pABC a b c * Real.log (pBC b c) -
            (pABC a b c * Real.log (pABC a b c) + pABC a b c * Real.log (pC c))) ≤
        ∑ a ∈ A, ∑ b ∈ B, (pAC a c * pBC b c / pC c - pABC a b c) :=
      Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hpt a ha b hb
    have hrhs_zero : ∑ a ∈ A, ∑ b ∈ B, (pAC a c * pBC b c / pC c - pABC a b c) = 0 := by
      have h1 : ∑ a ∈ A, ∑ b ∈ B, pAC a c * pBC b c / pC c = pC c := by
        calc
          ∑ a ∈ A, ∑ b ∈ B, pAC a c * pBC b c / pC c
            = ∑ a ∈ A, pAC a c * (∑ b ∈ B, pBC b c) / pC c := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [← Finset.sum_div, ← Finset.mul_sum]
          _ = ∑ a ∈ A, pAC a c * pC c / pC c := by
                simp_rw [hsumBC c]
          _ = ∑ a ∈ A, pAC a c := by
                refine Finset.sum_congr rfl fun a _ => mul_div_cancel_right₀ _ (ne_of_gt hcpos)
          _ = pC c := hsumAC c
      have h2 : ∑ a ∈ A, ∑ b ∈ B, pABC a b c = pC c := by
        simp_rw [hsumB]
        exact hsumAC c
      simp_rw [Finset.sum_sub_distrib]
      linarith
    have hlhs_expand :
        ∑ a ∈ A, ∑ b ∈ B,
          (pABC a b c * Real.log (pAC a c) + pABC a b c * Real.log (pBC b c) -
            (pABC a b c * Real.log (pABC a b c) + pABC a b c * Real.log (pC c))) =
        ((∑ a ∈ A, ∑ b ∈ B, pABC a b c * Real.log (pAC a c)) +
          (∑ a ∈ A, ∑ b ∈ B, pABC a b c * Real.log (pBC b c))) -
        ((∑ a ∈ A, ∑ b ∈ B, pABC a b c * Real.log (pABC a b c)) +
          (∑ a ∈ A, ∑ b ∈ B, pABC a b c * Real.log (pC c))) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith

/-- Subadditivity: `H(f, g) ≤ H(f) + H(g)`. -/
private lemma H_subadd {n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : Fin n → ℝ) (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    (f : Fin n → α) (g : Fin n → β) :
    H w (fun i => (f i, g i)) ≤ H w f + H w g := by
  have h1 := H_submodular w hw f g (fun _ => ())
  have hconst := H_const w hm
  have hfg : H w (fun i => (f i, g i, ())) = H w (fun i => (f i, g i)) :=
    H_congr_fibers w _ _ (fun i j => by simp)
  have hf : H w (fun i => (f i, ())) = H w f :=
    H_congr_fibers w _ _ (fun i j => by simp)
  have hg : H w (fun i => (g i, ())) = H w g :=
    H_congr_fibers w _ _ (fun i j => by simp)
  linarith

/-- Linear independence of eigenspaces `ker (T + c_i • id)` for distinct rational scalars `c_i`. -/
private lemma eigenspace_sum_zero {k : ℕ} (T : ℝ →ₗ[ℚ] ℝ) (c : Fin k → ℚ)
    (hc : Function.Injective c) :
    ∀ (s : Finset (Fin k)) (v : Fin k → ℝ),
      (∀ i ∈ s, T (v i) + (c i) • v i = 0) →
      (∑ i ∈ s, v i = 0) →
      ∀ i ∈ s, v i = 0 := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ _ _ i hi
    exact absurd hi (Finset.notMem_empty i)
  | @insert j s hj ih =>
    intro v hv hsum
    have hT : ∀ i ∈ insert j s, T (v i) = -(c i) • v i := by
      intro i hi
      have := hv i hi
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left this
    -- Apply `T + c j • id` to `∑ i ∈ insert j s, v i = 0`
    have hkill : ∑ i ∈ s, (c j - c i) • v i = 0 := by
      have h1 : T (∑ i ∈ insert j s, v i) + (c j) • (∑ i ∈ insert j s, v i) = 0 := by
        rw [hsum, map_zero, smul_zero, add_zero]
      rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib] at h1
      rw [Finset.sum_insert hj] at h1
      have hj0 : T (v j) + (c j) • v j = 0 := hv j (Finset.mem_insert_self j s)
      rw [hj0, zero_add] at h1
      have hterm : ∀ i ∈ s, T (v i) + (c j) • v i = (c j - c i) • v i := by
        intro i hi
        rw [hT i (Finset.mem_insert_of_mem hi), sub_smul, neg_smul]
        abel
      rw [← Finset.sum_congr rfl hterm]
      exact h1
    have hvs : ∀ i ∈ s, v i = 0 := by
      let v' : Fin k → ℝ := fun i => (c j - c i) • v i
      have hv' : ∀ i ∈ s, T (v' i) + (c i) • v' i = 0 := by
        intro i hi
        dsimp only [v']
        rw [map_smul, smul_comm, ← smul_add, hv i (Finset.mem_insert_of_mem hi), smul_zero]
      have hzero' := ih v' hv' hkill
      intro i hi
      have h0 : (c j - c i) • v i = 0 := hzero' i hi
      have hne : c j - c i ≠ 0 := by
        intro heq
        exact hj (by rw [hc (sub_eq_zero.mp heq)]; exact hi)
      exact (smul_eq_zero.mp h0).resolve_left hne
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · rw [Finset.sum_insert hj] at hsum
      have hrem : ∑ l ∈ s, v l = 0 := Finset.sum_eq_zero hvs
      rw [hrem, add_zero] at hsum
      exact hsum
    · exact hvs i his

/-- Decomposition of `ℝ` into a complement `W` and the eigenspaces `ker (T + c_i • id)`. -/
private lemma exists_eigenspace_decomp {k : ℕ} (T : ℝ →ₗ[ℚ] ℝ) (c : Fin k → ℚ)
    (hc : Function.Injective c) :
    ∃ (DW : ℝ → ℝ) (DK : Fin k → ℝ → ℝ),
      (∀ u v : ℝ, u = v ↔ DW u = DW v ∧ ∀ j : Fin k, DK j u = DK j v) ∧
      (∀ (i : Fin k) (u v : ℝ),
        T u + (c i) • u = T v + (c i) • v ↔
          DW u = DW v ∧ ∀ j : Fin k, j ≠ i → DK j u = DK j v) := by
  let A : Fin k → ℝ →ₗ[ℚ] ℝ := fun i => T + (c i) • LinearMap.id
  let K : Fin k → Submodule ℚ ℝ := fun i => LinearMap.ker (A i)
  let S : Submodule ℚ ℝ := ⨆ i : Fin k, K i
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl S
  have hmemS : ∀ s ∈ S, ∃ v : Fin k → ℝ, (∀ i, v i ∈ K i) ∧ s = ∑ i : Fin k, v i := by
    let S' : Submodule ℚ ℝ :=
      { carrier := {s | ∃ v : Fin k → ℝ, (∀ i, v i ∈ K i) ∧ s = ∑ i : Fin k, v i}
        zero_mem' := ⟨fun _ => 0, fun i => (K i).zero_mem, by simp⟩
        add_mem' := by
          rintro a b ⟨va, hva, rfl⟩ ⟨vb, hvb, rfl⟩
          exact ⟨fun i => va i + vb i, fun i => (K i).add_mem (hva i) (hvb i),
            (Finset.sum_add_distrib).symm⟩
        smul_mem' := by
          rintro q a ⟨va, hva, rfl⟩
          exact ⟨fun i => q • va i, fun i => (K i).smul_mem q (hva i),
            by rw [Finset.smul_sum]⟩ }
    have hle : S ≤ S' := by
      refine iSup_le fun i x hx => ?_
      refine ⟨fun j => if j = i then x else 0, ?_, ?_⟩
      · intro j
        dsimp only
        split_ifs with hji
        · subst hji
          exact hx
        · exact (K j).zero_mem
      · simp
    exact fun s hs => hle hs
  have hdecomp : ∀ u : ℝ, ∃ wv : ℝ × (Fin k → ℝ),
      wv.1 ∈ W ∧ (∀ i, wv.2 i ∈ K i) ∧ u = wv.1 + ∑ i : Fin k, wv.2 i := by
    intro u
    have htop : u ∈ S ⊔ W := by
      rw [hW.sup_eq_top]
      trivial
    obtain ⟨s, hs, w, hw, hsuw⟩ := Submodule.mem_sup.mp htop
    obtain ⟨v, hv, rfl⟩ := hmemS s hs
    exact ⟨(w, v), hw, hv, by rw [← hsuw, add_comm]⟩
  let DW : ℝ → ℝ := fun u => (Classical.choose (hdecomp u)).1
  let DK : Fin k → ℝ → ℝ := fun i u => (Classical.choose (hdecomp u)).2 i
  have hDW_mem : ∀ u, DW u ∈ W := fun u => (Classical.choose_spec (hdecomp u)).1
  have hDK_mem : ∀ u i, DK i u ∈ K i := fun u i => (Classical.choose_spec (hdecomp u)).2.1 i
  have hsum_eq : ∀ u, u = DW u + ∑ i : Fin k, DK i u :=
    fun u => (Classical.choose_spec (hdecomp u)).2.2
  have hK_eq : ∀ i x, x ∈ K i ↔ T x + (c i) • x = 0 := by
    intro i x
    simp [K, A]
  refine ⟨DW, DK, ?_, ?_⟩
  · intro u v
    constructor
    · rintro rfl
      exact ⟨rfl, fun _ => rfl⟩
    · rintro ⟨h1, h2⟩
      rw [hsum_eq u, hsum_eq v, h1]
      congr 1
      exact Finset.sum_congr rfl fun i _ => h2 i
  · intro i u v
    constructor
    · intro hEq
      have hdiff_K : u - v ∈ K i := by
        rw [hK_eq, map_sub, smul_sub]
        have : T u + (c i) • u - (T v + (c i) • v) = 0 := sub_eq_zero.mpr hEq
        linarith
      have hdiff_decomp :
          u - v = (DW u - DW v) + ∑ j : Fin k, (DK j u - DK j v) := by
        rw [Finset.sum_sub_distrib]
        have hu := hsum_eq u
        have hv := hsum_eq v
        linarith
      have hDW_sub_W : DW u - DW v ∈ W := W.sub_mem (hDW_mem u) (hDW_mem v)
      have hsum_S : ∑ j : Fin k, (DK j u - DK j v) ∈ S :=
        Submodule.sum_mem S fun j _ =>
          Submodule.mem_iSup_of_mem j ((K j).sub_mem (hDK_mem u j) (hDK_mem v j))
      have hdiff_S : u - v ∈ S := Submodule.mem_iSup_of_mem i hdiff_K
      have hDW_sub_S : DW u - DW v ∈ S := by
        have : DW u - DW v = (u - v) - ∑ j : Fin k, (DK j u - DK j v) := by linarith
        rw [this]
        exact S.sub_mem hdiff_S hsum_S
      have hDW0 : DW u - DW v = 0 := by
        have hinf : DW u - DW v ∈ S ⊓ W := ⟨hDW_sub_S, hDW_sub_W⟩
        rw [hW.inf_eq_bot] at hinf
        exact hinf
      have hDW_eq : DW u = DW v := sub_eq_zero.mp hDW0
      refine ⟨hDW_eq, ?_⟩
      let d : Fin k → ℝ := fun j =>
        if j = i then (DK i u - DK i v) - (u - v) else DK j u - DK j v
      have hd_mem : ∀ j ∈ (Finset.univ : Finset (Fin k)), T (d j) + (c j) • d j = 0 := by
        intro j _
        rw [← hK_eq]
        dsimp only [d]
        split_ifs with hji
        · subst hji
          exact (K j).sub_mem ((K j).sub_mem (hDK_mem u j) (hDK_mem v j)) hdiff_K
        · exact (K j).sub_mem (hDK_mem u j) (hDK_mem v j)
      have hd_sum : ∑ j : Fin k, d j = 0 := by
        have h1 : ∑ j : Fin k, d j = (∑ j : Fin k, (DK j u - DK j v)) - (u - v) := by
          have hite : ∀ j : Fin k,
              d j = (DK j u - DK j v) - (if j = i then u - v else 0) := by
            intro j
            dsimp only [d]
            split_ifs with hji
            · subst hji
              ring
            · ring
          simp_rw [hite, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        linarith
      have hd_zero := eigenspace_sum_zero T c hc Finset.univ d hd_mem hd_sum
      intro j hji
      have hj0 := hd_zero j (Finset.mem_univ j)
      dsimp only [d] at hj0
      rw [if_neg hji] at hj0
      exact sub_eq_zero.mp hj0
    · rintro ⟨hDW_eq, hDK_eq⟩
      have hdiff_eq : u - v = DK i u - DK i v := by
        have hu := hsum_eq u
        have hv := hsum_eq v
        have hsum_diff :
            (∑ j : Fin k, DK j u) - (∑ j : Fin k, DK j v) = DK i u - DK i v := by
          rw [← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single i]
          · intro j _ hji
            exact sub_eq_zero.mpr (hDK_eq j hji)
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        linarith
      have hK_diff : u - v ∈ K i := by
        rw [hdiff_eq]
        exact (K i).sub_mem (hDK_mem u i) (hDK_mem v i)
      rw [hK_eq, map_sub, smul_sub] at hK_diff
      linarith

end OMA.R_aist_arithmetic_kakeya_conjecture_R2_H1_Proof

open scoped BigOperators
open OMA.S_aist_arithmetic_kakeya_conjecture
open OMA.R_aist_arithmetic_kakeya_conjecture_R2_H1_Proof

theorem OMA.solution : OMA.R_aist_arithmetic_kakeya_conjecture_R2.H1 := by
  intro n k hk r hr hs w x y hw hm T
  classical
  let c : Fin k → ℚ := fun i => (1 + r i)⁻¹
  have hc_inj : Function.Injective c := by
    intro i j hij
    have h1 : 1 + r i = 1 + r j := inv_injective hij
    exact hr (add_left_cancel h1)
  obtain ⟨DW, DK, hfull, hAi⟩ := exists_eigenspace_decomp T c hc_inj
  let D : Fin n → ℝ := fun a => x a - y a
  let E : Fin n → ℝ := fun a => y a - T (D a)
  let fW : Fin n → ℝ := fun a => DW (D a)
  let fK : Fin k → Fin n → ℝ := fun i a => DK i (D a)
  let proj (s : Finset (Fin k)) (a : Fin n) : (Fin k → ℝ) × ℝ × ℝ :=
    (fun j => if j ∈ s then fK j a else 0, fW a, E a)
  -- Submodularity increment bound for `proj`: if `s ⊆ t`, adding `m` increases `H` less on `t` than on `s`
  have hsubmod_step : ∀ (s t : Finset (Fin k)) (m : Fin k), s ⊆ t →
      H w (proj (insert m t)) - H w (proj t) ≤ H w (proj (insert m s)) - H w (proj s) := by
    intro s t m hst
    have hsm := H_submodular w hw (fK m) (proj t) (proj s)
    have h1 : H w (fun a => (fK m a, proj t a, proj s a)) = H w (proj (insert m t)) := by
      refine H_congr_fibers w _ _ fun a b => ?_
      simp only [proj, Prod.mk.injEq, funext_iff]
      constructor
      · rintro ⟨hm_eq, ⟨ht_eq, hW_eq, hE_eq⟩, _⟩
        refine ⟨fun j => ?_, hW_eq, hE_eq⟩
        by_cases hjm : j = m
        · subst hjm
          simp [hm_eq]
        · by_cases hjt : j ∈ t
          · have := ht_eq j
            simp only [Finset.mem_insert, hjm, false_or, hjt, if_true] at this ⊢
            exact this
          · simp [Finset.mem_insert, hjm, hjt]
      · rintro ⟨hmt_eq, hW_eq, hE_eq⟩
        refine ⟨?_, ⟨fun j => ?_, hW_eq, hE_eq⟩, ⟨fun j => ?_, hW_eq, hE_eq⟩⟩
        · have := hmt_eq m
          simp at this
          exact this
        · by_cases hjt : j ∈ t
          · have := hmt_eq j
            simp [Finset.mem_insert, hjt] at this ⊢
            exact this
          · simp [hjt]
        · by_cases hjs : j ∈ s
          · have hjt := hst hjs
            have := hmt_eq j
            simp [Finset.mem_insert, hjs, hjt] at this ⊢
            exact this
          · simp [hjs]
    have h2 : H w (fun a => (proj t a, proj s a)) = H w (proj t) := by
      refine H_congr_fibers w _ _ fun a b => ?_
      simp only [proj, Prod.mk.injEq, funext_iff]
      constructor
      · intro h
        exact h.1
      · rintro ⟨ht_eq, hW_eq, hE_eq⟩
        refine ⟨⟨ht_eq, hW_eq, hE_eq⟩, ⟨fun j => ?_, hW_eq, hE_eq⟩⟩
        by_cases hjs : j ∈ s
        · have := ht_eq j
          simp [hjs, hst hjs] at this ⊢
          exact this
        · simp [hjs]
    have h3 : H w (fun a => (fK m a, proj s a)) = H w (proj (insert m s)) := by
      refine H_congr_fibers w _ _ fun a b => ?_
      simp only [proj, Prod.mk.injEq, funext_iff]
      constructor
      · rintro ⟨hm_eq, hs_eq, hW_eq, hE_eq⟩
        refine ⟨fun j => ?_, hW_eq, hE_eq⟩
        by_cases hjm : j = m
        · subst hjm
          simp [hm_eq]
        · by_cases hjs : j ∈ s
          · have := hs_eq j
            simp only [Finset.mem_insert, hjm, false_or, hjs, if_true] at this ⊢
            exact this
          · simp [Finset.mem_insert, hjm, hjs]
      · rintro ⟨hms_eq, hW_eq, hE_eq⟩
        refine ⟨?_, fun j => ?_, hW_eq, hE_eq⟩
        · have := hms_eq m
          simp at this
          exact this
        · by_cases hjs : j ∈ s
          · have := hms_eq j
            simp [Finset.mem_insert, hjs] at this ⊢
            exact this
          · simp [hjs]
    linarith
  -- Prefix filtration `P m = {j : Fin k | j.1 < m}`
  let P (m : ℕ) : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => j.1 < m)
  have hP0 : P 0 = ∅ := by
    ext j
    simp [P]
  have hPk : P k = Finset.univ := by
    ext j
    simp [P]
  have hP_succ : ∀ (m : ℕ) (hm : m < k), P (m + 1) = insert ⟨m, hm⟩ (P m) := by
    intro m hm
    ext j
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  -- Telescoping for `P`
  let Δ (m : Fin k) : ℝ := H w (proj (P (m.1 + 1))) - H w (proj (P m.1))
  have htele_full : H w (proj Finset.univ) - H w (proj ∅) = ∑ m : Fin k, Δ m := by
    have haux : ∀ t : ℕ, t ≤ k →
        H w (proj (P t)) - H w (proj (P 0)) =
        ∑ m ∈ Finset.univ.filter (fun j : Fin k => j.1 < t), Δ m := by
      intro t
      induction t with
      | zero =>
        intro _
        simp
      | succ t ih =>
        intro ht
        have htk : t < k := Nat.lt_of_succ_le ht
        have hsplit :
            Finset.univ.filter (fun j : Fin k => j.1 < t + 1) =
            insert ⟨t, htk⟩ (Finset.univ.filter (fun j : Fin k => j.1 < t)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem : ⟨t, htk⟩ ∉ Finset.univ.filter (fun j : Fin k => j.1 < t) := by
          simp
        rw [hsplit, Finset.sum_insert hnotmem, ← ih (Nat.le_of_lt htk)]
        dsimp only [Δ]
        ring
    have hk_eq := haux k (le_refl k)
    rw [hP0, hPk] at hk_eq
    have hfilt_univ : Finset.univ.filter (fun j : Fin k => j.1 < k) = Finset.univ := by
      ext j
      simp
    rw [hfilt_univ] at hk_eq
    exact hk_eq
  -- Telescoping + submodularity for `univ.erase i`
  have htele_erase : ∀ i : Fin k,
      ∑ m ∈ Finset.univ.erase i, Δ m ≤ H w (proj (Finset.univ.erase i)) - H w (proj ∅) := by
    intro i
    let Q (m : ℕ) : Finset (Fin k) := (P m).erase i
    have hQ0 : Q 0 = ∅ := by simp [Q, hP0]
    have hQk : Q k = Finset.univ.erase i := by simp [Q, hPk]
    have haux : ∀ t : ℕ, t ≤ k →
        ∑ m ∈ (Finset.univ.filter (fun j : Fin k => j.1 < t)).erase i, Δ m ≤
        H w (proj (Q t)) - H w (proj (Q 0)) := by
      intro t
      induction t with
      | zero =>
        intro _
        simp
      | succ t ih =>
        intro ht
        have htk : t < k := Nat.lt_of_succ_le ht
        have hIH := ih (Nat.le_of_lt htk)
        let mt : Fin k := ⟨t, htk⟩
        have hsplit :
            Finset.univ.filter (fun j : Fin k => j.1 < t + 1) =
            insert mt (Finset.univ.filter (fun j : Fin k => j.1 < t)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, mt, Fin.ext_iff]
          omega
        by_cases hmi : mt = i
        · have hQeq' : Q (t + 1) = Q t := by
            dsimp only [Q]
            rw [hP_succ t htk]
            change (insert mt (P t)).erase i = (P t).erase i
            rw [hmi]
            ext j
            simp only [Finset.mem_erase, Finset.mem_insert]
            tauto
          have hset :
              (Finset.univ.filter (fun j : Fin k => j.1 < t + 1)).erase i =
              (Finset.univ.filter (fun j : Fin k => j.1 < t)).erase i := by
            rw [hsplit, hmi]
            ext j
            simp only [Finset.mem_erase, Finset.mem_insert]
            tauto
          rw [hset, hQeq']
          exact hIH
        · have hQsucc : Q (t + 1) = insert mt (Q t) := by
            dsimp only [Q]
            rw [hP_succ t htk, Finset.erase_insert_of_ne hmi]
          have hset :
              (Finset.univ.filter (fun j : Fin k => j.1 < t + 1)).erase i =
              insert mt ((Finset.univ.filter (fun j : Fin k => j.1 < t)).erase i) := by
            rw [hsplit, Finset.erase_insert_of_ne hmi]
          have hnotmem : mt ∉ (Finset.univ.filter (fun j : Fin k => j.1 < t)).erase i := by
            simp [mt]
          have hstep := hsubmod_step (Q t) (P t) mt (Finset.erase_subset i (P t))
          rw [← hQsucc, ← hP_succ t htk] at hstep
          rw [hset, Finset.sum_insert hnotmem]
          dsimp only [Δ] at hstep ⊢
          linarith
    have hk_le := haux k (le_refl k)
    rw [hQ0, hQk] at hk_le
    have hfilt_univ : Finset.univ.filter (fun j : Fin k => j.1 < k) = Finset.univ := by
      ext j
      simp
    rw [hfilt_univ] at hk_le
    exact hk_le
  -- Sum over `i : Fin k` to get Shearer's inequality
  have hshearer :
      ((k : ℝ) - 1) * (H w (proj Finset.univ) - H w (proj ∅)) ≤
      ∑ i : Fin k, (H w (proj (Finset.univ.erase i)) - H w (proj ∅)) := by
    have hsum_er := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => htele_erase i
    have hdouble :
        ∑ i : Fin k, ∑ m ∈ Finset.univ.erase i, Δ m =
        ((k : ℝ) - 1) * ∑ m : Fin k, Δ m := by
      have h1 : ∀ i : Fin k,
          ∑ m ∈ Finset.univ.erase i, Δ m = (∑ m : Fin k, Δ m) - Δ i := by
        intro i
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    rw [htele_full, ← hdouble]
    exact hsum_er
  -- Relate `proj (univ.erase i)` to `Z_i` and `E`
  have hZi_bound : ∀ i : Fin k,
      H w (proj (Finset.univ.erase i)) ≤
        H w (fun a => x a + (r i : ℝ) * y a) + H w E := by
    intro i
    have hne : (1 + (r i : ℝ)) ≠ 0 := by
      have : (1 + r i : ℚ) ≠ 0 := by
        intro h0
        exact hs i (by linarith)
      exact_mod_cast this
    have hfib : H w (proj (Finset.univ.erase i)) =
        H w (fun a => (x a + (r i : ℝ) * y a, E a)) := by
      refine H_congr_fibers w _ _ fun a b => ?_
      have hlin : ∀ u : Fin n,
          x u + (r i : ℝ) * y u =
            (1 + (r i : ℝ)) * (E u + (T (D u) + (c i) • D u)) := by
        intro u
        have hsmul : (c i) • D u = ((c i : ℚ) : ℝ) * D u := Rat.smul_def (c i) (D u)
        rw [hsmul]
        have hcval : ((c i : ℚ) : ℝ) = (1 + (r i : ℝ))⁻¹ := by
          dsimp only [c]
          push_cast
          rfl
        rw [hcval]
        dsimp only [D, E]
        field_simp [hne]
        ring
      constructor
      · intro hproj
        simp only [proj, Prod.mk.injEq, funext_iff] at hproj
        rcases hproj with ⟨hK_eq, hW_eq, hE_eq⟩
        have hK_ne : ∀ j : Fin k, j ≠ i → DK j (D a) = DK j (D b) := by
          intro j hji
          have := hK_eq j
          simp [hji] at this
          exact this
        have hAeq : T (D a) + (c i) • D a = T (D b) + (c i) • D b :=
          (hAi i (D a) (D b)).mpr ⟨hW_eq, hK_ne⟩
        refine Prod.ext ?_ hE_eq
        rw [hlin a, hlin b, hE_eq, hAeq]
      · intro hZE
        simp only [Prod.mk.injEq] at hZE
        rcases hZE with ⟨hZ_eq, hE_eq⟩
        rw [hlin a, hlin b, hE_eq] at hZ_eq
        have hAeq : T (D a) + (c i) • D a = T (D b) + (c i) • D b := by
          have := mul_left_cancel₀ hne hZ_eq
          linarith
        obtain ⟨hW_eq, hK_ne⟩ := (hAi i (D a) (D b)).mp hAeq
        simp only [proj, Prod.mk.injEq, funext_iff]
        refine ⟨fun j => ?_, hW_eq, hE_eq⟩
        by_cases hji : j = i
        · simp [hji]
        · simp [hji, fK, hK_ne j hji]
    rw [hfib]
    exact H_subadd w hw hm (fun a => x a + (r i : ℝ) * y a) E
  -- Relate `proj univ` to `D` and `proj ∅` to `E`
  have hD_le : H w D ≤ H w (proj Finset.univ) := by
    refine H_le_of_factor w hw D (proj Finset.univ) fun a b hab => ?_
    simp only [proj, Prod.mk.injEq, funext_iff, Finset.mem_univ, if_true] at hab
    exact (hfull (D a) (D b)).mpr ⟨hab.2.1, hab.1⟩
  have hE_le : H w E ≤ H w (proj ∅) := by
    refine H_le_of_factor w hw E (proj ∅) fun a b hab => ?_
    simp only [proj, Prod.mk.injEq] at hab
    exact hab.2.2
  -- Combine everything!
  have hsum_Zi :
      ∑ i : Fin k, H w (proj (Finset.univ.erase i)) ≤
        (∑ i : Fin k, H w (fun a => x a + (r i : ℝ) * y a)) + (k : ℝ) * H w E := by
    calc
      ∑ i : Fin k, H w (proj (Finset.univ.erase i))
        ≤ ∑ i : Fin k, (H w (fun a => x a + (r i : ℝ) * y a) + H w E) :=
          Finset.sum_le_sum fun i _ => hZi_bound i
      _ = (∑ i : Fin k, H w (fun a => x a + (r i : ℝ) * y a)) + (k : ℝ) * H w E := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have hk1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hshearer' :
      ((k : ℝ) - 1) * H w (proj Finset.univ) + H w (proj ∅) ≤
        ∑ i : Fin k, H w (proj (Finset.univ.erase i)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hshearer
    linarith
  have hmul_D : ((k : ℝ) - 1) * H w D ≤ ((k : ℝ) - 1) * H w (proj Finset.univ) :=
    mul_le_mul_of_nonneg_left hD_le hk1_nn
  have hfinal :
      ((k : ℝ) - 1) * (H w D - H w E) ≤
        ∑ i : Fin k, H w (fun a => x a + (r i : ℝ) * y a) := by
    linarith
  simpa only [H_eq_entropy] using hfinal
