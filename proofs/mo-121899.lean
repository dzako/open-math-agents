import OMAStatements.S_mo_121899
import Mathlib

open OMA.S_mo_121899

private def pt121 (x : ℝ) : Fin 1 → ℝ := fun _ => x

private def Y121 : Geometry.SimplicialComplex ℝ (Fin 1 → ℝ) where
  faces := { s | ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ s = {pt121 (q : ℝ)} }
  indep := by
    rintro s ⟨q, _, _, rfl⟩
    exact affineIndependent_of_subsingleton ℝ _
  isRelLowerSet_faces := by
    rintro s ⟨q, hq0, hq1, rfl⟩
    refine ⟨Finset.singleton_nonempty _, fun b hbs hbne => ?_⟩
    have : b = {pt121 (q : ℝ)} := by
      rw [Finset.subset_singleton_iff] at hbs
      rcases hbs with rfl | rfl
      · exact (hbne.ne_empty rfl).elim
      · rfl
    exact ⟨q, hq0, hq1, this⟩
  inter_subset_convexHull := by
    rintro s t ⟨q1, _, _, rfl⟩ ⟨q2, _, _, rfl⟩
    simp only [Finset.coe_singleton, convexHull_singleton]
    exact subset_convexHull ℝ _

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_121899.main) := by
  intro H
  let S : Finset (Fin 1 → ℝ) := {pt121 0, pt121 1}
  have hS_indep : AffineIndependent ℝ ((↑) : S → Fin 1 → ℝ) := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ ⟨pt121 0, by simp [S]⟩]
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi : (i.1 : Fin 1 → ℝ) = pt121 1 := by
      have hm : (i.1 : Fin 1 → ℝ) ∈ S := i.1.2
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exact (i.2 (Subtype.ext h)).elim
      · exact h
    have hsum : ∑ j : { x : S // x ≠ ⟨pt121 0, by simp [S]⟩ },
        g j • ((j.1 : Fin 1 → ℝ) -ᵥ pt121 0) = g i • (pt121 1 -ᵥ pt121 0) := by
      rw [Finset.sum_eq_single i]
      · rw [hi]
      · intro b _ hbi
        exfalso
        apply hbi
        apply Subtype.ext
        apply Subtype.ext
        have hb : (b.1 : Fin 1 → ℝ) ∈ S := b.1.2
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with h | h
        · exact (b.2 (Subtype.ext h)).elim
        · rw [h, hi]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hsum] at hg
    have h0 := congrFun hg 0
    simp [pt121] at h0
    exact h0
  have hmem_S : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → pt121 t ∈ convexHull ℝ (S : Set (Fin 1 → ℝ)) := by
    intro t ht0 ht1
    have hconv := convex_convexHull ℝ (S : Set (Fin 1 → ℝ))
    have h0 : pt121 0 ∈ convexHull ℝ (S : Set (Fin 1 → ℝ)) := subset_convexHull ℝ _ (by simp [S])
    have h1 : pt121 1 ∈ convexHull ℝ (S : Set (Fin 1 → ℝ)) := subset_convexHull ℝ _ (by simp [S])
    have hcomb := hconv h0 h1 (sub_nonneg.mpr ht1) ht0 (by ring)
    convert hcomb using 1
    ext i
    simp [pt121]
  have hYsub : Y121.space ⊆ convexHull ℝ (S : Set (Fin 1 → ℝ)) := by
    intro x hx
    simp only [Geometry.SimplicialComplex.space, Set.mem_iUnion] at hx
    rcases hx with ⟨s, hs, hxs⟩
    rcases hs with ⟨q, hq0, hq1, rfl⟩
    simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hxs
    subst hxs
    exact hmem_S (q : ℝ) (by exact_mod_cast hq0) (by exact_mod_cast hq1)
  obtain ⟨X, hYX, hXspace, hXverts⟩ := H 1 Y121 S hS_indep hYsub
  have hverts_rat : ∀ v ∈ X.vertices, ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ v = pt121 (q : ℝ) := by
    intro v hv
    have hv' := hXverts hv
    rcases hv' with hvY | hvS
    · rw [Geometry.SimplicialComplex.mem_vertices] at hvY
      rcases hvY with ⟨q, hq0, hq1, hqeq⟩
      have hvp : v = pt121 (q : ℝ) := Finset.singleton_injective hqeq
      exact ⟨q, hq0, hq1, hvp⟩
    · simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton] at hvS
      rcases hvS with rfl | rfl
      · exact ⟨0, le_rfl, zero_le_one, by simp⟩
      · exact ⟨1, zero_le_one, le_rfl, by simp⟩
  let x0 : ℝ := Real.sqrt 2 / 2
  have hx0_pos : 0 < x0 := by positivity
  have hx0_lt1 : x0 < 1 := by
    have : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    dsimp [x0]; linarith
  have hx0_irr : ∀ q : ℚ, (q : ℝ) ≠ x0 := by
    intro q hq
    apply irrational_sqrt_two
    refine ⟨2 * q, ?_⟩
    push_cast
    dsimp [x0] at hq
    linarith
  have hx0_mem : pt121 x0 ∈ X.space := by
    rw [hXspace]
    exact hmem_S x0 hx0_pos.le hx0_lt1.le
  simp only [Geometry.SimplicialComplex.space, Set.mem_iUnion] at hx0_mem
  obtain ⟨s, hsX, hx0s⟩ := hx0_mem
  have hs_rat : ∀ v ∈ s, ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ v = pt121 (q : ℝ) := by
    intro v hv
    apply hverts_rat v
    rw [Geometry.SimplicialComplex.mem_vertices]
    exact X.down_closed hsX (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have hex_lt : ∃ a ∈ s, a 0 < x0 := by
    by_contra hall
    push Not at hall
    have hall_gt : ∀ v ∈ s, x0 < v 0 := by
      intro v hv
      rcases lt_or_eq_of_le (hall v hv) with h | h
      · exact h
      · obtain ⟨q, _, _, rfl⟩ := hs_rat v hv
        exact (hx0_irr q h.symm).elim
    have hsub : (s : Set (Fin 1 → ℝ)) ⊆ { v | x0 < v 0 } := fun v hv => hall_gt v hv
    have hconv : Convex ℝ { v : Fin 1 → ℝ | x0 < v 0 } := by
      intro u hu v hv a b ha hb hab
      change x0 < u 0 at hu
      change x0 < v 0 at hv
      change x0 < a * u 0 + b * v 0
      rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
    have := convexHull_min hsub hconv hx0s
    exact lt_irrefl x0 this
  have hex_gt : ∃ b ∈ s, x0 < b 0 := by
    by_contra hall
    push Not at hall
    have hall_lt : ∀ v ∈ s, v 0 < x0 := by
      intro v hv
      rcases lt_or_eq_of_le (hall v hv) with h | h
      · exact h
      · obtain ⟨q, _, _, rfl⟩ := hs_rat v hv
        exact (hx0_irr q h).elim
    have hsub : (s : Set (Fin 1 → ℝ)) ⊆ { v | v 0 < x0 } := fun v hv => hall_lt v hv
    have hconv : Convex ℝ { v : Fin 1 → ℝ | v 0 < x0 } := by
      intro u hu v hv a b ha hb hab
      change u 0 < x0 at hu
      change v 0 < x0 at hv
      change a * u 0 + b * v 0 < x0
      rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
    have := convexHull_min hsub hconv hx0s
    exact lt_irrefl x0 this
  obtain ⟨a, ha, ha_lt⟩ := hex_lt
  obtain ⟨b, hb, hb_gt⟩ := hex_gt
  let s_lt : Finset (Fin 1 → ℝ) := s.filter (fun v => v 0 < x0)
  have hs_lt_ne : s_lt.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, ha_lt⟩⟩
  let m : ℝ := (s_lt.image (fun v => v 0)).max' (hs_lt_ne.image _)
  have hm_lt : m < x0 := by
    rw [Finset.max'_lt_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    exact (Finset.mem_filter.mp hv).2
  have ha_le_m : a 0 ≤ m :=
    Finset.le_max' (s_lt.image (fun v => v 0)) (a 0)
      (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, ha_lt⟩, rfl⟩)
  obtain ⟨q, hmq, hqx0⟩ := exists_rat_btwn hm_lt
  have hq0 : (0 : ℚ) ≤ q := by
    obtain ⟨qa, hqa0, _, rfl⟩ := hs_rat a ha
    have : (qa : ℝ) ≤ (q : ℝ) := by dsimp [pt121] at ha_le_m; linarith
    exact le_trans hqa0 (by exact_mod_cast this)
  have hq1 : q ≤ 1 := by
    have : (q : ℝ) ≤ (1 : ℝ) := by linarith
    exact_mod_cast this
  have hface_q : ({pt121 (q : ℝ)} : Finset (Fin 1 → ℝ)) ∈ X.faces :=
    hYX ⟨q, hq0, hq1, rfl⟩
  have hq_not_mem : pt121 (q : ℝ) ∉ s := by
    intro hmem
    by_cases hlt : (pt121 (q : ℝ)) 0 < x0
    · have : (pt121 (q : ℝ)) 0 ≤ m :=
        Finset.le_max' (s_lt.image (fun v => v 0)) ((pt121 (q : ℝ)) 0)
          (Finset.mem_image.mpr ⟨pt121 (q : ℝ), Finset.mem_filter.mpr ⟨hmem, hlt⟩, rfl⟩)
      dsimp [pt121] at this
      linarith
    · dsimp [pt121] at hlt
      linarith
  have hq_in_s : pt121 (q : ℝ) ∈ convexHull ℝ (s : Set (Fin 1 → ℝ)) := by
    have hab_pos : 0 < b 0 - a 0 := by linarith
    let t : ℝ := ((q : ℝ) - a 0) / (b 0 - a 0)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hab_pos.le
    have ht1 : t ≤ 1 := (div_le_one hab_pos).mpr (by linarith)
    have hconv := convex_convexHull ℝ (s : Set (Fin 1 → ℝ))
    have hcomb := hconv (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb) (sub_nonneg.mpr ht1) ht0 (by ring)
    convert hcomb using 1
    ext i
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pt121, t]
    field_simp [hab_pos.ne']
    ring
  have hinter := X.inter_subset_convexHull hface_q hsX
  have hmem_inter : pt121 (q : ℝ) ∈ convexHull ℝ (({pt121 (q : ℝ)} : Finset (Fin 1 → ℝ)) : Set (Fin 1 → ℝ)) ∩
      convexHull ℝ (s : Set (Fin 1 → ℝ)) :=
    ⟨subset_convexHull ℝ _ (by simp), hq_in_s⟩
  have hmem_empty := hinter hmem_inter
  have hdisj : (({pt121 (q : ℝ)} : Finset (Fin 1 → ℝ)) : Set (Fin 1 → ℝ)) ∩ (s : Set (Fin 1 → ℝ)) = ∅ := by
    ext v
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_singleton, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro rfl
    exact hq_not_mem
  rw [hdisj, convexHull_empty] at hmem_empty
  exact hmem_empty
