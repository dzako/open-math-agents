import OMAStatements.S_mo_168327
import Mathlib

/-! Disproof. Put `B = 0` and `m` points `a_k = ((1 + t_k^2)/2, t_k)`, `t_k = (k+1)/(m+1)`, in the unit
square. The segments `[B, a_k]` cross no other available segment (they meet the chords `[a_i, a_j]`
only at common endpoints, by strict convexity of `t ↦ (1 + t^2)/2`), so toggling one of them is a
bijection between noncrossing graphs containing it and those avoiding it. Each lies in exactly half of
the noncrossing graphs and has length at least `1/2`, so the mean total length is at least `m/4`. -/

open OMA.S_mo_168327

namespace OMA.Disproof_mo_168327

noncomputable def apt (t : ℝ) : Point := WithLp.toLp 2 ![(1 + t ^ 2) / 2, t]

theorem apt_ne_zero (t : ℝ) : apt t ≠ 0 := by
  intro h
  have h0 := congrArg (fun w : Point => w 0) h
  simp only [apt, PiLp.toLp_apply, Matrix.cons_val_zero, PiLp.zero_apply] at h0
  nlinarith [sq_nonneg t]

theorem mem_star {t : ℝ} {z : Point} (h : z ∈ segment ℝ 0 (apt t)) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ z 0 = b * ((1 + t ^ 2) / 2) ∧ z 1 = b * t ∧ z = b • apt t := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  refine ⟨b, hb, by linarith, ?_, ?_, by simp⟩
  · simp [apt]
  · simp [apt]

theorem mem_chord {p q : ℝ} {z : Point} (h : z ∈ segment ℝ (apt p) (apt q)) :
    ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ c + d = 1 ∧
      z 0 = c * ((1 + p ^ 2) / 2) + d * ((1 + q ^ 2) / 2) ∧
      z 1 = c * p + d * q ∧ z = c • apt p + d • apt q := by
  obtain ⟨c, d, hc, hd, hcd, rfl⟩ := h
  exact ⟨c, d, hc, hd, hcd, by simp [apt], by simp [apt], rfl⟩

theorem star_star {α β : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hne : α ≠ β) {z : Point} (h1 : z ∈ segment ℝ 0 (apt α)) (h2 : z ∈ segment ℝ 0 (apt β)) :
    z = 0 := by
  obtain ⟨b, hb0, hb1, e0, e1, hz⟩ := mem_star h1
  obtain ⟨d, hd0, hd1, f0, f1, -⟩ := mem_star h2
  have E1 : b * (1 + α ^ 2) - d * (1 + β ^ 2) = 0 := by linarith
  have E2 : b * α - d * β = 0 := by linarith
  have key : b * ((α - β) * (1 - α * β)) = 0 := by
    linear_combination (1 + β ^ 2) * E2 - β * E1
  have hab : (α - β) * (1 - α * β) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hne) (by nlinarith : (0 : ℝ) < 1 - α * β).ne'
  have hb : b = 0 := by
    rcases mul_eq_zero.mp key with h | h
    · exact h
    · exact absurd h hab
  rw [hz, hb, zero_smul]

theorem chord_star {τ p q : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ < 1) (hpq : p ≠ q) {z : Point}
    (h1 : z ∈ segment ℝ 0 (apt τ)) (h2 : z ∈ segment ℝ (apt p) (apt q)) :
    z = apt τ ∧ (z = apt p ∨ z = apt q) := by
  obtain ⟨b, hb0, hb1, e0, e1, hz⟩ := mem_star h1
  obtain ⟨c, d, hc, hd, hcd, f0, f1, hz'⟩ := mem_chord h2
  have E1 : b * (1 + τ ^ 2) - (c * (1 + p ^ 2) + d * (1 + q ^ 2)) = 0 := by linarith
  have E2 : b * τ - (c * p + d * q) = 0 := by linarith
  have E3 : c + d - 1 = 0 := by linarith
  have key : (b - 1) * (1 - b * τ ^ 2) = c * d * (p - q) ^ 2 := by
    linear_combination E1 - (b * τ + c * p + d * q) * E2 + (1 - c * p ^ 2 - d * q ^ 2) * E3
  have hτ2 : τ ^ 2 < 1 := by nlinarith
  have hpos : 0 < 1 - b * τ ^ 2 := by nlinarith [mul_nonneg hb0 (sq_nonneg τ)]
  have hcd0 : 0 ≤ c * d * (p - q) ^ 2 := by positivity
  have hb : b = 1 := by nlinarith
  have hpq' : p - q ≠ 0 := sub_ne_zero.mpr hpq
  have hpq2 : 0 < (p - q) ^ 2 := by positivity
  have hcd' : c * d = 0 := by
    have h0 : c * d * (p - q) ^ 2 = 0 := by rw [← key, hb]; ring
    rcases mul_eq_zero.mp h0 with h | h
    · exact h
    · exact absurd h hpq2.ne'
  refine ⟨by rw [hz, hb, one_smul], ?_⟩
  rcases mul_eq_zero.mp hcd' with h | h
  · right
    rw [hz', h, (by linarith : d = 1), zero_smul, one_smul, zero_add]
  · left
    rw [hz', h, (by linarith : c = 1), zero_smul, one_smul, add_zero]

theorem star_inj {α β : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hβ : 0 ≤ β) (hβ1 : β < 1)
    (h : segment ℝ (0 : Point) (apt α) = segment ℝ 0 (apt β)) : α = β := by
  by_contra hne
  have h1 : apt α ∈ segment ℝ (0 : Point) (apt α) := right_mem_segment _ _ _
  have h2 : apt α ∈ segment ℝ (0 : Point) (apt β) := h ▸ h1
  exact apt_ne_zero α (star_star hα hα1 hβ hβ1 hne h1 h2)

theorem diam_star (α : ℝ) : 1 / 2 ≤ Metric.diam (segment ℝ (0 : Point) (apt α)) := by
  have hb : Bornology.IsBounded (segment ℝ (0 : Point) (apt α)) :=
    Metric.isBounded_closedBall.subset (segment_subset_closedBall_left _ _)
  have h1 := Metric.dist_le_diam_of_mem hb (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have h2 := PiLp.dist_apply_le (0 : Point) (apt α) 0
  have h3 : dist ((0 : Point) 0) (apt α 0) = (1 + α ^ 2) / 2 := by
    rw [Real.dist_eq, show (0 : Point) 0 = 0 from rfl, show apt α 0 = (1 + α ^ 2) / 2 from rfl,
      zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  nlinarith [sq_nonneg α]

noncomputable def τ (m : ℕ) (i : Fin m) : ℝ := ((i : ℝ) + 1) / (m + 1)

theorem τ_nonneg (m : ℕ) (i : Fin m) : 0 ≤ τ m i := by unfold τ; positivity

theorem τ_lt_one (m : ℕ) (i : Fin m) : τ m i < 1 := by
  unfold τ
  rw [div_lt_one (by positivity)]
  have := i.isLt
  exact_mod_cast (by omega : (i : ℕ) + 1 < m + 1)

theorem τ_inj (m : ℕ) {i j : Fin m} (h : τ m i = τ m j) : i = j := by
  unfold τ at h
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [div_left_inj' hm] at h
  have : (i : ℕ) = j := by exact_mod_cast (by linarith : (i : ℝ) = j)
  exact Fin.ext this

noncomputable def pts (m : ℕ) : Fin (m + 1) → Point :=
  Fin.cases (motive := fun _ => Point) 0 (fun i => apt (τ m i))

theorem pts_zero (m : ℕ) : pts m 0 = 0 := by simp [pts]

theorem pts_succ (m : ℕ) (i : Fin m) : pts m i.succ = apt (τ m i) := by simp [pts]

theorem pts_mem (m : ℕ) : ∀ i j, pts m i j ∈ Set.Icc (0 : ℝ) 1 := by
  intro i j
  obtain rfl | ⟨l, rfl⟩ := Fin.eq_zero_or_eq_succ i
  · rw [pts_zero]; simp
  · rw [pts_succ]
    have h0 := τ_nonneg m l
    have h1 := τ_lt_one m l
    fin_cases j
    · show (1 + τ m l ^ 2) / 2 ∈ Set.Icc (0 : ℝ) 1
      constructor <;> nlinarith
    · show τ m l ∈ Set.Icc (0 : ℝ) 1
      exact ⟨h0, h1.le⟩

theorem mem_nc {n : ℕ} (x : Fin n → Point) (G : Finset (Set Point)) :
    G ∈ noncrossingGraphs x ↔ G ⊆ availableEdges x ∧
      ∀ s ∈ G, ∀ t ∈ G, s ≠ t → s ∩ t ⊆ endpoints x s ∩ endpoints x t := by
  unfold noncrossingGraphs
  simp only [Finset.mem_filter, Finset.mem_powerset]

theorem mem_av {n : ℕ} (x : Fin n → Point) (s : Set Point) :
    s ∈ availableEdges x ↔ ∃ i j, x i ≠ x j ∧ segment ℝ (x i) (x j) = s := by
  unfold availableEdges
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]

theorem free (m : ℕ) (k : Fin m) (s : Set Point) (hs : s ∈ availableEdges (pts m))
    (hne : s ≠ segment ℝ 0 (apt (τ m k))) :
    s ∩ segment ℝ 0 (apt (τ m k)) ⊆
      endpoints (pts m) s ∩ endpoints (pts m) (segment ℝ 0 (apt (τ m k))) := by
  rw [mem_av] at hs
  obtain ⟨i, j, hij, rfl⟩ := hs
  rintro z ⟨hz1, hz2⟩
  have epT : ∀ w, (w = 0 ∨ w = apt (τ m k)) →
      w ∈ endpoints (pts m) (segment ℝ 0 (apt (τ m k))) := by
    intro w hw
    refine ⟨0, k.succ, ?_, ?_, ?_⟩
    · rw [pts_zero, pts_succ]; exact (apt_ne_zero _).symm
    · rw [pts_zero, pts_succ]
    · rw [pts_zero, pts_succ]; exact hw
  have epS : (z = pts m i ∨ z = pts m j) →
      z ∈ endpoints (pts m) (segment ℝ (pts m i) (pts m j)) := fun hw => ⟨i, j, hij, rfl, hw⟩
  have hk0 := τ_nonneg m k
  have hk1 := τ_lt_one m k
  obtain rfl | ⟨l, rfl⟩ := Fin.eq_zero_or_eq_succ i <;>
    obtain rfl | ⟨l', rfl⟩ := Fin.eq_zero_or_eq_succ j
  · exact absurd rfl hij
  · rw [pts_zero, pts_succ] at hz1
    rw [pts_zero, pts_succ] at hne
    have hlk : τ m l' ≠ τ m k := fun h => hne (by rw [h])
    have hz0 := star_star (τ_nonneg m l') (τ_lt_one m l') hk0 hk1 hlk hz1 hz2
    exact ⟨epS (Or.inl (by rw [hz0, pts_zero])), epT z (Or.inl hz0)⟩
  · rw [pts_zero, pts_succ, segment_symm] at hz1
    rw [pts_zero, pts_succ, segment_symm] at hne
    have hlk : τ m l ≠ τ m k := fun h => hne (by rw [h])
    have hz0 := star_star (τ_nonneg m l) (τ_lt_one m l) hk0 hk1 hlk hz1 hz2
    exact ⟨epS (Or.inr (by rw [hz0, pts_zero])), epT z (Or.inl hz0)⟩
  · rw [pts_succ, pts_succ] at hz1
    have hll : τ m l ≠ τ m l' := fun h => hij (by rw [pts_succ, pts_succ, h])
    obtain ⟨h1, h2⟩ := chord_star hk0 hk1 hll hz2 hz1
    refine ⟨epS ?_, epT z (Or.inr h1)⟩
    rw [pts_succ, pts_succ]; exact h2

theorem mean_ge (m : ℕ) : (m : ℝ) / 4 ≤ meanTotalLength (pts m) := by
  classical
  let T : Finset (Set Point) :=
    Finset.univ.image (fun i : Fin m => segment ℝ (0 : Point) (apt (τ m i)))
  have hTcard : T.card = m := by
    rw [Finset.card_image_of_injective _ (fun i j h => τ_inj m
      (star_inj (τ_nonneg m i) (τ_lt_one m i) (τ_nonneg m j) (τ_lt_one m j) h)),
      Finset.card_univ, Fintype.card_fin]
  have hTA : T ⊆ availableEdges (pts m) := by
    intro t ht
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ht
    rw [mem_av]
    exact ⟨0, k.succ, by rw [pts_zero, pts_succ]; exact (apt_ne_zero _).symm,
      by rw [pts_zero, pts_succ]⟩
  have hfree : ∀ t ∈ T, ∀ s ∈ availableEdges (pts m), s ≠ t →
      s ∩ t ⊆ endpoints (pts m) s ∩ endpoints (pts m) t := by
    intro t ht s hs hne
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ht
    exact free m k s hs hne
  have hdiam : ∀ t ∈ T, (1 / 2 : ℝ) ≤ Metric.diam t := by
    intro t ht
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ht
    exact diam_star _
  have hhalf : ∀ t ∈ T, ((noncrossingGraphs (pts m)).filter (fun G => t ∈ G)).card * 2 =
      (noncrossingGraphs (pts m)).card := by
    intro t ht
    have hsplit := Finset.card_filter_add_card_filter_not (s := noncrossingGraphs (pts m))
      (fun G => t ∈ G)
    have heq : ((noncrossingGraphs (pts m)).filter (fun G => t ∈ G)).card =
        ((noncrossingGraphs (pts m)).filter (fun G => ¬ t ∈ G)).card := by
      apply Finset.card_nbij' (fun G => G.erase t) (fun G => insert t G)
      · intro G hG
        rw [Finset.mem_coe, Finset.mem_filter] at hG ⊢
        obtain ⟨hG1, -⟩ := hG
        refine ⟨?_, Finset.notMem_erase t G⟩
        rw [mem_nc] at hG1 ⊢
        exact ⟨(Finset.erase_subset t G).trans hG1.1, fun s hs s' hs' hne =>
          hG1.2 s (Finset.mem_of_mem_erase hs) s' (Finset.mem_of_mem_erase hs') hne⟩
      · intro G hG
        rw [Finset.mem_coe, Finset.mem_filter] at hG ⊢
        obtain ⟨hG1, -⟩ := hG
        refine ⟨?_, Finset.mem_insert_self t G⟩
        rw [mem_nc] at hG1 ⊢
        refine ⟨Finset.insert_subset (hTA ht) hG1.1, ?_⟩
        intro s hs s' hs' hne
        rw [Finset.mem_insert] at hs hs'
        rcases hs with h1 | h1 <;> rcases hs' with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · rw [h1] at hne ⊢
          have := hfree t ht s' (hG1.1 h2) (Ne.symm hne)
          rw [Set.inter_comm, Set.inter_comm (endpoints (pts m) t)]
          exact this
        · rw [h2] at hne ⊢
          exact hfree t ht s (hG1.1 h1) hne
        · exact hG1.2 s h1 s' h2 hne
      · intro G hG
        rw [Finset.mem_coe, Finset.mem_filter] at hG
        exact Finset.insert_erase hG.2
      · intro G hG
        rw [Finset.mem_coe, Finset.mem_filter] at hG
        exact Finset.erase_insert hG.2
    omega
  have hpos : 0 < (noncrossingGraphs (pts m)).card :=
    Finset.card_pos.mpr ⟨∅, (mem_nc (pts m) ∅).mpr ⟨Finset.empty_subset _, by simp⟩⟩
  have hG : ∀ G ∈ noncrossingGraphs (pts m),
      ∑ t ∈ T, (if t ∈ G then (1 / 2 : ℝ) else 0) ≤ ∑ s ∈ G, Metric.diam s := by
    intro G _
    rw [← Finset.sum_filter]
    calc ∑ t ∈ T.filter (fun t => t ∈ G), (1 / 2 : ℝ)
        ≤ ∑ t ∈ T.filter (fun t => t ∈ G), Metric.diam t :=
          Finset.sum_le_sum (fun t ht => hdiam t (Finset.mem_filter.mp ht).1)
      _ ≤ ∑ s ∈ G, Metric.diam s :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => (Finset.mem_filter.mp ht).2)
            (fun s _ _ => Metric.diam_nonneg)
  have hcount : ∑ G ∈ noncrossingGraphs (pts m), ∑ t ∈ T, (if t ∈ G then (1 / 2 : ℝ) else 0) =
      (T.card : ℝ) * (noncrossingGraphs (pts m)).card / 4 := by
    rw [Finset.sum_comm]
    have : ∀ t ∈ T, ∑ G ∈ noncrossingGraphs (pts m), (if t ∈ G then (1 / 2 : ℝ) else 0) =
        ((noncrossingGraphs (pts m)).card : ℝ) / 4 := by
      intro t ht
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have h' : (((noncrossingGraphs (pts m)).filter (fun G => t ∈ G)).card : ℝ) * 2 =
          (noncrossingGraphs (pts m)).card := by exact_mod_cast hhalf t ht
      linarith
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    ring
  have hsum : (T.card : ℝ) * (noncrossingGraphs (pts m)).card / 4 ≤
      ∑ G ∈ noncrossingGraphs (pts m), ∑ s ∈ G, Metric.diam s := by
    rw [← hcount]; exact Finset.sum_le_sum hG
  rw [hTcard] at hsum
  unfold meanTotalLength
  dsimp only
  rw [le_div_iff₀ (by exact_mod_cast hpos)]
  linarith

end OMA.Disproof_mo_168327

open OMA.Disproof_mo_168327 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168327.main) := by
  rintro ⟨C, hC⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * C)
  have h1 := hC (m + 1) (pts m) (pts_mem m)
  have h2 := mean_ge m
  linarith
