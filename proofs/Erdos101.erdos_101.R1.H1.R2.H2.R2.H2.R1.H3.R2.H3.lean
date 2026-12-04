import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R1_H3_R2

/-!
# Reusable barycentric & tripartite geometry lemmas for Wave-6A Erdos101 Targets 4 & 5
-/

namespace Scratch101W6A2

open EuclideanGeometry
open scoped Classical BigOperators

private lemma line_eq_of_mem_of_ne {p q r : ℝ²} (_hpq : p ≠ q) (hpr : p ≠ r)
    (hr : r ∈ line[ℝ, p, q]) : line[ℝ, p, q] = line[ℝ, p, r] :=
  (affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ p q) hr hpr).symm

private lemma exists_lineMap_of_mem_line {p q r : ℝ²} (hr : r ∈ line[ℝ, p, q]) :
    ∃ t : ℝ, r = (1 - t) • p + t • q := by
  have hmem : r -ᵥ p ∈ (line[ℝ, p, q]).direction :=
    AffineSubspace.vsub_mem_direction hr (left_mem_affineSpan_pair ℝ p q)
  rw [direction_affineSpan, vectorSpan_pair] at hmem
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hmem
  refine ⟨-s, ?_⟩
  rw [vsub_eq_sub, vsub_eq_sub] at hs
  have h1 : r = p + s • (p - q) := by rw [hs]; abel
  rw [h1]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma mem_line_of_bary {p q r : ℝ²} {t : ℝ} (hr : r = (1 - t) • p + t • q) :
    r ∈ line[ℝ, p, q] := by
  have heq : AffineMap.lineMap p q t = r := by
    rw [hr, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_sub, sub_smul, one_smul]
    abel
  exact heq ▸ AffineMap.lineMap_mem_affineSpan_pair t p q

private lemma four_card_on_line {S : Finset ℝ²}
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, hnc⟩ := hL
  have hset : ((S.filter (fun p => p ∈ line[ℝ, a, b]) : Finset ℝ²) : Set ℝ²) =
      (line[ℝ, a, b] : Set ℝ²) ∩ (S : Set ℝ²) := by ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, hset, hnc]

-- ============================================================================
-- Target 4: Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2 (.R1, .R2, .R3)
-- ============================================================================
theorem t4_bary_ne_one :
    ∀ S : Finset ℝ², ∀ (T₀ : Finset (S × S × S)) (a b : (S × S × S) → ℝˣ),
      (∀ e ∈ T₀, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2) →
      (∀ e ∈ T₀, (a e : ℝ) + (b e : ℝ) = 1 ∧
        (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²)) →
      ∀ e ∈ T₀, (a e : ℝ) ≠ 0 ∧ (b e : ℝ) ≠ 0 ∧ (a e : ℝ) ≠ 1 ∧ (b e : ℝ) ≠ 1 := by
  intro S T₀ a b _ hbary e he
  obtain ⟨hab, _⟩ := hbary e he
  have ha0 : (a e : ℝ) ≠ 0 := (a e).ne_zero
  have hb0 : (b e : ℝ) ≠ 0 := (b e).ne_zero
  exact ⟨ha0, hb0, fun h1 => hb0 (by linarith), fun h1 => ha0 (by linarith)⟩

theorem t4_bary_diff_eq :
    ∀ S : Finset ℝ², ∀ (T₀ : Finset (S × S × S)) (a b : (S × S × S) → ℝˣ),
      (∀ e ∈ T₀, (a e : ℝ) + (b e : ℝ) = 1 ∧
        (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²)) →
      ∀ e ∈ T₀,
        (e.2.2 : ℝ²) - (e.1 : ℝ²) = (b e : ℝ) • ((e.2.1 : ℝ²) - (e.1 : ℝ²)) ∧
        (e.2.2 : ℝ²) - (e.2.1 : ℝ²) = (a e : ℝ) • ((e.1 : ℝ²) - (e.2.1 : ℝ²)) := by
  intro S T₀ a b hbary e he
  obtain ⟨hab, heq⟩ := hbary e he
  have ha : (a e : ℝ) = 1 - (b e : ℝ) := by linarith
  have hb : (b e : ℝ) = 1 - (a e : ℝ) := by linarith
  refine ⟨?_, ?_⟩
  · rw [heq, ha, sub_smul, one_smul, smul_sub]; abel
  · rw [heq, hb, sub_smul, one_smul, smul_sub]; abel

theorem t4_bary_color_disjoint :
    ∀ S : Finset ℝ², ∀ T₀ : Finset (S × S × S),
      (∃ c : ℝ² → Fin 3, ∀ e ∈ T₀, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
      ∀ e₁ ∈ T₀, ∀ e₂ ∈ T₀,
        (e₁.1 : ℝ²) ≠ (e₂.2.1 : ℝ²) ∧ (e₁.1 : ℝ²) ≠ (e₂.2.2 : ℝ²) ∧ (e₁.2.1 : ℝ²) ≠ (e₂.2.2 : ℝ²) := by
  intro S T₀ ⟨c, hc⟩ e₁ he₁ e₂ he₂
  obtain ⟨h10, h11, _⟩ := hc e₁ he₁
  obtain ⟨_, h21, h22⟩ := hc e₂ he₂
  exact ⟨fun h => by rw [h, h21] at h10; exact absurd h10 (by decide),
    fun h => by rw [h, h22] at h10; exact absurd h10 (by decide),
    fun h => by rw [h, h22] at h11; exact absurd h11 (by decide)⟩

theorem t4_bary_pair_bound :
    ∀ S : Finset ℝ², ∀ T₀ : Finset (S × S × S),
      (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      T₀.card ≤ S.card * S.card := by
  intro S T₀ hinj
  calc T₀.card = (T₀.image (fun e => ((e.1 : ℝ²), (e.2.1 : ℝ²)))).card :=
        (Finset.card_image_of_injOn fun x hx y hy hxy => by
          simp only [Prod.mk.injEq] at hxy; exact hinj hx hy (by dsimp only; rw [hxy.1, hxy.2])).symm
    _ ≤ (S ×ˢ S).card := Finset.card_le_card fun z hz => by
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_product.mpr ⟨e.1.2, e.2.1.2⟩
    _ = S.card * S.card := Finset.card_product S S

theorem t4_bary_star_bounds :
    ∀ S : Finset ℝ², ∀ T₀ : Finset (S × S × S),
      (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      ∀ p : S, (T₀.filter (fun e => e.1 = p)).card ≤ S.card ∧
        (T₀.filter (fun e => e.2.1 = p)).card ≤ S.card := by
  intro S T₀ hinj p
  refine ⟨?_, ?_⟩
  · let F := T₀.filter (fun e => e.1 = p)
    calc F.card = (F.image (fun e => (e.2.1 : ℝ²))).card := (Finset.card_image_of_injOn fun x hx y hy hxy => by
          obtain ⟨hxT, hxp⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
          obtain ⟨hyT, hyp⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
          exact hinj hxT hyT (by dsimp only; rw [hxp, hyp, hxy])).symm
      _ ≤ S.card := Finset.card_le_card fun z hz => by
          obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hz; exact e.2.1.2
  · let F := T₀.filter (fun e => e.2.1 = p)
    calc F.card = (F.image (fun e => (e.1 : ℝ²))).card := (Finset.card_image_of_injOn fun x hx y hy hxy => by
          obtain ⟨hxT, hxp⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
          obtain ⟨hyT, hyp⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
          exact hinj hxT hyT (by dsimp only; rw [hxp, hyp, hxy])).symm
      _ ≤ S.card := Finset.card_le_card fun z hz => by
          obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hz; exact e.1.2

theorem t4_bary_collinear_mem :
    ∀ S : Finset ℝ², ∀ (T₀ : Finset (S × S × S)) (a b : (S × S × S) → ℝˣ),
      (∀ e ∈ T₀, (a e : ℝ) + (b e : ℝ) = 1 ∧
        (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²)) →
      ∀ e ∈ T₀, (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := by
  intro S T₀ a b hbary e he
  obtain ⟨hab, heq⟩ := hbary e he
  refine mem_line_of_bary (t := (b e : ℝ)) ?_
  rw [heq, show (a e : ℝ) = 1 - (b e : ℝ) by linarith]

theorem t4_bary_eqv_mono :
    ∀ S : Finset ℝ², ∀ (T₁ T₂ : Finset (S × S × S)) (a : (S × S × S) → ℝˣ),
      T₁ ⊆ T₂ →
      ∀ p q : ℝ² × ℝˣ,
        Relation.EqvGen (fun u v : ℝ² × ℝˣ =>
          ∃ e ∈ T₁, (e.2.2 : ℝ²) = u.1 ∧ (e.1 : ℝ²) = v.1 ∧ a e = v.2 / u.2) p q →
        Relation.EqvGen (fun u v : ℝ² × ℝˣ =>
          ∃ e ∈ T₂, (e.2.2 : ℝ²) = u.1 ∧ (e.1 : ℝ²) = v.1 ∧ a e = v.2 / u.2) p q := by
  intro S T₁ T₂ a hsub p q h
  induction h with
  | rel u v huv =>
    obtain ⟨e, he, h1, h2, h3⟩ := huv
    exact Relation.EqvGen.rel u v ⟨e, hsub he, h1, h2, h3⟩
  | refl u => exact Relation.EqvGen.refl u
  | symm u v _ ih => exact Relation.EqvGen.symm u v ih
  | trans u v w _ _ ih1 ih2 => exact Relation.EqvGen.trans u v w ih1 ih2

theorem t4_bary_ratio_inv :
    ∀ S : Finset ℝ², ∀ (T₀ : Finset (S × S × S)) (a b : (S × S × S) → ℝˣ),
      (∀ e ∈ T₀, (a e : ℝ) + (b e : ℝ) = 1 ∧
        (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²)) →
      ∀ e ∈ T₀, (e.1 : ℝ²) = ((a e : ℝ)⁻¹) • (e.2.2 : ℝ²) + (-(b e : ℝ) / (a e : ℝ)) • (e.2.1 : ℝ²) := by
  intro S T₀ a b hbary e he
  obtain ⟨_, heq⟩ := hbary e he
  have ha0 : (a e : ℝ) ≠ 0 := (a e).ne_zero
  have h1 : (a e : ℝ) • (e.1 : ℝ²) = (e.2.2 : ℝ²) - (b e : ℝ) • (e.2.1 : ℝ²) := by
    rw [heq]; abel
  have h2 := congrArg (fun v : ℝ² => (a e : ℝ)⁻¹ • v) h1
  rw [inv_smul_smul₀ ha0, smul_sub, smul_smul] at h2
  rw [h2, sub_eq_add_neg, ← neg_smul, neg_div, div_eq_inv_mul]

theorem t4_bary_line_four :
    ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
      ∀ T₀ : Finset (S × S × S),
        (∀ e ∈ T₀, line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        ∀ e ∈ T₀, (S.filter (fun p => p ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])).card = 4 :=
  fun _ _ _ hT e he => four_card_on_line (hT e he)

-- ============================================================================
-- Target 5: Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R1.H2 (.R1, .R2, .R3)
-- ============================================================================
theorem t5_trip_card_sum :
    ∀ S S1 S2 S3 : Finset ℝ²,
      S1 ⊆ S ∧ S2 ⊆ S ∧ S3 ⊆ S ∧ Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 →
      S1.card + S2.card + S3.card ≤ S.card := by
  intro S S1 S2 S3 ⟨h1, h2, h3, d12, d13, d23⟩
  have hsub : S1 ∪ S2 ∪ S3 ⊆ S := Finset.union_subset (Finset.union_subset h1 h2) h3
  have hcard : (S1 ∪ S2 ∪ S3).card = S1.card + S2.card + S3.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d13, d23⟩),
      Finset.card_union_of_disjoint d12]
  rw [← hcard]
  exact Finset.card_le_card hsub

theorem t5_trip_distinct_x :
    ∀ S S1 S2 S3 : Finset ℝ²,
      Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 →
      ∀ T' : Finset (S × S × S),
        (∀ e ∈ T', (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
          (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
          (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0) →
        ∀ e ∈ T', (e.1 : ℝ²) ≠ e.2.1 ∧ (e.1 : ℝ²) ≠ e.2.2 ∧ (e.2.1 : ℝ²) ≠ e.2.2 ∧
          (e.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 ∧ (e.2.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 := by
  intro S S1 S2 S3 ⟨d12, d13, d23⟩ T' hT e he
  obtain ⟨h1, h2, h3, hmem, hx12⟩ := hT e he
  have hne12 : (e.1 : ℝ²) ≠ e.2.1 := fun h => Finset.disjoint_left.mp d12 h1 (h ▸ h2)
  have hne13 : (e.1 : ℝ²) ≠ e.2.2 := fun h => Finset.disjoint_left.mp d13 h1 (h ▸ h3)
  have hne23 : (e.2.1 : ℝ²) ≠ e.2.2 := fun h => Finset.disjoint_left.mp d23 h2 (h ▸ h3)
  obtain ⟨t, hlin⟩ := exists_lineMap_of_mem_line hmem
  have ht0 : t ≠ 0 := by
    intro h0; subst h0; simp at hlin; exact hne13 (congrArg Subtype.val hlin.symm)
  have ht1 : t ≠ 1 := by
    intro h1'; subst h1'; simp at hlin; exact hne23 (congrArg Subtype.val hlin.symm)
  have hx : (e.2.2 : ℝ²) 0 = (1 - t) * (e.1 : ℝ²) 0 + t * (e.2.1 : ℝ²) 0 := by
    have := congrArg (fun v : ℝ² => v 0) hlin; simpa using this
  have hx13 : (e.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 := by
    intro h; have : t * ((e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact ht0 h0
    · exact hx12 (by linarith)
  have hx23 : (e.2.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 := by
    intro h; have : (1 - t) * ((e.1 : ℝ²) 0 - (e.2.1 : ℝ²) 0) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact ht1 (by linarith)
    · exact hx12 (by linarith)
  exact ⟨hne12, hne13, hne23, hx13, hx23⟩

theorem t5_trip_unique_t :
    ∀ S S1 S2 S3 : Finset ℝ²,
      Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 →
      ∀ T' : Finset (S × S × S),
        (∀ e ∈ T', (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
          (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
          (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0) →
        ∀ e ∈ T', ∃ t : ℝ, t ≠ 0 ∧ t ≠ 1 ∧
          (e.2.2 : ℝ²) = (1 - t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²) ∧
          ∀ t' : ℝ, (e.2.2 : ℝ²) = (1 - t') • (e.1 : ℝ²) + t' • (e.2.1 : ℝ²) → t' = t := by
  intro S S1 S2 S3 hdisj T' hT e he
  obtain ⟨_, _, _, hmem, hx12⟩ := hT e he
  obtain ⟨_, _, _, hx13, hx23⟩ := t5_trip_distinct_x S S1 S2 S3 hdisj T' hT e he
  obtain ⟨t, hlin⟩ := exists_lineMap_of_mem_line hmem
  have hx : (e.2.2 : ℝ²) 0 = (1 - t) * (e.1 : ℝ²) 0 + t * (e.2.1 : ℝ²) 0 := by
    have := congrArg (fun v : ℝ² => v 0) hlin; simpa using this
  have ht0 : t ≠ 0 := by intro h0; subst h0; simp at hx; exact hx13 hx.symm
  have ht1 : t ≠ 1 := by intro h1; subst h1; simp at hx; exact hx23 hx.symm
  refine ⟨t, ht0, ht1, hlin, fun t' ht' => ?_⟩
  have hx' : (e.2.2 : ℝ²) 0 = (1 - t') * (e.1 : ℝ²) 0 + t' * (e.2.1 : ℝ²) 0 := by
    have := congrArg (fun v : ℝ² => v 0) ht'; simpa using this
  have hmul : (t' - t) * ((e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h0 | h0
  · linarith
  · exact absurd (by linarith : (e.1 : ℝ²) 0 = (e.2.1 : ℝ²) 0) hx12

theorem t5_trip_pair_cap :
    ∀ S S1 S2 S3 : Finset ℝ²,
      Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 →
      ∀ T' : Finset (S × S × S),
        (T' : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        (∀ e ∈ T', (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
          (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
          (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0) →
        T'.card ≤ S1.card * S2.card ∧ T'.card ≤ S1.card * S3.card ∧ T'.card ≤ S2.card * S3.card := by
  intro S S1 S2 S3 hdisj T' hinj hT
  have h12 : T'.card ≤ S1.card * S2.card := by
    calc T'.card = (T'.image (fun e => ((e.1 : ℝ²), (e.2.1 : ℝ²)))).card :=
          (Finset.card_image_of_injOn fun a ha b hb hab => by
            simp only [Prod.mk.injEq] at hab; exact hinj ha hb (by dsimp only; rw [hab.1, hab.2])).symm
      _ ≤ (S1 ×ˢ S2).card := Finset.card_le_card fun x hx => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_product.mpr ⟨(hT e he).1, (hT e he).2.1⟩
      _ = S1.card * S2.card := Finset.card_product S1 S2
  have h13 : T'.card ≤ S1.card * S3.card := by
    calc T'.card = (T'.image (fun e => ((e.1 : ℝ²), (e.2.2 : ℝ²)))).card :=
          (Finset.card_image_of_injOn fun a ha b hb hab => by
            simp only [Prod.mk.injEq] at hab
            have da := t5_trip_distinct_x S S1 S2 S3 hdisj T' hT a (Finset.mem_coe.mp ha)
            have db := t5_trip_distinct_x S S1 S2 S3 hdisj T' hT b (Finset.mem_coe.mp hb)
            have hLa := line_eq_of_mem_of_ne da.1 da.2.1 (hT a (Finset.mem_coe.mp ha)).2.2.2.1
            have hLb := line_eq_of_mem_of_ne db.1 db.2.1 (hT b (Finset.mem_coe.mp hb)).2.2.2.1
            exact hinj ha hb (by dsimp only; rw [hLa, hLb, hab.1, hab.2])).symm
      _ ≤ (S1 ×ˢ S3).card := Finset.card_le_card fun x hx => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_product.mpr ⟨(hT e he).1, (hT e he).2.2.1⟩
      _ = S1.card * S3.card := Finset.card_product S1 S3
  have h23 : T'.card ≤ S2.card * S3.card := by
    calc T'.card = (T'.image (fun e => ((e.2.1 : ℝ²), (e.2.2 : ℝ²)))).card :=
          (Finset.card_image_of_injOn fun a ha b hb hab => by
            simp only [Prod.mk.injEq] at hab
            have da := t5_trip_distinct_x S S1 S2 S3 hdisj T' hT a (Finset.mem_coe.mp ha)
            have db := t5_trip_distinct_x S S1 S2 S3 hdisj T' hT b (Finset.mem_coe.mp hb)
            have hLa : line[ℝ, (a.1 : ℝ²), (a.2.1 : ℝ²)] = line[ℝ, (a.2.1 : ℝ²), (a.2.2 : ℝ²)] := by
              rw [Set.pair_comm]; exact line_eq_of_mem_of_ne da.1.symm da.2.2.1
                (by rw [Set.pair_comm]; exact (hT a (Finset.mem_coe.mp ha)).2.2.2.1)
            have hLb : line[ℝ, (b.1 : ℝ²), (b.2.1 : ℝ²)] = line[ℝ, (b.2.1 : ℝ²), (b.2.2 : ℝ²)] := by
              rw [Set.pair_comm]; exact line_eq_of_mem_of_ne db.1.symm db.2.2.1
                (by rw [Set.pair_comm]; exact (hT b (Finset.mem_coe.mp hb)).2.2.2.1)
            exact hinj ha hb (by dsimp only; rw [hLa, hLb, hab.1, hab.2])).symm
      _ ≤ (S2 ×ˢ S3).card := Finset.card_le_card fun x hx => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_product.mpr ⟨(hT e he).2.1, (hT e he).2.2.1⟩
      _ = S2.card * S3.card := Finset.card_product S2 S3
  exact ⟨h12, h13, h23⟩

theorem t5_trip_star_cap :
    ∀ S S1 S2 S3 : Finset ℝ², ∀ T' : Finset (S × S × S),
      (T' : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T', (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3) →
      ∀ p : S, (T'.filter (fun e => e.1 = p)).card ≤ S2.card ∧
        (T'.filter (fun e => e.2.1 = p)).card ≤ S1.card := by
  intro S S1 S2 S3 T' hinj hT p
  refine ⟨?_, ?_⟩
  · let F := T'.filter (fun e => e.1 = p)
    calc F.card = (F.image (fun e => (e.2.1 : ℝ²))).card := (Finset.card_image_of_injOn fun a ha b hb hab => by
          obtain ⟨haT, hap⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
          obtain ⟨hbT, hbp⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
          exact hinj haT hbT (by dsimp only; rw [hap, hbp, hab])).symm
      _ ≤ S2.card := Finset.card_le_card fun x hx => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          exact (hT e (Finset.mem_filter.mp he).1).2.1
  · let F := T'.filter (fun e => e.2.1 = p)
    calc F.card = (F.image (fun e => (e.1 : ℝ²))).card := (Finset.card_image_of_injOn fun a ha b hb hab => by
          obtain ⟨haT, hap⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
          obtain ⟨hbT, hbp⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
          exact hinj haT hbT (by dsimp only; rw [hap, hbp, hab])).symm
      _ ≤ S1.card := Finset.card_le_card fun x hx => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          exact (hT e (Finset.mem_filter.mp he).1).1

theorem t5_trip_slope_det :
    ∀ S : Finset ℝ², ∀ T' : Finset (S × S × S),
      (∀ e ∈ T', (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      ∀ e ∈ T', ((e.2.2 : ℝ²) 1 - (e.1 : ℝ²) 1) * ((e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0) =
        ((e.2.1 : ℝ²) 1 - (e.1 : ℝ²) 1) * ((e.2.2 : ℝ²) 0 - (e.1 : ℝ²) 0) := by
  intro S T' hT e he
  obtain ⟨t, hlin⟩ := exists_lineMap_of_mem_line (hT e he)
  have hx : (e.2.2 : ℝ²) 0 = (1 - t) * (e.1 : ℝ²) 0 + t * (e.2.1 : ℝ²) 0 := by
    have := congrArg (fun v : ℝ² => v 0) hlin; simpa using this
  have hy : (e.2.2 : ℝ²) 1 = (1 - t) * (e.1 : ℝ²) 1 + t * (e.2.1 : ℝ²) 1 := by
    have := congrArg (fun v : ℝ² => v 1) hlin; simpa using this
  rw [hx, hy]; ring

theorem t5_trip_line_four :
    ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
      ∀ T' : Finset (S × S × S),
        (∀ e ∈ T', line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        ∀ e ∈ T', (S.filter (fun p => p ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])).card = 4 :=
  fun _ _ _ hT e he => four_card_on_line (hT e he)

theorem t5_trip_dual_weight :
    ∀ h1 h2 h3 s1 t : ℝ,
      h3 = (1 - s1) * h1 + s1 * h2 →
      t * h3 = s1 * h2 →
      (1 - t) * h3 = (1 - s1) * h1 := by
  intro h1 h2 h3 s1 t hsum hmul
  linarith

theorem t5_trip_nonempty_parts :
    ∀ ρ : ℝ, 0 < ρ → ∀ S S1 S2 S3 : Finset ℝ², 1 ≤ S.card →
      ∀ T' : Finset (S × S × S), ρ * (S.card : ℝ) ^ 2 ≤ T'.card →
        (∀ e ∈ T', (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3) →
        1 ≤ S1.card ∧ 1 ≤ S2.card ∧ 1 ≤ S3.card := by
  intro ρ hρ S S1 S2 S3 hS1 T' hcard hT
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (by omega)
  have hTpos : (0 : ℝ) < T'.card := lt_of_lt_of_le (by positivity) hcard
  obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hTpos)
  obtain ⟨h1, h2, h3⟩ := hT e he
  exact ⟨Finset.card_pos.mpr ⟨_, h1⟩, Finset.card_pos.mpr ⟨_, h2⟩, Finset.card_pos.mpr ⟨_, h3⟩⟩

end Scratch101W6A2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R1_H3_R2.H3 := Scratch101W6A2.t5_trip_dual_weight
