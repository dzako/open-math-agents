import OMAStatements.S_mo_131310

open Finset SimpleGraph Filter Real
open scoped Topology Classical
open OMA.S_mo_131310 OMA.S_mo_131310.BondTransfer OMA.S_mo_131310.TerminalCut
  OMA.S_mo_131310.TerminalModel OMA.S_mo_131310.CutFinite OMA.S_mo_131310.CutLimit

namespace OMA.S_mo_131310_Proof

-- ============================================================================
-- Section 1: Product Bernoulli probability on Finset E
-- ============================================================================

private lemma weight_nonneg {E : Type*} [Fintype E] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (D : Finset E) : 0 ≤ weight p D := by
  unfold weight
  refine Finset.prod_nonneg fun e _ => ?_
  split_ifs <;> linarith

private lemma sum_prod_bool {E : Type*} [Fintype E] [DecidableEq E] (f : E → Bool → ℝ) :
    (∑ D : Finset E, ∏ e : E, f e (decide (e ∈ D))) = ∏ e : E, (f e true + f e false) := by
  have heq : (∏ e : E, (f e true + f e false)) =
      ∑ D ∈ (Finset.univ : Finset E).powerset,
        (∏ e ∈ D, f e true) * (∏ e ∈ Finset.univ \ D, f e false) := by
    rw [Finset.prod_add]
  rw [heq]
  have hpow : (Finset.univ : Finset (Finset E)) = (Finset.univ : Finset E).powerset := by
    ext D; simp
  rw [← hpow]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [← Finset.prod_mul_prod_compl D (fun e => f e (decide (e ∈ D)))]
  have h1 : (∏ e ∈ D, f e (decide (e ∈ D))) = ∏ e ∈ D, f e true :=
    Finset.prod_congr rfl fun e he => by simp [he]
  have h2 : (∏ e ∈ Dᶜ, f e (decide (e ∈ D))) = ∏ e ∈ Finset.univ \ D, f e false := by
    have hc : Dᶜ = Finset.univ \ D := by ext e; simp
    rw [hc]
    exact Finset.prod_congr rfl fun e he => by
      have hne : e ∉ D := (Finset.mem_sdiff.mp he).2
      simp [hne]
  rw [h1, h2]

private lemma sum_weight {E : Type*} [Fintype E] [DecidableEq E] (p : ℝ) :
    (∑ D : Finset E, weight p D) = 1 := by
  have h := sum_prod_bool (fun (_ : E) b => if b then p else 1 - p)
  have hlhs : (∑ D : Finset E, weight p D) =
      ∑ D : Finset E, ∏ e : E, (if decide (e ∈ D) then p else 1 - p) := by
    refine Finset.sum_congr rfl fun D _ => ?_
    unfold weight
    exact Finset.prod_congr rfl fun e _ => by by_cases he : e ∈ D <;> simp [he]
  rw [hlhs, h]
  simp

private lemma prob_compl {E : Type*} [Fintype E] [DecidableEq E] (p : ℝ) (G : Finset E → Prop) :
    prob p (fun D => ¬ G D) = 1 - prob p G := by
  unfold prob
  refine eq_sub_of_add_eq ?_
  rw [← sum_weight (E := E) p, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun D _ => ?_
  by_cases hG : G D <;> simp [hG]

private lemma prob_mono {E : Type*} [Fintype E] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {G₁ G₂ : Finset E → Prop} (h : ∀ D, G₁ D → G₂ D) :
    prob p G₁ ≤ prob p G₂ := by
  unfold prob
  refine Finset.sum_le_sum fun D _ => ?_
  by_cases h1 : G₁ D
  · rw [if_pos h1, if_pos (h D h1)]
  · rw [if_neg h1]
    split_ifs
    · exact weight_nonneg hp0 hp1 D
    · exact le_rfl

private lemma prob_or_le {E : Type*} [Fintype E] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (G₁ G₂ : Finset E → Prop) :
    prob p (fun D => G₁ D ∨ G₂ D) ≤ prob p G₁ + prob p G₂ := by
  unfold prob
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun D _ => ?_
  have hw := weight_nonneg hp0 hp1 D
  by_cases h1 : G₁ D <;> by_cases h2 : G₂ D <;> simp [h1, h2]
  linarith

private lemma prob_exists_le {E α : Type*} [Fintype E] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Finset α) (G : α → Finset E → Prop) :
    prob p (fun D => ∃ a ∈ s, G a D) ≤ ∑ a ∈ s, prob p (G a) := by
  unfold prob
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun D _ => ?_
  by_cases hex : ∃ a ∈ s, G a D
  · rw [if_pos hex]
    obtain ⟨a₀, ha₀, hGa₀⟩ := hex
    have hle : (if G a₀ D then weight p D else 0) ≤ ∑ a ∈ s, if G a D then weight p D else 0 :=
      Finset.single_le_sum (f := fun a => if G a D then weight p D else 0)
        (fun a _ => by split_ifs <;> [exact weight_nonneg hp0 hp1 D; exact le_rfl]) ha₀
    rwa [if_pos hGa₀] at hle
  · rw [if_neg hex]
    exact Finset.sum_nonneg fun a _ => by split_ifs <;> [exact weight_nonneg hp0 hp1 D; exact le_rfl]

private lemma sum_weight_ind_and_mgf {E : Type*} [Fintype E] [DecidableEq E] (p : ℝ)
    (T B : Finset E) (hdisj : Disjoint T B) :
    (∑ D : Finset E, weight p D * (if T ⊆ D then (1 : ℝ) else 0) * ((1 / 2 : ℝ) ^ (D ∩ B).card)) =
      p ^ T.card * (1 - p / 2) ^ B.card := by
  let f : E → Bool → ℝ := fun e b =>
    (if b then p else 1 - p) *
    (if e ∈ T then (if b then 1 else 0) else 1) *
    (if e ∈ B then (if b then (1 / 2 : ℝ) else 1) else 1)
  have h1 := sum_prod_bool f
  have hlhs : (∑ D : Finset E, weight p D * (if T ⊆ D then (1 : ℝ) else 0) * ((1 / 2 : ℝ) ^ (D ∩ B).card)) =
      ∑ D : Finset E, ∏ e : E, f e (decide (e ∈ D)) := by
    refine Finset.sum_congr rfl fun D _ => ?_
    simp only [f, Finset.prod_mul_distrib]
    have hp1 : (∏ e : E, if decide (e ∈ D) then p else 1 - p) = weight p D := by
      unfold weight
      exact Finset.prod_congr rfl fun e _ => by by_cases he : e ∈ D <;> simp [he]
    have hp2 : (∏ e : E, if e ∈ T then (if decide (e ∈ D) then (1 : ℝ) else 0) else 1) =
        if T ⊆ D then 1 else 0 := by
      by_cases hTD : T ⊆ D
      · rw [if_pos hTD]
        exact Finset.prod_eq_one fun e _ => by
          by_cases he : e ∈ T
          · simp [he, hTD he]
          · simp [he]
      · rw [if_neg hTD]
        rw [Finset.not_subset] at hTD
        obtain ⟨e₀, he₀T, he₀D⟩ := hTD
        exact Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [he₀T, he₀D])
    have hp3 : (∏ e : E, if e ∈ B then (if decide (e ∈ D) then (1 / 2 : ℝ) else 1) else 1) =
        (1 / 2 : ℝ) ^ (D ∩ B).card := by
      have hfilt : (∏ e : E, if e ∈ B then (if decide (e ∈ D) then (1 / 2 : ℝ) else 1) else 1) =
          ∏ e ∈ D ∩ B, (1 / 2 : ℝ) := by
        rw [← Finset.prod_subset (Finset.subset_univ (D ∩ B))]
        · exact Finset.prod_congr rfl fun e he => by
            rcases Finset.mem_inter.mp he with ⟨heD, heB⟩; simp [heD, heB]
        · intro e _ hne
          by_cases heB : e ∈ B
          · have heD : e ∉ D := fun h => hne (Finset.mem_inter.mpr ⟨h, heB⟩)
            simp [heB, heD]
          · simp [heB]
      rw [hfilt, Finset.prod_const]
    rw [hp1, hp2, hp3]
  rw [hlhs, h1]
  have hprod : ∀ e : E, f e true + f e false =
      (if e ∈ T then p else 1) * (if e ∈ B then 1 - p / 2 else 1) := by
    intro e
    by_cases hT : e ∈ T
    · have hB : e ∉ B := Finset.disjoint_left.mp hdisj hT
      simp [f, hT, hB]
    · by_cases hB : e ∈ B
      · simp [f, hT, hB]; ring
      · simp [f, hT, hB]
  simp_rw [hprod, Finset.prod_mul_distrib]
  have hTprod : (∏ e : E, if e ∈ T then p else 1) = p ^ T.card := by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  have hBprod : (∏ e : E, if e ∈ B then 1 - p / 2 else 1) = (1 - p / 2) ^ B.card := by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [hTprod, hBprod]

private lemma prob_tree_and_small_cut {E : Type*} [Fintype E] [DecidableEq E] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (T B : Finset E) (hdisj : Disjoint T B) (L : ℝ) :
    prob p (fun D => T ⊆ D ∧ ((D ∩ B).card : ℝ) ≤ L) ≤
      Real.exp (L * Real.log 2 - (B.card : ℝ) * p / 2) * p ^ T.card := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hmarkov : prob p (fun D => T ⊆ D ∧ ((D ∩ B).card : ℝ) ≤ L) ≤
      (2 : ℝ) ^ L * (∑ D : Finset E, weight p D * (if T ⊆ D then (1 : ℝ) else 0) * ((1 / 2 : ℝ) ^ (D ∩ B).card)) := by
    unfold prob
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun D _ => ?_
    have hw := weight_nonneg hp0 hp1 D
    by_cases h : T ⊆ D ∧ ((D ∩ B).card : ℝ) ≤ L
    · rw [if_pos h, if_pos h.1, mul_one]
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ L * (1 / 2 : ℝ) ^ (D ∩ B).card := by
        have h1 : (2 : ℝ) ^ ((D ∩ B).card : ℝ) ≤ (2 : ℝ) ^ L :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h.2
        have h2 : (2 : ℝ) ^ ((D ∩ B).card : ℝ) * (1 / 2 : ℝ) ^ (D ∩ B).card = 1 := by
          rw [Real.rpow_natCast, ← mul_pow]; norm_num
        have hpos : 0 ≤ (1 / 2 : ℝ) ^ (D ∩ B).card := by positivity
        nlinarith
      nlinarith
    · rw [if_neg h]
      have : 0 ≤ (2 : ℝ) ^ L := Real.rpow_nonneg (by norm_num) L
      have : 0 ≤ if T ⊆ D then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      have : 0 ≤ (1 / 2 : ℝ) ^ (D ∩ B).card := by positivity
      positivity
  rw [sum_weight_ind_and_mgf p T B hdisj] at hmarkov
  have hexp1 : (2 : ℝ) ^ L = Real.exp (L * Real.log 2) := by
    rw [Real.rpow_def_of_pos h2pos, mul_comm]
  have hexp2 : (1 - p / 2) ^ B.card ≤ Real.exp (-((B.card : ℝ) * p / 2)) := by
    have hbase : 1 - p / 2 ≤ Real.exp (-(p / 2)) := by
      have := Real.add_one_le_exp (-(p / 2))
      linarith
    have hnonneg : 0 ≤ 1 - p / 2 := by linarith
    calc (1 - p / 2) ^ B.card
        ≤ (Real.exp (-(p / 2))) ^ B.card := pow_le_pow_left₀ hnonneg hbase _
      _ = Real.exp ((B.card : ℝ) * -(p / 2)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-((B.card : ℝ) * p / 2)) := by congr 1; ring
  calc prob p (fun D => T ⊆ D ∧ ((D ∩ B).card : ℝ) ≤ L)
      ≤ Real.exp (L * Real.log 2) * (p ^ T.card * (1 - p / 2) ^ B.card) := by
        rw [← hexp1]; exact hmarkov
    _ ≤ Real.exp (L * Real.log 2) * (p ^ T.card * Real.exp (-((B.card : ℝ) * p / 2))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp2 (pow_nonneg hp0 _))
          (Real.exp_nonneg _)
    _ = Real.exp (L * Real.log 2 - (B.card : ℝ) * p / 2) * p ^ T.card := by
        rw [sub_eq_add_neg, Real.exp_add]; ring

private lemma sum_weight_mem {E : Type*} [Fintype E] [DecidableEq E] (p : ℝ) (e₀ : E) :
    (∑ D : Finset E, weight p D * (if e₀ ∈ D then (1 : ℝ) else 0)) = p := by
  have h := sum_weight_ind_and_mgf p {e₀} ∅ (Finset.disjoint_empty_right _)
  simpa using h

private lemma sum_weight_mem_two {E : Type*} [Fintype E] [DecidableEq E] (p : ℝ) {e₁ e₂ : E} (hne : e₁ ≠ e₂) :
    (∑ D : Finset E, weight p D * (if e₁ ∈ D then (1 : ℝ) else 0) * (if e₂ ∈ D then (1 : ℝ) else 0)) = p ^ 2 := by
  have h := sum_weight_ind_and_mgf p {e₁, e₂} ∅ (Finset.disjoint_empty_right _)
  have hcard : ({e₁, e₂} : Finset E).card = 2 := Finset.card_pair hne
  simp only [Finset.inter_empty, Finset.card_empty, pow_zero, mul_one, hcard] at h
  rw [← h]
  refine Finset.sum_congr rfl fun D _ => ?_
  by_cases h1 : e₁ ∈ D <;> by_cases h2 : e₂ ∈ D <;>
    simp [h1, h2, Finset.insert_subset_iff]

private lemma prob_chebyshev {E : Type*} [Fintype E] [DecidableEq E] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (B : Finset E) {δ : ℝ} (hδ : 0 < δ) :
    prob p (fun D => δ ≤ |((D ∩ B).card : ℝ) - (B.card : ℝ) * p|) ≤ (B.card : ℝ) * p / δ ^ 2 := by
  have hvar : (∑ D : Finset E, weight p D * (((D ∩ B).card : ℝ) - (B.card : ℝ) * p) ^ 2) =
      (B.card : ℝ) * p * (1 - p) := by
    have hcard_eq : ∀ D : Finset E, ((D ∩ B).card : ℝ) - (B.card : ℝ) * p =
        ∑ e ∈ B, ((if e ∈ D then (1 : ℝ) else 0) - p) := by
      intro D
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have : (∑ e ∈ B, if e ∈ D then (1 : ℝ) else 0) = ((D ∩ B).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        have : B.filter (fun e => e ∈ D) = D ∩ B := by ext e; simp [and_comm]
        rw [this]
      exact this.symm
    simp_rw [hcard_eq]
    have hsq : ∀ D : Finset E, (∑ e ∈ B, ((if e ∈ D then (1 : ℝ) else 0) - p)) ^ 2 =
        ∑ e₁ ∈ B, ∑ e₂ ∈ B, ((if e₁ ∈ D then (1 : ℝ) else 0) - p) * ((if e₂ ∈ D then (1 : ℝ) else 0) - p) := by
      intro D; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    simp_rw [hsq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ e₁ ∈ B,
        (∑ D : Finset E, ∑ e₂ ∈ B,
          weight p D * (((if e₁ ∈ D then (1 : ℝ) else 0) - p) * ((if e₂ ∈ D then (1 : ℝ) else 0) - p))) =
        p * (1 - p) := by
      intro e₁ he₁
      rw [Finset.sum_comm, Finset.sum_eq_single e₁]
      · have hterm : ∀ D : Finset E,
            weight p D * (((if e₁ ∈ D then (1 : ℝ) else 0) - p) * ((if e₁ ∈ D then (1 : ℝ) else 0) - p)) =
            (1 - 2 * p) * (weight p D * (if e₁ ∈ D then (1 : ℝ) else 0)) + p ^ 2 * weight p D := by
          intro D; by_cases h : e₁ ∈ D <;> simp [h] <;> ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_weight_mem, sum_weight]
        ring
      · intro e₂ _ hne
        have hterm : ∀ D : Finset E,
            weight p D * (((if e₁ ∈ D then (1 : ℝ) else 0) - p) * ((if e₂ ∈ D then (1 : ℝ) else 0) - p)) =
            weight p D * (if e₁ ∈ D then (1 : ℝ) else 0) * (if e₂ ∈ D then (1 : ℝ) else 0) -
            p * (weight p D * (if e₁ ∈ D then (1 : ℝ) else 0)) -
            p * (weight p D * (if e₂ ∈ D then (1 : ℝ) else 0)) +
            p ^ 2 * weight p D := by
          intro D; ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          sum_weight_mem_two p (Ne.symm hne), sum_weight_mem, sum_weight]
        ring
      · intro h; exact absurd he₁ h
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hmarkov : δ ^ 2 * prob p (fun D => δ ≤ |((D ∩ B).card : ℝ) - (B.card : ℝ) * p|) ≤
      (B.card : ℝ) * p * (1 - p) := by
    rw [← hvar]
    unfold prob
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun D _ => ?_
    have hw := weight_nonneg hp0 hp1 D
    by_cases h : δ ≤ |((D ∩ B).card : ℝ) - (B.card : ℝ) * p|
    · rw [if_pos h]
      have hsq : δ ^ 2 ≤ (((D ∩ B).card : ℝ) - (B.card : ℝ) * p) ^ 2 := by
        rw [← sq_abs (((D ∩ B).card : ℝ) - (B.card : ℝ) * p)]
        exact pow_le_pow_left₀ (le_of_lt hδ) h 2
      nlinarith
    · rw [if_neg h, mul_zero]
      exact mul_nonneg hw (sq_nonneg _)
  have hle : (B.card : ℝ) * p * (1 - p) ≤ (B.card : ℝ) * p := by
    have : 0 ≤ (B.card : ℝ) * p := by positivity
    nlinarith
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  rw [le_div_iff₀ hδ2]
  linarith

-- ============================================================================
-- Section 2: Graph cuts and BFS spanning trees on SimpleGraph (Fin n)
-- ============================================================================

private def incEdges {n : ℕ} (v : V n) : Finset (E n) :=
  (Finset.univ.erase v).image (fun w => s(v, w))

private lemma incEdges_card {n : ℕ} (v : V n) : (incEdges v).card = n - 1 := by
  unfold incEdges
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  · intro w₁ w₂ h
    have := Sym2.eq_iff.mp h
    rcases this with ⟨_, rfl⟩ | ⟨h1, h2⟩
    · rfl
    · exact h2.trans h1

private lemma degree_graph_eq_card_inter {n : ℕ} (D : Finset (E n)) (v : V n) :
    (graph D).degree v = (D ∩ incEdges v).card := by
  have h1 : (graph D).degree v = ((graph D).neighborFinset v).card := rfl
  rw [h1]
  refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hne : w ≠ v := hw.ne.symm
    have hmemD : s(v, w) ∈ D := by
      have : s(v, w) ∈ (D : Set (E n)) := hw.1
      exact this
    exact Finset.mem_inter.mpr ⟨hmemD, Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ w⟩, rfl⟩⟩
  · intro w₁ _ w₂ _ h
    rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨h1, h2⟩
    · rfl
    · exact h2.trans h1
  · intro e he
    rcases Finset.mem_inter.mp he with ⟨heD, heI⟩
    rcases Finset.mem_image.mp heI with ⟨w, hw, rfl⟩
    have hne : w ≠ v := (Finset.mem_erase.mp hw).1
    refine ⟨w, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact ⟨heD, hne.symm⟩

private lemma exists_min_degree_cut {n : ℕ} (G : SimpleGraph (V n)) {s t : V n} (hst : s ≠ t) :
    ∃ F : Finset (E n), F ⊆ G.edgeFinset ∧ F.card = min (G.degree s) (G.degree t) ∧
      ¬ (G.deleteEdges (↑F)).Reachable s t := by
  by_cases hle : G.degree s ≤ G.degree t
  · refine ⟨G.incidenceFinset s, ?_, ?_, ?_⟩
    · intro e he
      exact G.mem_edgeFinset.mpr ((G.mem_incidenceFinset s e).mp he).1
    · rw [min_eq_left hle, G.card_incidenceFinset_eq_degree s]
    · intro hreach
      obtain ⟨w⟩ := hreach
      cases w with
      | nil => exact hst rfl
      | @cons _ v _ hadj _ =>
        have hdel := (SimpleGraph.deleteEdges_adj.mp hadj).2
        have hedge : s(s, v) ∈ G.incidenceFinset s :=
          (G.mem_incidenceFinset s _).mpr ⟨(SimpleGraph.deleteEdges_adj.mp hadj).1, Sym2.mem_mk_left s v⟩
        exact hdel hedge
  · refine ⟨G.incidenceFinset t, ?_, ?_, ?_⟩
    · intro e he
      exact G.mem_edgeFinset.mpr ((G.mem_incidenceFinset t e).mp he).1
    · rw [min_eq_right (le_of_not_ge hle), G.card_incidenceFinset_eq_degree t]
    · intro hreach
      obtain ⟨w⟩ := hreach.symm
      cases w with
      | nil => exact hst rfl
      | @cons _ v _ hadj _ =>
        have hdel := (SimpleGraph.deleteEdges_adj.mp hadj).2
        have hedge : s(t, v) ∈ G.incidenceFinset t :=
          (G.mem_incidenceFinset t _).mpr ⟨(SimpleGraph.deleteEdges_adj.mp hadj).1, Sym2.mem_mk_left t v⟩
        exact hdel hedge

private def cutEdges {n : ℕ} (S : Finset (V n)) : Finset (E n) :=
  (S ×ˢ Sᶜ).image (fun p => s(p.1, p.2))

private lemma cutEdges_card {n : ℕ} (S : Finset (V n)) :
    (cutEdges S).card = S.card * (n - S.card) := by
  unfold cutEdges
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_compl, Fintype.card_fin]
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_product.mp hp₁ with ⟨h1S, h1C⟩
    rcases Finset.mem_product.mp hp₂ with ⟨h2S, h2C⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso; rw [h1] at h1S; exact (Finset.mem_compl.mp h2C) h1S

private lemma cutEdges_compl {n : ℕ} (S : Finset (V n)) :
    cutEdges Sᶜ = cutEdges S := by
  ext e
  simp only [cutEdges, Finset.mem_image, Finset.mem_product, Finset.mem_compl, compl_compl]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact ⟨⟨b, a⟩, ⟨hb, ha⟩, Sym2.eq_swap⟩
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact ⟨⟨b, a⟩, ⟨hb, ha⟩, Sym2.eq_swap⟩

private def insideGraph {n : ℕ} (G : SimpleGraph (V n)) (S : Finset (V n)) : SimpleGraph (V n) where
  Adj u v := G.Adj u v ∧ u ∈ S ∧ v ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

private lemma exists_spanning_tree_of_connected {n : ℕ} (D : Finset (E n)) (S : Finset (V n))
    (r : V n) (hr : r ∈ S)
    (hconn : ∀ v ∈ S, (insideGraph (graph D) S).Reachable r v) :
    ∃ par : {v : V n // v ∈ S.erase r} → {u : V n // u ∈ S},
      let T : Finset (E n) := Finset.univ.image (fun v : {v : V n // v ∈ S.erase r} => s(v.1, (par v).1))
      T.card = S.card - 1 ∧ T ⊆ D ∧ Disjoint T (cutEdges S) := by
  let H := insideGraph (graph D) S
  have hdist_ex : ∀ v ∈ S, ∃ d : ℕ, ∃ w : H.Walk r v, w.length = d := fun v hv => by
    obtain ⟨w⟩ := hconn v hv
    exact ⟨w.length, w, rfl⟩
  let distS : ∀ v ∈ S, ℕ := fun v hv => Nat.find (hdist_ex v hv)
  have hdist_spec : ∀ v (hv : v ∈ S), ∃ w : H.Walk r v, w.length = distS v hv :=
    fun v hv => Nat.find_spec (hdist_ex v hv)
  have hdist_min : ∀ v (hv : v ∈ S) (w : H.Walk r v), distS v hv ≤ w.length :=
    fun v hv w => Nat.find_min' (hdist_ex v hv) ⟨w, rfl⟩
  have hparent : ∀ v : {v : V n // v ∈ S.erase r},
      ∃ u : {u : V n // u ∈ S}, H.Adj u.1 v.1 ∧ distS u.1 u.2 < distS v.1 (Finset.mem_of_mem_erase v.2) := by
    intro ⟨v, hv⟩
    have hvS : v ∈ S := Finset.mem_of_mem_erase hv
    have hvr : v ≠ r := (Finset.mem_erase.mp hv).1
    obtain ⟨w, hw⟩ := hdist_spec v hvS
    cases hrev : w.reverse with
    | nil =>
      exfalso
      have hne : w.length ≠ 0 := by
        intro h0
        cases w with
        | nil => exact hvr rfl
        | cons _ _ => simp at h0
      have h := congr_arg SimpleGraph.Walk.length hrev
      simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil] at h
      exact hne h
    | @cons _ u _ hadj p =>
      have huS : u ∈ S := hadj.2.2
      refine ⟨⟨u, huS⟩, hadj.symm, ?_⟩
      have hlen : p.reverse.length + 1 = w.length := by
        have h := congr_arg SimpleGraph.Walk.length hrev
        simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at h
        rw [SimpleGraph.Walk.length_reverse]
        omega
      have hle : distS u huS ≤ p.reverse.length := hdist_min u huS p.reverse
      dsimp only
      omega
  let par : {v : V n // v ∈ S.erase r} → {u : V n // u ∈ S} := fun v => Classical.choose (hparent v)
  have hpar_adj : ∀ v, H.Adj (par v).1 v.1 := fun v => (Classical.choose_spec (hparent v)).1
  have hpar_lt : ∀ v, distS (par v).1 (par v).2 < distS v.1 (Finset.mem_of_mem_erase v.2) :=
    fun v => (Classical.choose_spec (hparent v)).2
  refine ⟨par, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective]
    · rw [Finset.card_univ, Fintype.card_coe, Finset.card_erase_of_mem hr]
    · intro v₁ v₂ heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h1
      · exfalso
        have hlt1 := hpar_lt v₁
        have hlt2 := hpar_lt v₂
        have hdist_congr : ∀ {a b : V n} (ha : a ∈ S) (hb : b ∈ S), a = b → distS a ha = distS b hb :=
          fun _ _ h => by subst h; rfl
        have heq1 : distS (par v₁).1 (par v₁).2 = distS v₂.1 (Finset.mem_of_mem_erase v₂.2) :=
          hdist_congr (par v₁).2 (Finset.mem_of_mem_erase v₂.2) h2
        have heq2 : distS (par v₂).1 (par v₂).2 = distS v₁.1 (Finset.mem_of_mem_erase v₁.2) :=
          hdist_congr (par v₂).2 (Finset.mem_of_mem_erase v₁.2) h1.symm
        omega
  · intro e he
    rcases Finset.mem_image.mp he with ⟨v, _, rfl⟩
    have hadj : (graph D).Adj (par v).1 v.1 := (hpar_adj v).1
    have hmem : s((par v).1, v.1) ∈ D := hadj.1
    rwa [Sym2.eq_swap] at hmem
  · rw [Finset.disjoint_left]
    intro e heT heC
    rcases Finset.mem_image.mp heT with ⟨v, _, rfl⟩
    rcases Finset.mem_image.mp heC with ⟨⟨a, b⟩, hab, heq⟩
    rcases Finset.mem_product.mp hab with ⟨haS, hbC⟩
    have hvS : v.1 ∈ S := Finset.mem_of_mem_erase v.2
    have hparS : (par v).1 ∈ S := (par v).2
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
    · rw [h2] at hbC; exact (Finset.mem_compl.mp hbC) hparS
    · rw [h2] at hbC; exact (Finset.mem_compl.mp hbC) hvS

private lemma not_exact_implies_bad_cut {n : ℕ} (D : Finset (E n)) (s t : V n) (_hst : s ≠ t)
    (hnot : ¬ TerminalModel.exact (graph D) s t) :
    ∃ (r : V n), (r = s ∨ r = t) ∧
      ∃ S : Finset (V n), r ∈ S ∧ 2 ≤ S.card ∧ S.card ≤ n / 2 ∧
        (∀ v ∈ S, (insideGraph (graph D) S).Reachable r v) ∧
        (D ∩ cutEdges S).card < min ((graph D).degree s) ((graph D).degree t) := by
  unfold TerminalModel.exact at hnot
  push Not at hnot
  obtain ⟨F, hF_not, hF_lt⟩ := hnot
  let G := graph D
  let C : Finset (V n) := Finset.univ.filter (fun v => (G.deleteEdges (↑F)).Reachable s v)
  have hsC : s ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ s, SimpleGraph.Reachable.refl s⟩
  have htC : t ∉ C := fun h => hF_not (Finset.mem_filter.mp h).2
  have hcutC : (D ∩ cutEdges C).card ≤ F.card := by
    refine Finset.card_le_card fun e he => ?_
    rcases Finset.mem_inter.mp he with ⟨heD, heC⟩
    rcases Finset.mem_image.mp heC with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨haC, hbC⟩
    have hne : a ≠ b := fun h => by subst h; exact (Finset.mem_compl.mp hbC) haC
    have hadj : G.Adj a b := ⟨heD, hne⟩
    by_contra hnotF
    have hdel : (G.deleteEdges (↑F)).Adj a b := SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hnotF⟩
    have hreach : (G.deleteEdges (↑F)).Reachable s b :=
      (Finset.mem_filter.mp haC).2.trans hdel.reachable
    exact (Finset.mem_compl.mp hbC) (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hreach⟩)
  -- Helper: pass to connected component of a vertex inside a cut
  have hcomp_reduce : ∀ (r : V n) (A : Finset (V n)), r ∈ A →
      let A₀ := Finset.univ.filter (fun v => (insideGraph G A).Reachable r v)
      r ∈ A₀ ∧ A₀ ⊆ A ∧
      (∀ v ∈ A₀, (insideGraph G A₀).Reachable r v) ∧
      (D ∩ cutEdges A₀).card ≤ (D ∩ cutEdges A).card := by
    intro r A hrA A₀
    have hrA₀ : r ∈ A₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ r, SimpleGraph.Reachable.refl r⟩
    have hwalk_in : ∀ {u : V n} (w : (insideGraph G A).Walk r u),
        ∀ x ∈ w.support, x ∈ A₀ := by
      intro u w x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, ⟨w.takeUntil x hx⟩⟩
    have hsub' : A₀ ⊆ A := fun v hv => by
      obtain ⟨w⟩ := (Finset.mem_filter.mp hv).2
      cases hrev : w.reverse with
      | nil =>
        cases w with
        | nil => exact hrA
        | cons _ _ => simp at hrev
      | cons hadj _ => exact hadj.2.1
    have hconnA₀ : ∀ v ∈ A₀, (insideGraph G A₀).Reachable r v := by
      intro v hv
      obtain ⟨w⟩ := (Finset.mem_filter.mp hv).2
      have htransfer : ∀ {a b : V n} (p : (insideGraph G A).Walk a b),
          (∀ x ∈ p.support, x ∈ A₀) → (insideGraph G A₀).Reachable a b := by
        intro a b p hp
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hadj q ih =>
          have hxA₀ : x ∈ A₀ := hp x (by simp)
          have hyA₀ : y ∈ A₀ := hp y (by simp)
          have hadj' : (insideGraph G A₀).Adj x y := ⟨hadj.1, hxA₀, hyA₀⟩
          exact hadj'.reachable.trans (ih fun t ht => hp t (by simp [ht]))
      exact htransfer w (hwalk_in w)
    have hcut_le : (D ∩ cutEdges A₀).card ≤ (D ∩ cutEdges A).card := by
      refine Finset.card_le_card fun e he => ?_
      rcases Finset.mem_inter.mp he with ⟨heD, heA₀⟩
      rcases Finset.mem_image.mp heA₀ with ⟨⟨a, b⟩, hab, rfl⟩
      rcases Finset.mem_product.mp hab with ⟨haA₀, hbA₀⟩
      have haA : a ∈ A := hsub' haA₀
      have hne : a ≠ b := fun h => by subst h; exact (Finset.mem_compl.mp hbA₀) haA₀
      have hbNotA : b ∉ A := by
        intro hbA
        have hadj : (insideGraph G A).Adj a b := ⟨⟨heD, hne⟩, haA, hbA⟩
        have hreach : (insideGraph G A).Reachable r b :=
          (Finset.mem_filter.mp haA₀).2.trans hadj.reachable
        exact (Finset.mem_compl.mp hbA₀) (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hreach⟩)
      exact Finset.mem_inter.mpr ⟨heD, Finset.mem_image.mpr
        ⟨⟨a, b⟩, Finset.mem_product.mpr ⟨haA, Finset.mem_compl.mpr hbNotA⟩, rfl⟩⟩
    exact ⟨hrA₀, hsub', hconnA₀, hcut_le⟩
  -- Pick smaller side of C vs Cᶜ
  have hcut_single : ∀ v : V n, (D ∩ cutEdges {v}).card = G.degree v := by
    intro v
    rw [degree_graph_eq_card_inter]
    congr 1; congr 1
    ext e
    simp only [cutEdges, incEdges, Finset.mem_image, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_compl, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨rfl, hba⟩, rfl⟩; exact ⟨b, hba, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨⟨v, w⟩, ⟨rfl, hw⟩, rfl⟩
  by_cases hhalf : C.card ≤ n / 2
  · obtain ⟨hsC₀, hsubC₀, hconnC₀, hcutC₀⟩ := hcomp_reduce s C hsC
    have hlt : (D ∩ cutEdges (Finset.univ.filter (fun v => (insideGraph G C).Reachable s v))).card <
        min (G.degree s) (G.degree t) := lt_of_le_of_lt (le_trans hcutC₀ hcutC) hF_lt
    let S := Finset.univ.filter (fun v => (insideGraph G C).Reachable s v)
    have hS_ge2 : 2 ≤ S.card := by
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨s, hsC₀⟩
      by_contra hlt2
      have hcard1 : S.card = 1 := by omega
      have hSeq : S = {s} := (Finset.card_eq_one.mp hcard1).elim fun x hx => by
        have hxs : s ∈ ({x} : Finset (V n)) := by rw [← hx]; exact hsC₀
        rw [Finset.mem_singleton] at hxs; subst hxs; exact hx
      rw [show (Finset.univ.filter (fun v => (insideGraph G C).Reachable s v)) = S from rfl,
        hSeq, hcut_single s] at hlt
      exact absurd hlt (not_lt.mpr (min_le_left _ _))
    exact ⟨s, Or.inl rfl, S, hsC₀, hS_ge2, le_trans (Finset.card_le_card hsubC₀) hhalf, hconnC₀, hlt⟩
  · have htCc : t ∈ Cᶜ := Finset.mem_compl.mpr htC
    have hCc_half : Cᶜ.card ≤ n / 2 := by
      rw [Finset.card_compl, Fintype.card_fin]; omega
    obtain ⟨htC₀, hsubC₀, hconnC₀, hcutC₀⟩ := hcomp_reduce t Cᶜ htCc
    rw [cutEdges_compl] at hcutC₀
    have hlt : (D ∩ cutEdges (Finset.univ.filter (fun v => (insideGraph G Cᶜ).Reachable t v))).card <
        min (G.degree s) (G.degree t) := lt_of_le_of_lt (le_trans hcutC₀ hcutC) hF_lt
    let S := Finset.univ.filter (fun v => (insideGraph G Cᶜ).Reachable t v)
    have hS_ge2 : 2 ≤ S.card := by
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨t, htC₀⟩
      by_contra hlt2
      have hcard1 : S.card = 1 := by omega
      have hSeq : S = {t} := (Finset.card_eq_one.mp hcard1).elim fun x hx => by
        have hxt : t ∈ ({x} : Finset (V n)) := by rw [← hx]; exact htC₀
        rw [Finset.mem_singleton] at hxt; subst hxt; exact hx
      rw [show (Finset.univ.filter (fun v => (insideGraph G Cᶜ).Reachable t v)) = S from rfl,
        hSeq, hcut_single t] at hlt
      exact absurd hlt (not_lt.mpr (min_le_right _ _))
    exact ⟨t, Or.inr rfl, S, htC₀, hS_ge2, le_trans (Finset.card_le_card hsubC₀) hCc_half, hconnC₀, hlt⟩

-- ============================================================================
-- Section 3: Main probability bound for fixed n and p
-- ============================================================================

private lemma choose_mul_pow_le (n k : ℕ) (hk : 1 ≤ k) :
    ((n.choose (k - 1) : ℕ) : ℝ) * (k : ℝ) ^ (k - 1) ≤ Real.exp 1 * (Real.exp 1 * (n : ℝ)) ^ (k - 1) := by
  have hfact : ((n.choose (k - 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ) := by
    have h1 : n.choose (k - 1) * (k - 1).factorial ≤ n ^ (k - 1) := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n (k - 1)
    have hpos : (0 : ℝ) < ((k - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k - 1)
    rw [le_div_iff₀ hpos]
    exact_mod_cast h1
  have hpow_le_exp : (k : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    have hterm := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) (k - 1)
    exact hterm
  have hfac_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k - 1)
  calc ((n.choose (k - 1) : ℕ) : ℝ) * (k : ℝ) ^ (k - 1)
      ≤ ((n : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ)) * (k : ℝ) ^ (k - 1) :=
        mul_le_mul_of_nonneg_right hfact (by positivity)
    _ = (n : ℝ) ^ (k - 1) * ((k : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ)) := by ring
    _ ≤ (n : ℝ) ^ (k - 1) * Real.exp (k : ℝ) :=
        mul_le_mul_of_nonneg_left hpow_le_exp (by positivity)
    _ = Real.exp 1 * (Real.exp 1 * (n : ℝ)) ^ (k - 1) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        have hk_eq : (k : ℝ) = 1 + ((k - 1 : ℕ) : ℝ) := by
          have : k = 1 + (k - 1) := by omega
          exact_mod_cast this
        rw [hk_eq, Real.exp_add]
        ring

private lemma prob_bad_cut_le (n : ℕ) (hn : 100 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (r : V n) (hnp : 1 ≤ (n : ℝ) * p)
    (hsmall : Real.exp 1 * ((n : ℝ) * p) * Real.exp (-((n : ℝ) * p / 16)) ≤ 1 / 2) :
    prob p (fun D => ∃ S : Finset (V n), r ∈ S ∧ 2 ≤ S.card ∧ S.card ≤ n / 2 ∧
      (∀ v ∈ S, (insideGraph (graph D) S).Reachable r v) ∧
      ((D ∩ cutEdges S).card : ℝ) ≤ (21 / 20 : ℝ) * ((n : ℝ) * p)) ≤
    2 * Real.exp 1 * (Real.exp 1 * ((n : ℝ) * p)) * Real.exp (-((n : ℝ) * p / 8)) := by
  let L : ℝ := (21 / 20 : ℝ) * ((n : ℝ) * p)
  -- Union bound over k ∈ Icc 2 (n / 2), then over S of size k containing r
  have h1 : prob p (fun D => ∃ S : Finset (V n), r ∈ S ∧ 2 ≤ S.card ∧ S.card ≤ n / 2 ∧
      (∀ v ∈ S, (insideGraph (graph D) S).Reachable r v) ∧ ((D ∩ cutEdges S).card : ℝ) ≤ L) ≤
      ∑ k ∈ Finset.Icc 2 (n / 2),
        prob p (fun D => ∃ S ∈ (Finset.univ : Finset (Finset (V n))).filter (fun S => r ∈ S ∧ S.card = k),
          (∀ v ∈ S, (insideGraph (graph D) S).Reachable r v) ∧ ((D ∩ cutEdges S).card : ℝ) ≤ L) := by
    refine le_trans (prob_mono hp0 hp1 (fun D h => ?_)) (prob_exists_le hp0 hp1 (Finset.Icc 2 (n / 2)) _)
    rcases h with ⟨S, hrS, h2, hhalf, hconn, hcut⟩
    exact ⟨S.card, Finset.mem_Icc.mpr ⟨h2, hhalf⟩, S,
      Finset.mem_filter.mpr ⟨Finset.mem_univ S, hrS, rfl⟩, hconn, hcut⟩
  -- For each k ∈ [2, n/2] and each S of size k containing r:
  have hk_bound : ∀ k ∈ Finset.Icc 2 (n / 2),
      prob p (fun D => ∃ S ∈ (Finset.univ : Finset (Finset (V n))).filter (fun S => r ∈ S ∧ S.card = k),
        (∀ v ∈ S, (insideGraph (graph D) S).Reachable r v) ∧ ((D ∩ cutEdges S).card : ℝ) ≤ L) ≤
      Real.exp 1 * Real.exp (-((n : ℝ) * p / 16)) *
        (Real.exp 1 * ((n : ℝ) * p) * Real.exp (-((n : ℝ) * p / 16))) ^ (k - 1) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkhalf : k ≤ n / 2 := (Finset.mem_Icc.mp hk).2
    let setsK := (Finset.univ : Finset (Finset (V n))).filter (fun S => r ∈ S ∧ S.card = k)
    have hS_bound : ∀ S ∈ setsK,
        prob p (fun D => (∀ v ∈ S, (insideGraph (graph D) S).Reachable r v) ∧ ((D ∩ cutEdges S).card : ℝ) ≤ L) ≤
        (k : ℝ) ^ (k - 1) * Real.exp (-((k : ℝ) * ((n : ℝ) * p) / 16)) * p ^ (k - 1) := by
      intro S hS
      have hrS : r ∈ S := (Finset.mem_filter.mp hS).2.1
      have hScard : S.card = k := (Finset.mem_filter.mp hS).2.2
      -- Union bound over parent functions par : S.erase r → S
      let ParType := {v : V n // v ∈ S.erase r} → {u : V n // u ∈ S}
      have hpar_sub : ∀ D, ((∀ v ∈ S, (insideGraph (graph D) S).Reachable r v) ∧ ((D ∩ cutEdges S).card : ℝ) ≤ L) →
          ∃ par ∈ (Finset.univ : Finset ParType),
            let T := Finset.univ.image (fun v : {v : V n // v ∈ S.erase r} => s(v.1, (par v).1))
            T.card = k - 1 ∧ Disjoint T (cutEdges S) ∧ T ⊆ D ∧ ((D ∩ cutEdges S).card : ℝ) ≤ L := by
        intro D ⟨hconn, hcut⟩
        obtain ⟨par, hcardT, hTD, hdisj⟩ := exists_spanning_tree_of_connected D S r hrS hconn
        exact ⟨par, Finset.mem_univ par, by rwa [hScard] at hcardT, hdisj, hTD, hcut⟩
      refine le_trans (prob_mono hp0 hp1 hpar_sub) ?_
      refine le_trans (prob_exists_le hp0 hp1 Finset.univ _) ?_
      -- Each par gives at most exp(-(k * n * p / 16)) * p^(k - 1)
      have hlog2 : Real.log 2 < 7 / 10 := by
        have := Real.log_two_lt_d9
        linarith
      have hexp_le : L * Real.log 2 - ((cutEdges S).card : ℝ) * p / 2 ≤ -((k : ℝ) * ((n : ℝ) * p) / 16) := by
        rw [cutEdges_card, hScard]
        have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have hkhalfR : (k : ℝ) ≤ (n : ℝ) / 2 := by
          have : 2 * k ≤ n := by omega
          have : (2 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
          linarith
        have hsub_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
        rw [Nat.cast_mul, hsub_cast]
        have hLlog : L * Real.log 2 ≤ (147 / 200 : ℝ) * ((n : ℝ) * p) := by
          have h1 : 0 ≤ (n : ℝ) * p := by linarith
          dsimp only [L]
          nlinarith
        by_cases hk4 : 4 ≤ k
        · have hk4R : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
          have hM : (k : ℝ) * ((n : ℝ) - (k : ℝ)) ≥ (k : ℝ) * ((n : ℝ) / 2) := by nlinarith
          have hp_nonneg : 0 ≤ p := hp0
          nlinarith
        · have hk23 : k = 2 ∨ k = 3 := by omega
          rcases hk23 with rfl | rfl
          · push_cast; nlinarith
          · push_cast; nlinarith
      have hterm_le : ∀ par : ParType,
          prob p (fun D =>
            let T := Finset.univ.image (fun v : {v : V n // v ∈ S.erase r} => s(v.1, (par v).1))
            T.card = k - 1 ∧ Disjoint T (cutEdges S) ∧ T ⊆ D ∧ ((D ∩ cutEdges S).card : ℝ) ≤ L) ≤
          Real.exp (-((k : ℝ) * ((n : ℝ) * p) / 16)) * p ^ (k - 1) := by
        intro par
        let T := Finset.univ.image (fun v : {v : V n // v ∈ S.erase r} => s(v.1, (par v).1))
        by_cases hgood : T.card = k - 1 ∧ Disjoint T (cutEdges S)
        · refine le_trans (prob_mono (G₂ := fun D => T ⊆ D ∧ ((D ∩ cutEdges S).card : ℝ) ≤ L) hp0 hp1 (fun D h => ⟨h.2.2.1, h.2.2.2⟩)) ?_
          have hbound := prob_tree_and_small_cut hp0 hp1 T (cutEdges S) hgood.2 L
          rw [hgood.1] at hbound
          exact le_trans hbound (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_le) (pow_nonneg hp0 _))
        · have hzero : prob p (fun D => T.card = k - 1 ∧ Disjoint T (cutEdges S) ∧
              T ⊆ D ∧ ((D ∩ cutEdges S).card : ℝ) ≤ L) = 0 := by
            unfold prob
            refine Finset.sum_eq_zero fun D _ => if_neg (fun h => hgood ⟨h.1, h.2.1⟩)
          rw [hzero]
          positivity
      calc (∑ par : ParType, prob p _)
          ≤ ∑ _par : ParType, Real.exp (-((k : ℝ) * ((n : ℝ) * p) / 16)) * p ^ (k - 1) :=
            Finset.sum_le_sum fun par _ => hterm_le par
        _ = (Fintype.card ParType : ℝ) * (Real.exp (-((k : ℝ) * ((n : ℝ) * p) / 16)) * p ^ (k - 1)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (k : ℝ) ^ (k - 1) * Real.exp (-((k : ℝ) * ((n : ℝ) * p) / 16)) * p ^ (k - 1) := by
            have hcard_par : Fintype.card ParType = k ^ (k - 1) := by
              rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
                Finset.card_erase_of_mem hrS, hScard]
            rw [hcard_par, Nat.cast_pow]
            ring
    refine le_trans (prob_exists_le hp0 hp1 setsK _) ?_
    have hsetsK_card : setsK.card = (n - 1).choose (k - 1) := by
      have hbij : setsK.card = ((Finset.univ.erase r).powersetCard (k - 1)).card := by
        refine Finset.card_bij (fun S _ => S.erase r) ?_ ?_ ?_
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨_, hrS, hScard⟩
          rw [Finset.mem_powersetCard]
          refine ⟨fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩, ?_⟩
          rw [Finset.card_erase_of_mem hrS, hScard]
        · intro S₁ hS₁ S₂ hS₂ heq
          have hr1 : r ∈ S₁ := (Finset.mem_filter.mp hS₁).2.1
          have hr2 : r ∈ S₂ := (Finset.mem_filter.mp hS₂).2.1
          rw [← Finset.insert_erase hr1, ← Finset.insert_erase hr2, heq]
        · intro T hT
          rw [Finset.mem_powersetCard] at hT
          have hrT : r ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
          refine ⟨insert r T, ?_, Finset.erase_insert hrT⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, Finset.mem_insert_self r T, ?_⟩
          rw [Finset.card_insert_of_notMem hrT, hT.2]
          omega
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_univ, Fintype.card_fin]
    have hchoose_le : ((n - 1).choose (k - 1) : ℝ) ≤ (n.choose (k - 1) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose (k - 1) (Nat.sub_le n 1)
    calc ∑ S ∈ setsK, prob p _
        ≤ ∑ _S ∈ setsK, (k : ℝ) ^ (k - 1) * Real.exp (-((k : ℝ) * ((n : ℝ) * p) / 16)) * p ^ (k - 1) :=
          Finset.sum_le_sum hS_bound
      _ = ((n - 1).choose (k - 1) : ℝ) * ((k : ℝ) ^ (k - 1) * Real.exp (-((k : ℝ) * ((n : ℝ) * p) / 16)) * p ^ (k - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hsetsK_card]
      _ ≤ (n.choose (k - 1) : ℝ) * (k : ℝ) ^ (k - 1) * (Real.exp (-((k : ℝ) * ((n : ℝ) * p) / 16)) * p ^ (k - 1)) := by
          have : 0 ≤ (k : ℝ) ^ (k - 1) * Real.exp (-((k : ℝ) * ((n : ℝ) * p) / 16)) * p ^ (k - 1) := by positivity
          nlinarith
      _ ≤ Real.exp 1 * (Real.exp 1 * (n : ℝ)) ^ (k - 1) * (Real.exp (-((k : ℝ) * ((n : ℝ) * p) / 16)) * p ^ (k - 1)) := by
          refine mul_le_mul_of_nonneg_right (choose_mul_pow_le n k (by omega)) (by positivity)
      _ = Real.exp 1 * Real.exp (-((n : ℝ) * p / 16)) *
            (Real.exp 1 * ((n : ℝ) * p) * Real.exp (-((n : ℝ) * p / 16))) ^ (k - 1) := by
          rw [mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
          have hk_eq : (k : ℝ) = 1 + ((k - 1 : ℕ) : ℝ) := by
            have : k = 1 + (k - 1) := by omega
            exact_mod_cast this
          have hexp_split : Real.exp (-((k : ℝ) * ((n : ℝ) * p) / 16)) =
              Real.exp (-((n : ℝ) * p / 16)) * Real.exp (((k - 1 : ℕ) : ℝ) * -((n : ℝ) * p / 16)) := by
            rw [← Real.exp_add, hk_eq]
            congr 1; ring
          rw [hexp_split]
          ring
  refine le_trans h1 ?_
  let q : ℝ := Real.exp 1 * ((n : ℝ) * p) * Real.exp (-((n : ℝ) * p / 16))
  have hq0 : 0 ≤ q := by positivity
  have hsum_le : (∑ k ∈ Finset.Icc 2 (n / 2),
      Real.exp 1 * Real.exp (-((n : ℝ) * p / 16)) * q ^ (k - 1)) ≤
      2 * Real.exp 1 * (Real.exp 1 * ((n : ℝ) * p)) * Real.exp (-((n : ℝ) * p / 8)) := by
    rw [← Finset.mul_sum]
    have hgeom : (∑ k ∈ Finset.Icc 2 (n / 2), q ^ (k - 1)) ≤ 2 * q := by
      have hsub : (∑ k ∈ Finset.Icc 2 (n / 2), q ^ (k - 1)) =
          q * ∑ j ∈ Finset.range (n / 2 - 1), q ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
        · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; rw [Finset.mem_Icc] at hk
          have : k - 1 = (k - 2) + 1 := by omega
          rw [this, pow_succ']
      rw [hsub]
      have hgeom1 : (∑ j ∈ Finset.range (n / 2 - 1), q ^ j) ≤ 2 := by
        have hlt1 : q < 1 := by linarith
        rw [geom_sum_eq (ne_of_lt hlt1), ← neg_div_neg_eq, neg_sub, neg_sub]
        have h1 : 1 - q ^ (n / 2 - 1) ≤ 1 := by linarith [pow_nonneg hq0 (n / 2 - 1)]
        have h2 : 1 / 2 ≤ 1 - q := by linarith
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - q)]
        linarith
      nlinarith
    have hexp2 : Real.exp (-((n : ℝ) * p / 16)) * Real.exp (-((n : ℝ) * p / 16)) =
        Real.exp (-((n : ℝ) * p / 8)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp 1 * Real.exp (-((n : ℝ) * p / 16)) * ∑ k ∈ Finset.Icc 2 (n / 2), q ^ (k - 1)
        ≤ Real.exp 1 * Real.exp (-((n : ℝ) * p / 16)) * (2 * q) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 2 * Real.exp 1 * (Real.exp 1 * ((n : ℝ) * p)) *
            (Real.exp (-((n : ℝ) * p / 16)) * Real.exp (-((n : ℝ) * p / 16))) := by
          dsimp only [q]; ring
      _ = 2 * Real.exp 1 * (Real.exp 1 * ((n : ℝ) * p)) * Real.exp (-((n : ℝ) * p / 8)) := by
          rw [hexp2]
  exact le_trans (Finset.sum_le_sum hk_bound) hsum_le

-- ============================================================================
-- Section 4: Main limit theorem and log^r/n corollary
-- ============================================================================

private lemma tendsto_cutProbability_general (p : ℕ → ℝ)
    (hp : ∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1)
    (hnp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (cutProbability p ε) atTop (𝓝 1) := by
  let δ : ℝ := min ε (1 / 20)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hδ_le_20 : δ ≤ 1 / 20 := min_le_right _ _
  -- Show 1 - cutProbability p ε m → 0
  rw [Metric.tendsto_atTop]
  intro η hη
  -- Auxiliary limits as x = (m + 2) * p (m + 2) → ∞
  have hxe : Tendsto (fun x : ℝ => Real.exp 1 * x * Real.exp (-(x / 16))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t * Real.exp (-t)) atTop (𝓝 0) := by
      have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      simpa using h
    have h2 : Tendsto (fun x : ℝ => (x / 16) * Real.exp (-(x / 16))) atTop (𝓝 0) :=
      h1.comp (Filter.Tendsto.atTop_div_const (by norm_num) tendsto_id)
    have h3 : Tendsto (fun x : ℝ => (16 * Real.exp 1) * ((x / 16) * Real.exp (-(x / 16)))) atTop (𝓝 0) := by
      simpa using h2.const_mul (16 * Real.exp 1)
    refine h3.congr (fun x => by ring)
  have hxe8 : Tendsto (fun x : ℝ => 4 * Real.exp 1 * (Real.exp 1 * x) * Real.exp (-(x / 8))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t * Real.exp (-t)) atTop (𝓝 0) := by
      have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      simpa using h
    have h2 : Tendsto (fun x : ℝ => (x / 8) * Real.exp (-(x / 8))) atTop (𝓝 0) :=
      h1.comp (Filter.Tendsto.atTop_div_const (by norm_num) tendsto_id)
    have h3 : Tendsto (fun x : ℝ => (32 * Real.exp 1 * Real.exp 1) * ((x / 8) * Real.exp (-(x / 8)))) atTop (𝓝 0) := by
      simpa using h2.const_mul (32 * Real.exp 1 * Real.exp 1)
    refine h3.congr (fun x => by ring)
  have hcheb_lim : Tendsto (fun x : ℝ => 8 / (δ ^ 2 * x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h2 := h1.const_mul (8 / δ ^ 2)
    simp only [mul_zero] at h2
    exact h2.congr (fun x => by ring)
  -- Pull back along n ↦ n * p n
  have hshift : Tendsto (fun m : ℕ => m + 2) atTop atTop :=
    tendsto_add_atTop_nat 2
  have hnp_shift : Tendsto (fun m : ℕ => ((m + 2 : ℕ) : ℝ) * p (m + 2)) atTop atTop :=
    hnp.comp hshift
  have hev_hp : ∀ᶠ m in atTop, 0 ≤ p (m + 2) ∧ p (m + 2) ≤ 1 := hshift.eventually hp
  have hev_n : ∀ᶠ m in atTop, 100 ≤ m + 2 := (eventually_ge_atTop 98).mono fun _ hm => by omega
  have hev_n_delta : ∀ᶠ m in atTop, (2 : ℝ) / δ ≤ ((m + 2 : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop (Nat.ceil ((2 : ℝ) / δ))] with m hm
    have h1 : (2 : ℝ) / δ ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hm)
    push_cast; linarith
  have hev_np1 : ∀ᶠ m in atTop, 1 ≤ ((m + 2 : ℕ) : ℝ) * p (m + 2) :=
    hnp_shift.eventually (eventually_ge_atTop 1)
  have hev_small : ∀ᶠ m in atTop,
      Real.exp 1 * (((m + 2 : ℕ) : ℝ) * p (m + 2)) *
        Real.exp (-((((m + 2 : ℕ) : ℝ) * p (m + 2)) / 16)) ≤ 1 / 2 :=
    (hxe.comp hnp_shift).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      |>.mono fun _ h => le_of_lt h
  have hev_cut : ∀ᶠ m in atTop,
      4 * Real.exp 1 * (Real.exp 1 * (((m + 2 : ℕ) : ℝ) * p (m + 2))) *
        Real.exp (-((((m + 2 : ℕ) : ℝ) * p (m + 2)) / 8)) < η / 2 :=
    (hxe8.comp hnp_shift).eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < η / 2))
  have hev_cheb : ∀ᶠ m in atTop,
      8 / (δ ^ 2 * (((m + 2 : ℕ) : ℝ) * p (m + 2))) < η / 2 :=
    (hcheb_lim.comp hnp_shift).eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < η / 2))
  have hall := hev_hp.and (hev_n.and (hev_n_delta.and (hev_np1.and (hev_small.and (hev_cut.and hev_cheb)))))
  rw [Filter.eventually_atTop] at hall
  obtain ⟨M, hM⟩ := hall
  refine ⟨M, fun m hm => ?_⟩
  rcases hM m hm with ⟨⟨hp0, hp1⟩, hn100, hndel, hnp1, hsmall, hcut_lt, hcheb_lt⟩
  let n := m + 2
  let pm := p n
  let l : ℝ := (n : ℝ) * pm
  -- Bound 1 - cutProbability p ε m = prob pm (¬ success ...)
  have hprob_le1 : cutProbability p ε m ≤ 1 := by
    unfold cutProbability
    have := prob_compl pm (CutFinite.success (0 : Fin n) 1 ε l)
    have hnonneg : 0 ≤ prob pm (fun D => ¬ CutFinite.success (0 : Fin n) 1 ε l D) := by
      unfold prob
      exact Finset.sum_nonneg fun D _ => by split_ifs <;> [exact weight_nonneg hp0 hp1 D; exact le_rfl]
    linarith
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hprob_le1)]
  change 1 - prob pm (CutFinite.success (0 : Fin n) 1 ε l) < η
  rw [← prob_compl pm]
  -- If ¬ success D, then either deg(0) deviates by ≥ δ l, or deg(1) deviates by ≥ δ l, or bad cut!
  have h01 : (0 : V n) ≠ (1 : V n) := by
    intro h
    have := congr_arg Fin.val h
    simp [n] at this
  let E0 : Finset (E n) → Prop := fun D =>
    δ * l / 2 ≤ |((D ∩ incEdges (0 : V n)).card : ℝ) - ((incEdges (0 : V n)).card : ℝ) * pm|
  let E1 : Finset (E n) → Prop := fun D =>
    δ * l / 2 ≤ |((D ∩ incEdges (1 : V n)).card : ℝ) - ((incEdges (1 : V n)).card : ℝ) * pm|
  let E2 : Finset (E n) → Prop := fun D =>
    ∃ S : Finset (V n), (0 : V n) ∈ S ∧ 2 ≤ S.card ∧ S.card ≤ n / 2 ∧
      (∀ v ∈ S, (insideGraph (graph D) S).Reachable 0 v) ∧
      ((D ∩ cutEdges S).card : ℝ) ≤ (21 / 20 : ℝ) * l
  let E3 : Finset (E n) → Prop := fun D =>
    ∃ S : Finset (V n), (1 : V n) ∈ S ∧ 2 ≤ S.card ∧ S.card ≤ n / 2 ∧
      (∀ v ∈ S, (insideGraph (graph D) S).Reachable 1 v) ∧
      ((D ∩ cutEdges S).card : ℝ) ≤ (21 / 20 : ℝ) * l
  have hsub : ∀ D : Finset (E n), ¬ CutFinite.success (0 : Fin n) 1 ε l D →
      E0 D ∨ E1 D ∨ E2 D ∨ E3 D := by
    intro D hfail
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨hd0, hd1, hbad0, hbad1⟩
    have hdeg_close : ∀ v : V n,
        |((D ∩ incEdges v).card : ℝ) - ((incEdges v).card : ℝ) * pm| < δ * l / 2 →
        |((graph D).degree v : ℝ) - l| < δ * l := by
      intro v hv
      rw [degree_graph_eq_card_inter]
      rw [incEdges_card] at hv
      have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
      rw [hsub1] at hv
      have hpm_le : pm ≤ δ * l / 2 := by
        have h1 : 2 ≤ δ * (n : ℝ) := by
          have := mul_le_mul_of_nonneg_left hndel (le_of_lt hδ_pos)
          rwa [mul_div_cancel₀ _ (ne_of_gt hδ_pos)] at this
        have : pm ≤ (δ * (n : ℝ) / 2) * pm := by nlinarith
        dsimp only [l]; linarith
      have htri : |((D ∩ incEdges v).card : ℝ) - l| ≤
          |((D ∩ incEdges v).card : ℝ) - ((n : ℝ) - 1) * pm| + pm := by
        have heq : ((D ∩ incEdges v).card : ℝ) - l =
            (((D ∩ incEdges v).card : ℝ) - ((n : ℝ) - 1) * pm) - pm := by dsimp only [l]; ring
        rw [heq]
        have := abs_sub (((D ∩ incEdges v).card : ℝ) - ((n : ℝ) - 1) * pm) pm
        rwa [abs_of_nonneg hp0] at this
      linarith
    have hdeg0 := hdeg_close 0 (not_le.mp hd0)
    have hdeg1 := hdeg_close 1 (not_le.mp hd1)
    have hmin_close : |((min ((graph D).degree 0) ((graph D).degree 1) : ℕ) : ℝ) - l| < δ * l := by
      rw [Nat.cast_min]
      by_cases h : ((graph D).degree 0 : ℝ) ≤ ((graph D).degree 1 : ℝ)
      · rwa [min_eq_left h]
      · rwa [min_eq_right (le_of_not_ge h)]
    have hmin_lt_eps : |((min ((graph D).degree 0) ((graph D).degree 1) : ℕ) : ℝ) - l| < ε * l := by
      have hl_pos : 0 < l := by linarith
      have : δ * l ≤ ε * l := mul_le_mul_of_nonneg_right hδ_le_ε (le_of_lt hl_pos)
      linarith
    have hmin_le_21 : ((min ((graph D).degree 0) ((graph D).degree 1) : ℕ) : ℝ) ≤ (21 / 20 : ℝ) * l := by
      have hup := (abs_lt.mp hmin_close).2
      have hl_pos : 0 < l := by linarith
      nlinarith
    have hexact : TerminalModel.exact (graph D) 0 1 := by
      by_contra hnot
      obtain ⟨r, hr01, S, hrS, h2, hhalf, hconn, hcut_lt⟩ := not_exact_implies_bad_cut D 0 1 h01 hnot
      have hcut_le : ((D ∩ cutEdges S).card : ℝ) ≤ (21 / 20 : ℝ) * l := by
        have hltR : ((D ∩ cutEdges S).card : ℝ) < ((min ((graph D).degree 0) ((graph D).degree 1) : ℕ) : ℝ) := by
          exact_mod_cast hcut_lt
        linarith
      rcases hr01 with rfl | rfl
      · exact hbad0 ⟨S, hrS, h2, hhalf, hconn, hcut_le⟩
      · exact hbad1 ⟨S, hrS, h2, hhalf, hconn, hcut_le⟩
    exact hfail ⟨hexact, exists_min_degree_cut (graph D) h01, hmin_lt_eps⟩
  -- Combine the four probability bounds
  have hcheb_v : ∀ v : V n,
      prob pm (fun D => δ * l / 2 ≤ |((D ∩ incEdges v).card : ℝ) - ((incEdges v).card : ℝ) * pm|) ≤
      4 / (δ ^ 2 * l) := by
    intro v
    have hδl : 0 < δ * l / 2 := by positivity
    refine le_trans (prob_chebyshev hp0 hp1 (incEdges v) hδl) ?_
    rw [incEdges_card]
    have hle1 : ((n - 1 : ℕ) : ℝ) * pm ≤ l := by
      have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      dsimp only [l]; nlinarith
    have hden_pos : 0 < (δ * l / 2) ^ 2 := sq_pos_of_pos hδl
    have hden2 : (δ * l / 2) ^ 2 = δ ^ 2 * l ^ 2 / 4 := by ring
    calc ((n - 1 : ℕ) : ℝ) * pm / (δ * l / 2) ^ 2
        ≤ l / (δ * l / 2) ^ 2 := div_le_div_of_nonneg_right hle1 (le_of_lt hden_pos)
      _ = 4 / (δ ^ 2 * l) := by
          have hl0 : l ≠ 0 := by linarith
          have hδ0 : δ ≠ 0 := ne_of_gt hδ_pos
          field_simp [hl0, hδ0]
          ring
  have hbad_v : ∀ r : V n,
      prob pm (fun D => ∃ S : Finset (V n), r ∈ S ∧ 2 ≤ S.card ∧ S.card ≤ n / 2 ∧
        (∀ v ∈ S, (insideGraph (graph D) S).Reachable r v) ∧
        ((D ∩ cutEdges S).card : ℝ) ≤ (21 / 20 : ℝ) * l) ≤
      2 * Real.exp 1 * (Real.exp 1 * l) * Real.exp (-(l / 8)) :=
    fun r => prob_bad_cut_le n hn100 hp0 hp1 r hnp1 hsmall
  have hE0 : prob pm E0 ≤ 4 / (δ ^ 2 * l) := hcheb_v 0
  have hE1 : prob pm E1 ≤ 4 / (δ ^ 2 * l) := hcheb_v 1
  have hE2 : prob pm E2 ≤ 2 * Real.exp 1 * (Real.exp 1 * l) * Real.exp (-(l / 8)) := hbad_v 0
  have hE3 : prob pm E3 ≤ 2 * Real.exp 1 * (Real.exp 1 * l) * Real.exp (-(l / 8)) := hbad_v 1
  have h1 : prob pm (fun D => ¬ CutFinite.success (0 : Fin n) 1 ε l D) ≤
      prob pm (fun D => E0 D ∨ E1 D ∨ E2 D ∨ E3 D) := prob_mono hp0 hp1 hsub
  have h2 : prob pm (fun D => E0 D ∨ E1 D ∨ E2 D ∨ E3 D) ≤
      prob pm E0 + prob pm (fun D => E1 D ∨ E2 D ∨ E3 D) := prob_or_le hp0 hp1 E0 _
  have h3 : prob pm (fun D => E1 D ∨ E2 D ∨ E3 D) ≤
      prob pm E1 + prob pm (fun D => E2 D ∨ E3 D) := prob_or_le hp0 hp1 E1 _
  have h4 : prob pm (fun D => E2 D ∨ E3 D) ≤
      prob pm E2 + prob pm E3 := prob_or_le hp0 hp1 E2 E3
  have htot : prob pm (fun D => ¬ CutFinite.success (0 : Fin n) 1 ε l D) ≤
      8 / (δ ^ 2 * l) + 4 * Real.exp 1 * (Real.exp 1 * l) * Real.exp (-(l / 8)) := by
    have hsum : prob pm (fun D => ¬ CutFinite.success (0 : Fin n) 1 ε l D) ≤
        prob pm E0 + prob pm E1 + prob pm E2 + prob pm E3 := by linarith
    have hadd : (4 / (δ ^ 2 * l)) + (4 / (δ ^ 2 * l)) +
        (2 * Real.exp 1 * (Real.exp 1 * l) * Real.exp (-(l / 8))) +
        (2 * Real.exp 1 * (Real.exp 1 * l) * Real.exp (-(l / 8))) =
        8 / (δ ^ 2 * l) + 4 * Real.exp 1 * (Real.exp 1 * l) * Real.exp (-(l / 8)) := by ring
    linarith
  linarith

private theorem main_proof :
    (∀ (p : ℕ → ℝ), (∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1) →
      Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop atTop →
      ∀ ε : ℝ, 0 < ε → Tendsto (cutProbability p ε) atTop (𝓝 1)) ∧
    (∀ (r : ℕ), 0 < r → ∀ ε : ℝ, 0 < ε →
      Tendsto (cutProbability (CutLimit.log_prob r) ε) atTop (𝓝 1)) := by
  refine ⟨tendsto_cutProbability_general, fun r hr ε hε => ?_⟩
  refine tendsto_cutProbability_general (CutLimit.log_prob r) ?_ ?_ ε hε
  · have hlim : Tendsto (fun n : ℕ => CutLimit.log_prob r n) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log x ^ r / x) atTop (𝓝 0) := by
        have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 r one_ne_zero
        simpa using h
      exact h1.comp tendsto_natCast_atTop_atTop
    have hev1 : ∀ᶠ n : ℕ in atTop, CutLimit.log_prob r n < 1 :=
      hlim.eventually (Iio_mem_nhds one_pos)
    have hev0 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
    filter_upwards [hev0, hev1] with n hn hlt
    refine ⟨?_, le_of_lt hlt⟩
    unfold CutLimit.log_prob
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    positivity
  · have hlog_inf : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ r) atTop atTop :=
      (tendsto_pow_atTop (Nat.pos_iff_ne_zero.mp hr)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    refine hlog_inf.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    unfold CutLimit.log_prob
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn0]

end OMA.S_mo_131310_Proof

theorem OMA.solution : type_of% @OMA.S_mo_131310.main :=
  OMA.S_mo_131310_Proof.main_proof
