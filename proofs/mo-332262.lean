import OMAStatements.S_mo_332262
import Mathlib

open Set Filter Topology

namespace Mo332262

private lemma exists_uncountable_fiber {α β : Type*} [Countable β] (f : α → β)
    (I : Set α) (hI : ¬ I.Countable) :
    ∃ b : β, ¬ (I ∩ f ⁻¹' {b}).Countable := by
  by_contra h
  push Not at h
  apply hI
  have hsub : I ⊆ ⋃ b : β, (I ∩ f ⁻¹' {b}) := by
    intro a ha
    exact mem_iUnion.mpr ⟨f a, ha, rfl⟩
  exact (countable_iUnion h).mono hsub

private lemma exists_delta_system_of_card {α : Type*} [DecidableEq α] :
    ∀ k : ℕ, ∀ {ι : Type*} (S : ι → Finset α) (I : Set ι),
      ¬ I.Countable → (∀ i ∈ I, (S i).card = k) →
      ∃ (R : Finset α) (J : Set ι), J ⊆ I ∧ ¬ J.Countable ∧
        J.Pairwise (fun i j => S i ∩ S j = R)
  | 0, ι, S, I, hI, hcard => by
    refine ⟨∅, I, Subset.rfl, hI, ?_⟩
    intro i hi j hj _
    rw [Finset.card_eq_zero.mp (hcard i hi), Finset.card_eq_zero.mp (hcard j hj)]
    simp
  | k + 1, ι, S, I, hI, hcard => by
    by_cases hex : ∃ a : α, ¬ {i ∈ I | a ∈ S i}.Countable
    · obtain ⟨a, ha⟩ := hex
      let Ia : Set ι := {i ∈ I | a ∈ S i}
      let S' : ι → Finset α := fun i => (S i).erase a
      have hcard' : ∀ i ∈ Ia, (S' i).card = k := by
        intro i hi
        have h1 : (S' i).card = (S i).card - 1 := Finset.card_erase_of_mem hi.2
        rw [h1, hcard i hi.1]
        simp
      obtain ⟨R', J, hJIa, hJunc, hJpair⟩ := exists_delta_system_of_card k S' Ia ha hcard'
      refine ⟨insert a R', J, hJIa.trans (fun _ h => h.1), hJunc, ?_⟩
      intro i hi j hj hij
      have hpair := hJpair hi hj hij
      have hai : a ∈ S i := (hJIa hi).2
      have haj : a ∈ S j := (hJIa hj).2
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa
        simp [hai, haj]
      · have hx : x ∈ S' i ∩ S' j ↔ x ∈ R' := by rw [hpair]
        simp only [S', Finset.mem_inter, Finset.mem_erase, hxa, ne_eq, not_false_eq_true,
          true_and] at hx
        simp [hxa, hx]
    · push Not at hex
      let F : Set (Set ι) :=
        {J | J ⊆ I ∧ J.Pairwise (fun i j => Disjoint (S i) (S j))}
      have hchain : ∀ c ⊆ F, IsChain (· ⊆ ·) c → ∃ ub ∈ F, ∀ J ∈ c, J ⊆ ub := by
        intro c hcF hc
        refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun J hJ => subset_sUnion_of_mem hJ⟩
        · exact sUnion_subset fun J hJ => (hcF hJ).1
        · rintro i ⟨J₁, hJ₁c, hi⟩ j ⟨J₂, hJ₂c, hj⟩ hij
          rcases hc.total hJ₁c hJ₂c with hle | hle
          · exact (hcF hJ₂c).2 (hle hi) hj hij
          · exact (hcF hJ₁c).2 hi (hle hj) hij
      obtain ⟨J, hJmax⟩ := zorn_subset F hchain
      have hJunc : ¬ J.Countable := by
        intro hJcnt
        let U : Set α := ⋃ j ∈ J, (S j : Set α)
        have hUcnt : U.Countable := hJcnt.biUnion fun j _ => (S j).countable_toSet
        let bad : Set ι := ⋃ a ∈ U, {i ∈ I | a ∈ S i}
        have hbad : bad.Countable := hUcnt.biUnion fun a _ => hex a
        have hdiff : (I \ bad).Nonempty := by
          by_contra hemp
          rw [not_nonempty_iff_eq_empty, diff_eq_empty] at hemp
          exact hI (hbad.mono hemp)
        obtain ⟨i₀, hi₀I, hi₀bad⟩ := hdiff
        have hdisj : ∀ j ∈ J, Disjoint (S i₀) (S j) := by
          intro j hj
          rw [Finset.disjoint_left]
          intro a hai₀ haj
          apply hi₀bad
          exact mem_biUnion (mem_biUnion hj haj) ⟨hi₀I, hai₀⟩
        have hi₀notJ : i₀ ∉ J := by
          intro hi₀J
          have hne : (S i₀).Nonempty := Finset.card_pos.mp (by rw [hcard i₀ hi₀I]; omega)
          obtain ⟨a, ha⟩ := hne
          exact Finset.disjoint_left.mp (hdisj i₀ hi₀J) ha ha
        have hinsF : insert i₀ J ∈ F := by
          refine ⟨insert_subset hi₀I hJmax.1.1, ?_⟩
          intro i hi j hj hij
          rcases mem_insert_iff.mp hi with rfl | hiJ <;>
            rcases mem_insert_iff.mp hj with rfl | hjJ
          · exact False.elim (hij rfl)
          · exact hdisj j hjJ
          · exact (hdisj i hiJ).symm
          · exact hJmax.1.2 hiJ hjJ hij
        have hle : insert i₀ J ⊆ J := hJmax.2 hinsF (subset_insert i₀ J)
        exact hi₀notJ (hle (mem_insert i₀ J))
      refine ⟨∅, J, hJmax.1.1, hJunc, ?_⟩
      intro i hi j hj hij
      exact Finset.disjoint_iff_inter_eq_empty.mp (hJmax.1.2 hi hj hij)

private lemma exists_delta_system {α ι : Type*} [DecidableEq α] (S : ι → Finset α)
    (hunc : ¬ Countable ι) :
    ∃ (R : Finset α) (J : Set ι), ¬ J.Countable ∧
      J.Pairwise (fun i j => S i ∩ S j = R) := by
  have huniv : ¬ (univ : Set ι).Countable := by
    intro h
    exact hunc (countable_univ_iff.mp h)
  obtain ⟨k, hk⟩ := exists_uncountable_fiber (fun i => (S i).card) univ huniv
  obtain ⟨R, J, _, hJunc, hJpair⟩ :=
    exists_delta_system_of_card k S (univ ∩ (fun i => (S i).card) ⁻¹' {k}) hk
      (fun i hi => hi.2)
  exact ⟨R, J, hJunc, hJpair⟩

private lemma exists_compact_ball_subset_open {M : Type*} [MetricSpace M]
    {U : Set C(M, ℝ)} (hU : IsOpen U) {g : C(M, ℝ)} (hg : g ∈ U) :
    ∃ (K : Set M) (n : ℕ), IsCompact K ∧
      ∀ h : C(M, ℝ), (∀ x ∈ K, |h x - g x| < 1 / (n + 1 : ℝ)) → h ∈ U := by
  have hb := TopologicalSpace.isTopologicalBasis_of_subbasis
    (ContinuousMap.compactOpen_eq (X := M) (Y := ℝ))
  obtain ⟨_, ⟨T, ⟨hTfin, hTsub⟩, rfl⟩, hgT, hTU⟩ := hb.isOpen_iff.mp hU g hg
  have hgen : ∀ t ∈ T, ∃ (K : Set M) (V : Set ℝ),
      IsCompact K ∧ IsOpen V ∧ MapsTo g K V ∧ t = {h : C(M, ℝ) | MapsTo h K V} := by
    intro t ht
    obtain ⟨K, hK, V, hV, rfl⟩ := hTsub ht
    exact ⟨K, V, hK, hV, hgT _ ht, rfl⟩
  choose K V hK hV hmaps ht_eq using hgen
  have hδ : ∀ t : T, ∃ δ > 0, Metric.thickening δ (g '' K t.1 t.2) ⊆ V t.1 t.2 := by
    intro t
    have hcomp : IsCompact (g '' K t.1 t.2) := (hK t.1 t.2).image g.continuous
    have hsub : g '' K t.1 t.2 ⊆ V t.1 t.2 := image_subset_iff.mpr (hmaps t.1 t.2)
    exact hcomp.exists_thickening_subset_open (hV t.1 t.2) hsub
  choose δ hδpos hδsub using hδ
  haveI : Fintype T := hTfin.fintype
  have hε : ∃ n : ℕ, ∀ t : T, 1 / (n + 1 : ℝ) < δ t := by
    by_cases hne : (Finset.univ : Finset T).Nonempty
    · let d := (Finset.univ : Finset T).inf' hne δ
      have hd : 0 < d := (Finset.lt_inf'_iff hne).mpr fun t _ => hδpos t
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
      refine ⟨n, fun t => lt_of_lt_of_le hn (Finset.inf'_le δ (Finset.mem_univ t))⟩
    · exact ⟨0, fun t => False.elim (hne ⟨t, Finset.mem_univ t⟩)⟩
  obtain ⟨n, hn⟩ := hε
  refine ⟨⋃ t : T, K t.1 t.2, n, isCompact_iUnion fun t => hK t.1 t.2, ?_⟩
  intro h hh
  apply hTU
  intro t ht
  rw [ht_eq t ht]
  intro x hx
  apply hδsub ⟨t, ht⟩
  rw [Metric.mem_thickening_iff]
  refine ⟨g x, mem_image_of_mem g hx, ?_⟩
  rw [Real.dist_eq]
  exact lt_trans (hh x (mem_iUnion.mpr ⟨⟨t, ht⟩, hx⟩)) (hn ⟨t, ht⟩)

private lemma tietze_glue {M : Type*} [MetricSpace M]
    {K₁ K₂ : Set M} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    {g₁ g₂ : C(M, ℝ)} {ε : ℝ} (hε : 0 < ε)
    (hagree : ∀ x ∈ K₁ ∩ K₂, |g₁ x - g₂ x| < 2 * ε) :
    ∃ h : C(M, ℝ), (∀ x ∈ K₁, |h x - g₁ x| < ε) ∧ (∀ x ∈ K₂, |h x - g₂ x| < ε) := by
  have hcl₁ : IsClosed K₁ := hK₁.isClosed
  have hcl₂ : IsClosed K₂ := hK₂.isClosed
  let f₀ : C(↥(K₁ ∩ K₂), ℝ) :=
    ⟨fun x => (g₂ x.1 - g₁ x.1) / 2, by fun_prop⟩
  have hf₀_mem : ∀ x : ↥(K₁ ∩ K₂), f₀ x ∈ Ioo (-ε) ε := by
    intro x
    have hlt := hagree x.1 x.2
    rw [abs_lt] at hlt
    simp only [f₀, ContinuousMap.coe_mk, mem_Ioo]
    constructor <;> linarith
  have hIoo_ne : (Ioo (-ε) ε).Nonempty := ⟨0, by linarith, hε⟩
  obtain ⟨d, hd_mem, hd_eq⟩ :=
    f₀.exists_restrict_eq_forall_mem_of_closed hf₀_mem hIoo_ne (hcl₁.inter hcl₂)
  have hd_inter : ∀ x ∈ K₁ ∩ K₂, d x = (g₂ x - g₁ x) / 2 := by
    intro x hx
    have := congr_arg (fun F : C(↥(K₁ ∩ K₂), ℝ) => F ⟨x, hx⟩) hd_eq
    simpa [f₀] using this
  let raw : M → ℝ := open Classical in fun x => if x ∈ K₁ then g₁ x + d x else g₂ x - d x
  have hraw₁ : ∀ x ∈ K₁, raw x = g₁ x + d x := fun x hx => by simp [raw, hx]
  have hraw₂ : ∀ x ∈ K₂, raw x = g₂ x - d x := by
    intro x hx
    by_cases hx₁ : x ∈ K₁
    · simp only [raw, hx₁, ↓reduceIte]
      have := hd_inter x ⟨hx₁, hx⟩
      linarith
    · simp [raw, hx₁]
  have hcont₁ : ContinuousOn raw K₁ := by
    have h1 : ContinuousOn (fun x => g₁ x + d x) K₁ := (g₁.continuous.add d.continuous).continuousOn
    exact h1.congr hraw₁
  have hcont₂ : ContinuousOn raw K₂ := by
    have h2 : ContinuousOn (fun x => g₂ x - d x) K₂ := (g₂.continuous.sub d.continuous).continuousOn
    exact h2.congr hraw₂
  have hcontU : ContinuousOn raw (K₁ ∪ K₂) :=
    hcont₁.union_of_isClosed hcont₂ hcl₁ hcl₂
  let hsub : C(↥(K₁ ∪ K₂), ℝ) := ⟨(K₁ ∪ K₂).restrict raw, hcontU.restrict⟩
  obtain ⟨h, _, hh_eq⟩ :=
    hsub.exists_restrict_eq_forall_mem_of_closed (fun _ => mem_univ _) univ_nonempty
      (hcl₁.union hcl₂)
  have hh_on : ∀ x ∈ K₁ ∪ K₂, h x = raw x := by
    intro x hx
    have := congr_arg (fun F : C(↥(K₁ ∪ K₂), ℝ) => F ⟨x, hx⟩) hh_eq
    exact this
  refine ⟨h, ?_, ?_⟩
  · intro x hx
    rw [hh_on x (Or.inl hx), hraw₁ x hx]
    have hdabs : |d x| < ε := abs_lt.mpr (hd_mem x)
    simpa [add_sub_cancel_left] using hdabs
  · intro x hx
    rw [hh_on x (Or.inr hx), hraw₂ x hx]
    have hdabs : |d x| < ε := abs_lt.mpr (hd_mem x)
    have : |g₂ x - d x - g₂ x| = |d x| := by
      have : g₂ x - d x - g₂ x = -d x := by ring
      rw [this, abs_neg]
    rw [this]
    exact hdabs

private lemma hasCCC_metric (M : Type) [MetricSpace M] : OMA.S_mo_332262.HasCCC C(M, ℝ) := by
  intro 𝒰 h𝒰 hdisj
  by_contra hunc
  have h𝒰_unc : ¬ Countable 𝒰 := fun h => hunc (countable_coe_iff.mp h)
  have hdata : ∀ U : 𝒰, ∃ (g : C(M, ℝ)) (K : Set M) (n m : ℕ),
      g ∈ U.1 ∧ IsCompact K ∧
      (∀ h : C(M, ℝ), (∀ x ∈ K, |h x - g x| < 1 / (n + 1 : ℝ)) → h ∈ U.1) ∧
      (∀ x ∈ K, ∀ y ∈ K, dist x y < 1 / (m + 1 : ℝ) →
        |g x - g y| < (1 / (n + 1 : ℝ)) / 2) := by
    intro U
    obtain ⟨hopen, g, hg⟩ := h𝒰 U.1 U.2
    obtain ⟨K, n, hK, hball⟩ := exists_compact_ball_subset_open hopen hg
    have huc : UniformContinuousOn g K := hK.uniformContinuousOn_of_continuous g.continuous.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    have hε2 : 0 < (1 / (n + 1 : ℝ)) / 2 := by positivity
    obtain ⟨δ, hδpos, hδ⟩ := huc _ hε2
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδpos
    refine ⟨g, K, n, m, hg, hK, hball, ?_⟩
    intro x hx y hy hxy
    have := hδ x hx y hy (lt_trans hxy hm)
    simpa [Real.dist_eq] using this
  choose g K n m hgU hK hball huc using hdata
  have huniv : ¬ (univ : Set 𝒰).Countable := by
    intro h
    exact h𝒰_unc (countable_univ_iff.mp h)
  obtain ⟨⟨n₀, m₀⟩, hI₁⟩ :=
    exists_uncountable_fiber (fun U : 𝒰 => (n U, m U)) univ huniv
  let I₁ : Set 𝒰 := univ ∩ (fun U : 𝒰 => (n U, m U)) ⁻¹' {(n₀, m₀)}
  let ε : ℝ := 1 / (n₀ + 1 : ℝ)
  let δ : ℝ := 1 / (m₀ + 1 : ℝ)
  have hεpos : 0 < ε := by positivity
  have hδpos : 0 < δ := by positivity
  have hδ2pos : 0 < δ / 2 := by positivity
  obtain ⟨v, hvo, hv_cov, hv_lf, hv_sub⟩ :=
    precise_refinement (fun a : M => Metric.ball a (δ / 2))
      (fun a => Metric.isOpen_ball)
      (by
        ext x
        simp only [mem_iUnion, mem_univ, iff_true]
        exact ⟨x, Metric.mem_ball_self hδ2pos⟩)
  have hSfin : ∀ U : I₁, {a : M | (v a ∩ K U.1).Nonempty}.Finite := by
    intro U
    have hKcomp : IsCompact (K U.1) := hK U.1
    have hcov : K U.1 ⊆ ⋃ x ∈ K U.1, Classical.choose (hv_lf x) := by
      intro x hx
      have hspec := Classical.choose_spec (hv_lf x)
      exact mem_biUnion hx (mem_of_mem_nhds hspec.1)
    have hopen_cov : ∀ x ∈ K U.1, IsOpen (interior (Classical.choose (hv_lf x))) :=
      fun _ _ => isOpen_interior
    have hcov_int : K U.1 ⊆ ⋃ x ∈ K U.1, interior (Classical.choose (hv_lf x)) := by
      intro x hx
      have hspec := Classical.choose_spec (hv_lf x)
      exact mem_biUnion hx (mem_interior_iff_mem_nhds.mpr hspec.1)
    obtain ⟨F, hFK, hFfin, hFcov⟩ := hKcomp.elim_finite_subcover_image hopen_cov hcov_int
    refine (hFfin.biUnion fun x _ => (Classical.choose_spec (hv_lf x)).2).subset ?_
    rintro a ⟨y, hya, hyK⟩
    have hyF := hFcov hyK
    simp only [mem_iUnion, exists_prop] at hyF
    obtain ⟨x, hxF, hyint⟩ := hyF
    refine mem_biUnion hxF ?_
    exact ⟨y, hya, interior_subset hyint⟩
  classical
  let S : I₁ → Finset M := fun U => (hSfin U).toFinset
  have hI₁_unc : ¬ Countable I₁ := fun h => hI₁ (countable_coe_iff.mp h)
  obtain ⟨R, J, hJunc, hJpair⟩ := exists_delta_system S hI₁_unc
  have hq_exists : ∀ (U : I₁) (a : R),
      ∃ q : ℚ, ∀ x ∈ v a.1 ∩ K U.1, |g U.1 x - (q : ℝ)| < 3 * ε / 4 := by
    intro U a
    by_cases hne : (v a.1 ∩ K U.1).Nonempty
    · obtain ⟨x₀, hx₀v, hx₀K⟩ := hne
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show g U.1 x₀ - ε / 4 < g U.1 x₀ + ε / 4 by linarith)
      refine ⟨q, fun x ⟨hxv, hxK⟩ => ?_⟩
      have hdist : dist x x₀ < δ := by
        have h1 : dist x a.1 < δ / 2 := Metric.mem_ball.mp (hv_sub a.1 hxv)
        have h2 : dist x₀ a.1 < δ / 2 := Metric.mem_ball.mp (hv_sub a.1 hx₀v)
        calc dist x x₀ ≤ dist x a.1 + dist a.1 x₀ := dist_triangle _ _ _
          _ = dist x a.1 + dist x₀ a.1 := by rw [dist_comm a.1 x₀]
          _ < δ / 2 + δ / 2 := add_lt_add h1 h2
          _ = δ := by ring
      have hnm : n U.1 = n₀ ∧ m U.1 = m₀ := Prod.mk.inj U.2.2
      have hosc : |g U.1 x - g U.1 x₀| < ε / 2 := by
        have := huc U.1 x hxK x₀ hx₀K (by rw [hnm.2]; exact hdist)
        simpa [hnm.1, ε] using this
      have hqabs : |g U.1 x₀ - (q : ℝ)| < ε / 4 := abs_lt.mpr ⟨by linarith, by linarith⟩
      calc |g U.1 x - (q : ℝ)|
          = |(g U.1 x - g U.1 x₀) + (g U.1 x₀ - (q : ℝ))| := by ring_nf
        _ ≤ |g U.1 x - g U.1 x₀| + |g U.1 x₀ - (q : ℝ)| := abs_add_le _ _
        _ < ε / 2 + ε / 4 := add_lt_add hosc hqabs
        _ = 3 * ε / 4 := by ring
    · exact ⟨0, fun x hx => False.elim (hne ⟨x, hx⟩)⟩
  choose q hq using hq_exists
  haveI : Countable (R → ℚ) := inferInstance
  obtain ⟨q₀, hq₀_unc⟩ := exists_uncountable_fiber q J hJunc
  have htwo : ∃ i ∈ J ∩ q ⁻¹' {q₀}, ∃ j ∈ J ∩ q ⁻¹' {q₀}, i ≠ j := by
    by_contra h
    push Not at h
    apply hq₀_unc
    exact Set.Subsingleton.countable fun i hi j hj => h i hi j hj
  obtain ⟨i, hi, j, hj, hij⟩ := htwo
  have hagree : ∀ x ∈ K i.1 ∩ K j.1, |g i.1 x - g j.1 x| < 2 * ε := by
    intro x ⟨hxi, hxj⟩
    have hx_cov : x ∈ ⋃ a : M, v a := by rw [hv_cov]; trivial
    obtain ⟨a, hxa⟩ := mem_iUnion.mp hx_cov
    have hai : a ∈ S i := (hSfin i).mem_toFinset.mpr ⟨x, hxa, hxi⟩
    have haj : a ∈ S j := (hSfin j).mem_toFinset.mpr ⟨x, hxa, hxj⟩
    have haR : a ∈ R := by
      have := hJpair hi.1 hj.1 hij
      rw [← this]
      exact Finset.mem_inter.mpr ⟨hai, haj⟩
    have hqi : |g i.1 x - (q i ⟨a, haR⟩ : ℝ)| < 3 * ε / 4 := hq i ⟨a, haR⟩ x ⟨hxa, hxi⟩
    have hqj : |g j.1 x - (q j ⟨a, haR⟩ : ℝ)| < 3 * ε / 4 := hq j ⟨a, haR⟩ x ⟨hxa, hxj⟩
    have hqeq : q i ⟨a, haR⟩ = q j ⟨a, haR⟩ := by
      have hiq : q i = q₀ := hi.2
      have hjq : q j = q₀ := hj.2
      rw [hiq, hjq]
    rw [hqeq] at hqi
    calc |g i.1 x - g j.1 x|
        = |(g i.1 x - (q j ⟨a, haR⟩ : ℝ)) - (g j.1 x - (q j ⟨a, haR⟩ : ℝ))| := by ring_nf
      _ ≤ |g i.1 x - (q j ⟨a, haR⟩ : ℝ)| + |g j.1 x - (q j ⟨a, haR⟩ : ℝ)| := abs_sub _ _
      _ < 3 * ε / 4 + 3 * ε / 4 := add_lt_add hqi hqj
      _ < 2 * ε := by linarith
  obtain ⟨h, hh1, hh2⟩ := tietze_glue (hK i.1) (hK j.1) hεpos hagree
  have hni : n i.1 = n₀ := (Prod.mk.inj i.2.2).1
  have hnj : n j.1 = n₀ := (Prod.mk.inj j.2.2).1
  have hhU₁ : h ∈ i.1.1 := hball i.1 h (by simpa [hni, ε] using hh1)
  have hhU₂ : h ∈ j.1.1 := hball j.1 h (by simpa [hnj, ε] using hh2)
  have hne_sets : i.1.1 ≠ j.1.1 := fun heq => hij (Subtype.ext (Subtype.ext heq))
  exact Set.disjoint_left.mp (hdisj i.1.2 j.1.2 hne_sets) hhU₁ hhU₂

private lemma hasCCC_of_denseRange {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (F : Y → Z) (hFcont : Continuous F) (hFdense : DenseRange F)
    (hY : OMA.S_mo_332262.HasCCC Y) : OMA.S_mo_332262.HasCCC Z := by
  intro 𝒰 h𝒰 hdisj
  let 𝒱 : Set (Set Y) := (fun U => F ⁻¹' U) '' 𝒰
  have h𝒱_open : ∀ V ∈ 𝒱, IsOpen V ∧ V.Nonempty := by
    rintro _ ⟨U, hU, rfl⟩
    refine ⟨hFcont.isOpen_preimage U (h𝒰 U hU).1, ?_⟩
    obtain ⟨z, hzU, ⟨y, rfl⟩⟩ := hFdense.inter_open_nonempty U (h𝒰 U hU).1 (h𝒰 U hU).2
    exact ⟨y, hzU⟩
  have h𝒱_disj : 𝒱.PairwiseDisjoint id := by
    rintro _ ⟨U₁, hU₁, rfl⟩ _ ⟨U₂, hU₂, rfl⟩ hne
    have hUneq : U₁ ≠ U₂ := fun h => hne (congr_arg (F ⁻¹' ·) h)
    exact (hdisj hU₁ hU₂ hUneq).preimage F
  have h𝒱_cnt : 𝒱.Countable := hY 𝒱 h𝒱_open h𝒱_disj
  have hinj : InjOn (fun U : Set Z => F ⁻¹' U) 𝒰 := by
    intro U₁ hU₁ U₂ hU₂ heq
    obtain ⟨y, hy⟩ := (h𝒱_open (F ⁻¹' U₁) ⟨U₁, hU₁, rfl⟩).2
    have hy₂ : F y ∈ U₂ := by
      dsimp only at heq
      have : y ∈ F ⁻¹' U₂ := by rw [← heq]; exact hy
      exact this
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hU₁ hU₂ hne) hy hy₂
  exact MapsTo.countable_of_injOn (mapsTo_image _ _) hinj h𝒱_cnt

end Mo332262

theorem OMA.solution : type_of% @OMA.S_mo_332262.main := by
  intro X _ ⟨M, _, f, hf_cont, hf_inj⟩
  let fCM : C(X, M) := ⟨f, hf_cont⟩
  let F : C(M, ℝ) → C(X, ℝ) := fun h => h.comp fCM
  have hFcont : Continuous F := ContinuousMap.continuous_precomp fCM
  have hFdense : DenseRange F := by
    rw [denseRange_iff_closure_range, eq_univ_iff_forall]
    intro g
    rw [mem_closure_iff]
    intro U hU hgU
    have hb := TopologicalSpace.isTopologicalBasis_of_subbasis
      (ContinuousMap.compactOpen_eq (X := X) (Y := ℝ))
    obtain ⟨_, ⟨T, ⟨hTfin, hTsub⟩, rfl⟩, hgT, hTU⟩ := hb.isOpen_iff.mp hU g hgU
    have hgen : ∀ t ∈ T, ∃ (K : Set X) (V : Set ℝ),
        IsCompact K ∧ IsOpen V ∧ MapsTo g K V ∧ t = {h : C(X, ℝ) | MapsTo h K V} := by
      intro t ht
      obtain ⟨K, hK, V, hV, rfl⟩ := hTsub ht
      exact ⟨K, V, hK, hV, hgT _ ht, rfl⟩
    choose K V hK hV hmaps ht_eq using hgen
    haveI : Fintype T := hTfin.fintype
    let Ktot : Set X := ⋃ t : T, K t.1 t.2
    have hKtot : IsCompact Ktot := isCompact_iUnion fun t => hK t.1 t.2
    have hfK : IsCompact (f '' Ktot) := hKtot.image hf_cont
    have hfK_cl : IsClosed (f '' Ktot) := hfK.isClosed
    haveI : CompactSpace Ktot := isCompact_iff_compactSpace.mp hKtot
    let e_equiv : Ktot ≃ (f '' Ktot) := Equiv.Set.imageOfInjOn f Ktot hf_inj.injOn
    have he_cont : Continuous e_equiv :=
      hf_cont.comp continuous_subtype_val |>.subtype_mk _
    let e : Ktot ≃ₜ (f '' Ktot) := he_cont.homeoOfEquivCompactToT2 (f := e_equiv)
    let g_sub : C(↥(f '' Ktot), ℝ) :=
      ⟨fun y => g (e.symm y).1, g.continuous.comp (continuous_subtype_val.comp e.symm.continuous)⟩
    obtain ⟨h, _, hh_eq⟩ :=
      g_sub.exists_restrict_eq_forall_mem_of_closed (fun _ => mem_univ _) univ_nonempty hfK_cl
    refine ⟨F h, ?_, ⟨h, rfl⟩⟩
    apply hTU
    intro t ht
    rw [ht_eq t ht]
    intro x hx
    have hxK : x ∈ Ktot := mem_iUnion.mpr ⟨⟨t, ht⟩, hx⟩
    have hfx : f x ∈ f '' Ktot := mem_image_of_mem f hxK
    have hval : h (f x) = g x := by
      have h1 := congr_arg (fun G : C(↥(f '' Ktot), ℝ) => G ⟨f x, hfx⟩) hh_eq
      have h2 : e ⟨x, hxK⟩ = ⟨f x, hfx⟩ := rfl
      have h3 : e.symm ⟨f x, hfx⟩ = ⟨x, hxK⟩ := by rw [← h2, e.symm_apply_apply]
      simpa [g_sub, h3] using h1
    change h (f x) ∈ V t ht
    rw [hval]
    exact hmaps t ht hx
  exact Mo332262.hasCCC_of_denseRange F hFcont hFdense (Mo332262.hasCCC_metric M)
