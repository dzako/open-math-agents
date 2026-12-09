import OMAStatements.S_mo_251196
import Mathlib

open Filter Function Set Metric

namespace OMA.P251196

theorem key {X : Type*} [MetricSpace X] [CompactSpace X] (f : X → X) (hf : Continuous f) (x : X)
    (hfin : (omegaLimit atTop (fun n : ℕ => f^[n]) {x}).Finite) :
    ∃ (a : X) (p : ℕ), 0 < p ∧ f^[p] a = a ∧
      omegaLimit atTop (fun n : ℕ => f^[n]) {x} = range (fun n : ℕ => f^[n] a) := by
  set Ω := omegaLimit atTop (fun n : ℕ => f^[n]) {x} with hΩ
  have hmaps : MapsTo f Ω Ω := by
    have h1 := mapsTo_omegaLimit (f := atTop) (ϕ := fun n : ℕ => f^[n])
      (ϕ' := fun n : ℕ => f^[n + 1]) (ga := id) (s := {x}) (s' := {x}) (mapsTo_id _) (gb := f)
      (fun t y => by simp only [id, iterate_succ_apply']) hf
    intro y hy
    exact omegaLimit_subset_of_tendsto (m := fun n : ℕ => n + 1) (ϕ := fun n : ℕ => f^[n])
      (s := {x}) (tendsto_add_atTop_nat 1) (h1 hy)
  obtain ⟨δ, hδ, hsep⟩ : ∃ δ > 0, ∀ p ∈ Ω, ∀ q ∈ Ω, p ≠ q → 3 * δ ≤ dist p q := by
    let T := {pq : X × X | pq.1 ∈ Ω ∧ pq.2 ∈ Ω ∧ pq.1 ≠ pq.2}
    have hT : T.Finite := (hfin.prod hfin).subset (fun pq h => ⟨h.1, h.2.1⟩)
    rcases T.eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun p hp q hq hpq => ?_⟩
      have : (p, q) ∈ T := ⟨hp, hq, hpq⟩
      rw [he] at this
      exact absurd this (notMem_empty _)
    · obtain ⟨m, hm, hmin⟩ := Set.exists_min_image T (fun pq => dist pq.1 pq.2) hT hne
      have hpos := dist_pos.mpr hm.2.2
      refine ⟨dist m.1 m.2 / 3, by positivity, fun p hp q hq hpq => ?_⟩
      have := hmin (p, q) ⟨hp, hq, hpq⟩
      simp only at this
      linarith
  have huc := CompactSpace.uniformContinuous_of_continuous hf
  obtain ⟨η, hη, hηf⟩ := Metric.uniformContinuous_iff.mp huc δ hδ
  set ε := min δ η with hεdef
  have hε : 0 < ε := lt_min hδ hη
  have hεδ : ε ≤ δ := min_le_left _ _
  let U := ⋃ p ∈ Ω, ball p ε
  have hU : IsOpen U := isOpen_biUnion (fun _ _ => isOpen_ball)
  have hΩU : Ω ⊆ U := fun p hp => mem_biUnion hp (mem_ball_self hε)
  have hev := eventually_mapsTo_of_isOpen_of_omegaLimit_subset atTop
    (fun n : ℕ => f^[n]) {x} hU hΩU
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hchoose : ∀ n, ∃ p, n ≥ N → p ∈ Ω ∧ dist (f^[n] x) p < ε := by
    intro n
    by_cases hn : n ≥ N
    · have := hN n hn (mem_singleton x)
      simp only [U, mem_iUnion, mem_ball] at this
      obtain ⟨p, hp, h⟩ := this
      exact ⟨p, fun _ => ⟨hp, h⟩⟩
    · exact ⟨x, fun h => absurd h hn⟩
  choose w hw using hchoose
  have huniq : ∀ n, ∀ p ∈ Ω, ∀ q ∈ Ω, dist (f^[n] x) p < ε → dist (f^[n] x) q < ε → p = q := by
    intro n p hp q hq h1 h2
    by_contra hpq
    have h3 := hsep p hp q hq hpq
    have h4 := dist_triangle_left p q (f^[n] x)
    linarith
  have hstep : ∀ n ≥ N, w (n + 1) = f (w n) := by
    intro n hn
    obtain ⟨hwΩ, hwd⟩ := hw n hn
    have h1 : dist (f^[n + 1] x) (f (w n)) < δ := by
      rw [iterate_succ_apply']
      exact hηf (lt_of_lt_of_le hwd (min_le_right _ _))
    obtain ⟨hw1Ω, hw1d⟩ := hw (n + 1) (by omega)
    by_contra hne
    have h3 := hsep _ hw1Ω _ (hmaps hwΩ) hne
    have h4 := dist_triangle_left (w (n + 1)) (f (w n)) (f^[n + 1] x)
    linarith
  have hiter : ∀ k, w (N + k) = f^[k] (w N) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, hstep _ (by omega), ih, iterate_succ_apply']
  have hfreq : ∀ y ∈ Ω, ∀ M, ∃ n, n ≥ M ∧ n ≥ N ∧ w n = y := by
    intro y hy M
    have h1 := (mem_omegaLimit_iff_frequently _ _ _ y).mp hy (ball y ε) (ball_mem_nhds y hε)
    obtain ⟨n, hn, hge⟩ := (h1.and_eventually (eventually_ge_atTop (max M N))).exists
    obtain ⟨z, hz1, hz2⟩ := hn
    rw [mem_singleton_iff] at hz1
    subst hz1
    have hnN : n ≥ N := le_trans (le_max_right _ _) hge
    refine ⟨n, le_trans (le_max_left _ _) hge, hnN, ?_⟩
    obtain ⟨hwΩ, hwd⟩ := hw n hnN
    exact huniq n _ hwΩ _ hy hwd hz2
  have haΩ : w N ∈ Ω := (hw N le_rfl).1
  obtain ⟨n, hn1, -, hn⟩ := hfreq (w N) haΩ (N + 1)
  refine ⟨w N, n - N, by omega, ?_, ?_⟩
  · rw [← hiter, show N + (n - N) = n by omega, hn]
  · ext y
    constructor
    · intro hy
      obtain ⟨m, -, hmN, hm⟩ := hfreq y hy 0
      refine ⟨m - N, ?_⟩
      simp only
      rw [← hiter, show N + (m - N) = m by omega, hm]
    · rintro ⟨k, rfl⟩
      exact (hmaps.iterate k) haΩ

end OMA.P251196

theorem OMA.solution : type_of% @OMA.S_mo_251196.main := by
  intro f hf x hfin
  exact OMA.P251196.key f hf x hfin
