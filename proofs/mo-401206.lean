import OMAStatements.S_mo_401206
import Mathlib

namespace OMA.P401206
open OMA.S_mo_401206 MvPolynomial Filter Topology

theorem vanish_zero {σ : Type} (q : MvPolynomial σ ℂ) (h : ∀ x, eval x q = 0) : q = 0 :=
  MvPolynomial.funext (fun x => by rw [h x, map_zero])

theorem closed_limit (G : ℂ → ℂ) (hG : Continuous G) (s : ℕ → ℂ) (s0 : ℂ)
    (hs : Tendsto s atTop (𝓝 s0)) (h : ∀ n, G (s n) = 0) : G s0 = 0 :=
  (isClosed_eq hG continuous_const).mem_of_tendsto hs (Eventually.of_forall h)

theorem seq_facts (ε : ℝ) (hε : 0 < ε) :
    let s : ℕ → ℂ := fun n => ((ε / ((n:ℝ) + 2) : ℝ) : ℂ)
    Tendsto s atTop (𝓝 0) ∧ (∀ n, s n ≠ 0) ∧ (∀ n, ‖s n‖ < ε) := by
  intro s
  refine ⟨?_, ?_, ?_⟩
  · have h3 : Tendsto (fun n : ℕ => ((n:ℝ) + 2)) atTop atTop :=
      tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    have h4 : Tendsto (fun n : ℕ => ε / ((n:ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h3
    have h5 := (Complex.continuous_ofReal.tendsto 0).comp h4
    exact h5
  · intro n
    simp only [s, ne_eq, Complex.ofReal_eq_zero]
    positivity
  · intro n
    simp only [s, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith

end OMA.P401206

open OMA.S_mo_401206 OMA.P401206 MvPolynomial Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401206.main) := by
  intro H
  let Pf : Fin 2 → MvPolynomial (Fin 2) ℂ := ![1, X 0]
  have hPf : ∀ y : Fin 2 → ℂ, (fun i => eval y (Pf i)) ≠ 0 := by
    intro y h
    have := congrFun h 0
    simp [Pf] at this
  let f : Affine ℂ 2 → Proj ℂ 1 := fun y => Projectivization.mk ℂ (fun i => eval y (Pf i)) (hPf y)
  have hX : affineVariety (Set.univ : Set (Affine ℂ 2)) := by
    refine ⟨⟨∅, by ext; simp⟩, Set.univ_nonempty, ?_⟩
    intro p q h
    have hpq : p * q = 0 := by
      apply vanish_zero
      intro x
      rcases h (Set.mem_univ x) with hx | hx
      · simp only [affineZero, Set.mem_ofPred_eq] at hx; simp [hx]
      · simp only [affineZero, Set.mem_ofPred_eq] at hx; simp [hx]
    rcases mul_eq_zero.mp hpq with hp | hq
    · left; intro x _; simp [affineZero, hp]
    · right; intro x _; simp [affineZero, hq]
  have hY : projectiveVariety (Set.univ : Set (Proj ℂ 1)) := by
    refine ⟨⟨∅, by simp, by ext; simp⟩, Set.univ_nonempty, ?_⟩
    intro p q d e _ _ h
    have hpq : p * q * X 0 = 0 := by
      apply vanish_zero
      intro x
      by_cases hx : x = 0
      · subst hx; simp
      · rcases h (Set.mem_univ (Projectivization.mk ℂ x hx)) with h1 | h1
        · simp [h1 x hx rfl]
        · simp [h1 x hx rfl]
    rcases mul_eq_zero.mp hpq with hpq' | hX0
    · rcases mul_eq_zero.mp hpq' with hp | hq
      · left; intro z _ v hv _; simp [hp]
      · right; intro z _ v hv _; simp [hq]
    · exact absurd hX0 (X_ne_zero 0)
  have hreg : affineRegularOn (Set.univ : Set (Affine ℂ 2)) f := by
    intro x _
    exact ⟨1, Pf, by simp, fun y _ _ => ⟨hPf y, rfl⟩⟩
  obtain ⟨F, _, hFreg, hFext⟩ := H ℂ 2 1 Set.univ Set.univ f hX hY (fun _ _ => Set.mem_univ _) hreg
  -- every point lies in the projective closure
  have hcl : ∀ z, z ∈ projectiveClosure (Set.univ : Set (Affine ℂ 2)) := by
    intro z q d _ hsub
    have hq0 : q = 0 := by
      have : q * X 0 = 0 := by
        apply vanish_zero
        intro v
        by_cases hv : v 0 = 0
        · simp [hv]
        · have hv' : v ≠ 0 := fun h => hv (by rw [h]; rfl)
          let x : Affine ℂ 2 := fun i => v i.succ / v 0
          have hmk : Projectivization.mk ℂ v hv' = chart x := by
            unfold chart
            rw [Projectivization.mk_eq_mk_iff']
            refine ⟨v 0, ?_⟩
            funext i
            refine Fin.cases ?_ (fun j => ?_) i
            · simp [chartVector]
            · simp [chartVector, x]
              field_simp
          have := hsub ⟨x, Set.mem_univ x, rfl⟩ v hv' hmk
          simp [this]
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h (X_ne_zero 0)
    intro v hv _
    simp [hq0]
  let p0 : Fin 3 → ℂ := ![0, 0, 1]
  have hp0 : p0 ≠ 0 := by
    intro h
    have := congrFun h 2
    simp [p0] at this
  obtain ⟨q, e, d, P, _, _, hq0, hregF⟩ := hFreg p0 hp0 (hcl _)
  let Φ : ℂ × ℂ → Fin 3 → ℂ := fun z => ![z.1, z.2, 1]
  have hΦ : Continuous Φ := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const
  have hΦ0 : Φ (0, 0) = p0 := rfl
  have hΦne : ∀ z, Φ z ≠ 0 := by
    intro z h
    have := congrFun h 2
    simp [Φ] at this
  have hqc : Continuous (fun z => eval (Φ z) q) := (MvPolynomial.continuous_eval q).comp hΦ
  have hev : ∀ᶠ z in 𝓝 ((0:ℂ), (0:ℂ)), eval (Φ z) q ≠ 0 := by
    apply hqc.continuousAt.eventually_ne
    rw [hΦ0]; exact hq0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hnear : ∀ a b : ℂ, ‖a‖ < ε → ‖b‖ < ε → eval (Φ (a, b)) q ≠ 0 := by
    intro a b ha hb
    apply hball
    rw [Prod.dist_eq]
    simp only [dist_zero_right]
    exact max_lt ha hb
  -- key relation
  have hkey : ∀ a b : ℂ, a ≠ 0 → ‖a‖ < ε → ‖b‖ < ε →
      a * eval (Φ (a, b)) (P 1) = b * eval (Φ (a, b)) (P 0) := by
    intro a b ha0 ha hb
    obtain ⟨hne, hmk⟩ := hregF (Φ (a, b)) (hΦne _) (hcl _) (hnear a b ha hb)
    let x : Affine ℂ 2 := ![b / a, 1 / a]
    have hch : Projectivization.mk ℂ (Φ (a, b)) (hΦne _) = chart x := by
      unfold chart
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨a, ?_⟩
      funext i
      fin_cases i
      · simp [chartVector, Φ]
      · simp [chartVector, Φ, x]
        field_simp
      · simp [chartVector, Φ, x]
        field_simp
    rw [hch, hFext x (Set.mem_univ x)] at hmk
    simp only [f] at hmk
    rw [Projectivization.mk_eq_mk_iff'] at hmk
    obtain ⟨c, hc⟩ := hmk
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp [Pf, x] at h0 h1
    rw [← h0, ← h1]
    field_simp
  obtain ⟨hs, hsne, hsnorm⟩ := seq_facts ε hε
  set s : ℕ → ℂ := fun n => ((ε / ((n:ℝ) + 2) : ℝ) : ℂ) with hsdef
  have hz : ‖(0:ℂ)‖ < ε := by simpa using hε
  -- P 1 vanishes at p0
  have hP1 : eval p0 (P 1) = 0 := by
    have := closed_limit (fun a => eval (Φ (a, 0)) (P 1))
      ((MvPolynomial.continuous_eval _).comp (hΦ.comp (continuous_id.prodMk continuous_const)))
      s 0 hs (fun n => by
        have := hkey (s n) 0 (hsne n) (hsnorm n) hz
        simp only [zero_mul] at this
        exact (mul_eq_zero.mp this).resolve_left (hsne n))
    simpa [hΦ0] using this
  -- P 0 vanishes on (0, b, 1) for small b ≠ 0
  have hP0b : ∀ b : ℂ, b ≠ 0 → ‖b‖ < ε → eval (Φ (0, b)) (P 0) = 0 := by
    intro b hb0 hb
    have hlim := closed_limit (fun a => a * eval (Φ (a, b)) (P 1) - b * eval (Φ (a, b)) (P 0))
      (by
        have c1 : Continuous (fun a : ℂ => eval (Φ (a, b)) (P 1)) :=
          (MvPolynomial.continuous_eval _).comp (hΦ.comp (continuous_id.prodMk continuous_const))
        have c0 : Continuous (fun a : ℂ => eval (Φ (a, b)) (P 0)) :=
          (MvPolynomial.continuous_eval _).comp (hΦ.comp (continuous_id.prodMk continuous_const))
        exact (continuous_id.mul c1).sub (continuous_const.mul c0))
      s 0 hs (fun n => by
        rw [hkey (s n) b (hsne n) (hsnorm n) hb, sub_self])
    simp only [zero_mul, zero_sub, neg_eq_zero] at hlim
    exact (mul_eq_zero.mp hlim).resolve_left hb0
  have hP0 : eval p0 (P 0) = 0 := by
    have := closed_limit (fun b => eval (Φ (0, b)) (P 0))
      ((MvPolynomial.continuous_eval _).comp (hΦ.comp (continuous_const.prodMk continuous_id)))
      s 0 hs (fun n => hP0b (s n) (hsne n) (hsnorm n))
    simpa [hΦ0] using this
  obtain ⟨hne, _⟩ := hregF p0 hp0 (hcl _) hq0
  apply hne
  funext i
  fin_cases i
  · simpa using hP0
  · simpa using hP1
