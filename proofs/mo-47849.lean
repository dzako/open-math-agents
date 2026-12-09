import OMAStatements.S_mo_47849
import Mathlib

/-! Counterexample: on `[0, 2]^2` take `f(x, y) = -(4u² + 8uv + 5v²)` with `u = x - 5/4`,
`v = y - 3/4` (a tilted elliptic paraboloid, maximum at `m = (5/4, 3/4)`). The ascent walk runs
around the cell `[0, 1] × [1, 2]` forever, but `m` lies neither in its row nor in its column. -/

namespace OMA.D_mo_47849

open OMA.S_mo_47849

/-- The positive definite form `4u² + 8uv + 5v² = (2u + 2v)² + v²`. -/
noncomputable def Q (u v : ℝ) : ℝ := 4 * u ^ 2 + 8 * u * v + 5 * v ^ 2

noncomputable def fq (q : ℝ × ℝ) : ℝ := -Q (q.1 - 5 / 4) (q.2 - 3 / 4)

lemma Q_pos (u v : ℝ) (h : u ≠ 0 ∨ v ≠ 0) : 0 < Q u v := by
  unfold Q
  rcases h with h | h
  · by_cases hv : v = 0
    · subst hv; have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith
    · have := pow_pos (abs_pos.2 hv) 2; rw [sq_abs] at this; nlinarith [sq_nonneg (2 * u + 2 * v)]
  · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg (2 * u + 2 * v)]

lemma ne_cases (q : ℝ × ℝ) (hq : q ≠ ((5 : ℝ) / 4, (3 : ℝ) / 4)) :
    q.1 - 5 / 4 ≠ 0 ∨ q.2 - 3 / 4 ≠ 0 := by
  by_contra h
  push Not at h
  exact hq (Prod.ext (by linarith [h.1]) (by linarith [h.2]))

lemma fq_max (q : ℝ × ℝ) (hq : q ≠ ((5 : ℝ) / 4, (3 : ℝ) / 4)) :
    fq q < fq ((5 : ℝ) / 4, (3 : ℝ) / 4) := by
  have := Q_pos _ _ (ne_cases q hq)
  simp only [fq, Q] at this ⊢
  norm_num
  linarith

lemma fq_diff : Differentiable ℝ fq := by
  unfold fq Q
  fun_prop

lemma line_deriv (q e : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => fq (q + t • e)) (fderiv ℝ fq q e) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => q + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add q
  have h2 : HasFDerivAt fq (fderiv ℝ fq q) (q + (0 : ℝ) • e) := by
    simpa using (fq_diff q).hasFDerivAt
  exact h2.comp_hasDerivAt 0 h1

lemma fq_deriv (q : ℝ × ℝ) (hq : q ≠ ((5 : ℝ) / 4, (3 : ℝ) / 4)) : fderiv ℝ fq q ≠ 0 := by
  intro h0
  set u := q.1 - 5 / 4
  set v := q.2 - 3 / 4
  have hx : HasDerivAt (fun t : ℝ => fq (q + t • ((1 : ℝ), (0 : ℝ)))) (-(8 * u + 8 * v)) 0 := by
    have : (fun t : ℝ => fq (q + t • ((1 : ℝ), (0 : ℝ)))) =
        fun t => -(4 * (u + t) ^ 2 + 8 * ((u + t) * v) + 5 * v ^ 2) := by
      funext t; simp only [fq, Q, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul, mul_one,
        mul_zero, add_zero, u, v]; ring
    rw [this]
    have a : HasDerivAt (fun t : ℝ => u + t) 1 0 := (hasDerivAt_id' 0).const_add u
    exact ((((a.pow 2).const_mul 4).add ((a.mul_const v).const_mul 8)).add_const
      (5 * v ^ 2)).neg.congr_deriv (by norm_num <;> ring)
  have hy : HasDerivAt (fun t : ℝ => fq (q + t • ((0 : ℝ), (1 : ℝ)))) (-(8 * u + 10 * v)) 0 := by
    have : (fun t : ℝ => fq (q + t • ((0 : ℝ), (1 : ℝ)))) =
        fun t => -(4 * u ^ 2 + 8 * (u * (v + t)) + 5 * (v + t) ^ 2) := by
      funext t; simp only [fq, Q, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul, mul_one,
        mul_zero, add_zero, u, v]; ring
    rw [this]
    have b : HasDerivAt (fun t : ℝ => v + t) 1 0 := (hasDerivAt_id' 0).const_add v
    exact ((((b.const_mul u).const_mul 8).const_add (4 * u ^ 2)).add
      ((b.pow 2).const_mul 5)).neg.congr_deriv (by norm_num <;> ring)
  have ex := hx.unique (line_deriv q _)
  have ey := hy.unique (line_deriv q _)
  rw [h0] at ex ey
  simp at ex ey
  have hu : u = 0 := by linarith
  have hv : v = 0 := by linarith
  rcases ne_cases q hq with h | h
  · exact h hu
  · exact h hv

lemma fq_conv (c : ℝ) : StrictConvex ℝ {q : ℝ × ℝ | c ≤ fq q} := by
  intro x hx y hy hxy a b ha hb hab
  have hopen : IsOpen {q : ℝ × ℝ | c < fq q} := isOpen_lt continuous_const fq_diff.continuous
  have hsub : {q : ℝ × ℝ | c < fq q} ⊆ {q : ℝ × ℝ | c ≤ fq q} := Set.setOf_subset_setOf.2 fun q hq => hq.le
  apply interior_mono hsub
  rw [hopen.interior_eq]
  simp only [Set.mem_setOf_eq] at hx hy ⊢
  have hne : x.1 - y.1 ≠ 0 ∨ x.2 - y.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hxy (Prod.ext (by linarith [h.1]) (by linarith [h.2]))
  have hQ := Q_pos _ _ hne
  have hb' : b = 1 - a := by linarith
  subst hb'
  have key : fq (a • x + (1 - a) • y) =
      a * fq x + (1 - a) * fq y + a * (1 - a) * Q (x.1 - y.1) (x.2 - y.2) := by
    simp only [fq, Q, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [key]
  have : 0 < a * (1 - a) * Q (x.1 - y.1) (x.2 - y.2) := by positivity
  nlinarith

def cyc : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((1, 2), (1, 1))
  | 1 => ((1, 1), (0, 1))
  | 2 => ((0, 1), (0, 2))
  | _ => ((0, 2), (1, 2))

def w (k : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) := cyc (k % 4)

lemma step_of (s t : (ℤ × ℤ) × (ℤ × ℤ)) (h1 : t.1 = s.2) (h2 : t.2 - s.2 ∈ dirs)
    (h3 : t.2 ≠ s.1) (h4 : inBox 2 t.2)
    (h5 : ∀ d ∈ dirs, s.2 + d ≠ s.1 → s.2 + d ≠ t.2 → inBox 2 (s.2 + d) →
      fq (toR (s.2 + d)) < fq (toR t.2) ∨
        (fq (toR (s.2 + d)) = fq (toR t.2) ∧ cwRank s.1 s.2 (s.2 + d) < cwRank s.1 s.2 t.2)) :
    IsStep 2 fq s t := ⟨h1, h2, h3, h4, h5⟩

lemma step0 : IsStep 2 fq (cyc 0) (cyc 1) := by
  refine step_of _ _ rfl (by decide) (by decide) (by unfold inBox; decide) ?_
  intro d hd
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;>
    norm_num [cyc, fq, Q, toR, cwRank, inBox]

lemma step1 : IsStep 2 fq (cyc 1) (cyc 2) := by
  refine step_of _ _ rfl (by decide) (by decide) (by unfold inBox; decide) ?_
  intro d hd
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;>
    norm_num [cyc, fq, Q, toR, cwRank, inBox]

lemma step2 : IsStep 2 fq (cyc 2) (cyc 3) := by
  refine step_of _ _ rfl (by decide) (by decide) (by unfold inBox; decide) ?_
  intro d hd
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;>
    norm_num [cyc, fq, Q, toR, cwRank, inBox]

lemma step3 : IsStep 2 fq (cyc 3) (cyc 0) := by
  refine step_of _ _ rfl (by decide) (by decide) (by unfold inBox; decide) ?_
  intro d hd
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;>
    norm_num [cyc, fq, Q, toR, cwRank, inBox]

lemma w_step (k : ℕ) : IsStep 2 fq (w k) (w (k + 1)) := by
  unfold w
  have h4 : (k + 1) % 4 = (k % 4 + 1) % 4 := by omega
  rw [h4]
  obtain h | h | h | h : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  · rw [h]; exact step0
  · rw [h]; exact step1
  · rw [h]; exact step2
  · rw [h]; exact step3

lemma w_pt (k : ℕ) : (w k).2 = (1, 1) ∨ (w k).2 = (0, 1) ∨ (w k).2 = (0, 2) ∨ (w k).2 = (1, 2) := by
  unfold w
  obtain h | h | h | h : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  all_goals rw [h]; simp [cyc]

end OMA.D_mo_47849

open OMA.D_mo_47849 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_47849.main) := by
  intro h
  obtain ⟨i, j, hset, hm⟩ := h 2 fq ((5 : ℝ) / 4, (3 : ℝ) / 4) (by norm_num) fq_max fq_diff
    fq_deriv fq_conv w (by decide) w_step 0 4 (by norm_num) (by rfl)
  have m1 : (i, j) ∈ {x | ∃ k, 0 ≤ k ∧ x = (w k).2} := by rw [hset]; simp
  have m2 : (i + 1, j + 1) ∈ {x | ∃ k, 0 ≤ k ∧ x = (w k).2} := by rw [hset]; simp
  obtain ⟨k1, -, e1⟩ := m1
  obtain ⟨k2, -, e2⟩ := m2
  have hi : i = 0 ∧ j = 1 := by
    rcases w_pt k1 with h1 | h1 | h1 | h1 <;> rcases w_pt k2 with h2 | h2 | h2 | h2 <;>
      rw [h1] at e1 <;> rw [h2] at e2 <;> simp only [Prod.mk.injEq] at e1 e2 <;> omega
  obtain ⟨rfl, rfl⟩ := hi
  norm_num at hm
