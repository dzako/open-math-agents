import OMAStatements.S_mo_184768
import Mathlib

/-!
Proof for mo-184768: a continuous functional on `C(ℝ, ℝ)` (compact-open topology) that only
depends on germs at `0` only depends on the value at `0`.

Credit: this is the “easy observation” in the answer at
https://mathoverflow.net/questions/184768 (the closure of the ideal of functions vanishing near
`0` is the ideal of functions vanishing at `0`). The concrete approximation below is written
for this file.

Given `f, g` with `f 0 = g 0`, put `h = g - f` (so `h 0 = 0`) and, for `δ > 0`,
`F_δ = f + max (-δ) (min δ h)`. Near `0` we have `|h| < δ`, so `F_δ = g` there and
`Φ F_δ = Φ g`. Also `|F_δ - f| ≤ δ` everywhere, so `F_δ → f` uniformly, hence locally
uniformly, hence in the compact-open topology. Continuity of `Φ` and uniqueness of limits
in `ℝ` give `Φ f = Φ g`.
-/

open Filter Topology

namespace OMA.P_mo_184768

/-- `f + max (-δ) (min δ (g - f))`: agrees with `g` where `|g - f| < δ`, within `δ` of `f`. -/
def approx (f g : C(ℝ, ℝ)) (δ : ℝ) : C(ℝ, ℝ) :=
  ⟨fun x => f x + max (-δ) (min δ (g x - f x)),
    f.continuous.add (continuous_const.max (continuous_const.min (g.continuous.sub f.continuous)))⟩

theorem approx_apply (f g : C(ℝ, ℝ)) (δ x : ℝ) :
    approx f g δ x = f x + max (-δ) (min δ (g x - f x)) := rfl

theorem key (Φ : C(ℝ, ℝ) → ℝ) (hΦ : Continuous Φ)
    (hg : ∀ f g : C(ℝ, ℝ), (⇑f =ᶠ[nhds (0 : ℝ)] ⇑g) → Φ f = Φ g)
    (f g : C(ℝ, ℝ)) (h0 : f 0 = g 0) : Φ f = Φ g := by
  let F : ℕ → C(ℝ, ℝ) := fun n => approx f g (1 / ((n : ℝ) + 1))
  have ht : Tendsto (fun x => g x - f x) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun x => g x - f x) := g.continuous.sub f.continuous
    simpa [h0] using hc.tendsto 0
  have hF_eq : ∀ n, Φ (F n) = Φ g := by
    intro n
    apply hg
    have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hev := ht.eventually (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ)
    filter_upwards [hev] with x hx
    obtain ⟨ha, hb⟩ := hx
    show approx f g (1 / ((n : ℝ) + 1)) x = g x
    rw [approx_apply, min_eq_right hb.le, max_eq_right ha.le]
    ring
  have hT : Tendsto F atTop (𝓝 f) := by
    rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly]
    apply TendstoUniformly.tendstoLocallyUniformly
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with n hn x
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    show dist (f x) (approx f g (1 / ((n : ℝ) + 1)) x) < ε
    rw [approx_apply, Real.dist_eq]
    have hm : |max (-(1 / ((n : ℝ) + 1))) (min (1 / ((n : ℝ) + 1)) (g x - f x))|
        ≤ 1 / ((n : ℝ) + 1) :=
      abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    rw [show ∀ a b : ℝ, a - (a + b) = -b from fun a b => by ring, abs_neg]
    linarith
  have h1 : Tendsto (fun n => Φ (F n)) atTop (𝓝 (Φ f)) := (hΦ.tendsto f).comp hT
  have h2 : Tendsto (fun n => Φ (F n)) atTop (𝓝 (Φ g)) := by
    simp only [hF_eq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique h1 h2

end OMA.P_mo_184768

theorem OMA.solution : type_of% @OMA.S_mo_184768.main := by
  intro Φ hΦ hg f g h0
  exact OMA.P_mo_184768.key Φ hΦ hg f g h0
-- Filed after statement merge (2026-12-04).
