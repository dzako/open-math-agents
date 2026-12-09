import OMAStatements.S_mo_86097
import Mathlib

/-!
# Proof of `OMA.S_mo_86097.main`

We construct the `ℚ`-linear Cesàro limit functional `cesaroLim : cesaroSpace →ₗ[ℚ] ℝ`,
show it is surjective using rational approximations `⌊x * (n + 1)⌋ / (n + 1)` lifted via
the exact inverse `invCesaro` of `cesaroMean`, prove `cesaroZeroSubmodule = ker cesaroLim`
and `nullSeqSubmodule ≤ ker cesaroLim`, and exhibit an injection from `ℕ → Bool` into
`cesaroSpace ⧸ cauchySubmodule` (landing inside `ker cesaroLim`) via alternating `±1`/`0`
pairs indexed by `Nat.unpair`.
-/

namespace OMA.P_mo_86097

open OMA.S_mo_86097

private def invCesaro (b : ℕ → ℚ) : ℕ → ℚ
  | 0 => b 0
  | n + 1 => ((n : ℚ) + 2) * b (n + 1) - ((n : ℚ) + 1) * b n

private lemma sum_invCesaro (b : ℕ → ℚ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), invCesaro b k = ((n : ℚ) + 1) * b n := by
  induction n with
  | zero => simp [invCesaro]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, invCesaro]
    push_cast
    ring

private lemma cesaroMean_invCesaro (b : ℕ → ℚ) (n : ℕ) :
    cesaroMean (invCesaro b) n = b n := by
  rw [cesaroMean, sum_invCesaro]
  have hne : (n : ℚ) + 1 ≠ 0 := by positivity
  exact mul_div_cancel_left₀ (b n) hne

private noncomputable def cesaroLimVal (a : cesaroSpace) : ℝ :=
  Classical.choose a.2

private lemma tendsto_cesaroLimVal (a : cesaroSpace) :
    Filter.Tendsto (fun n => (cesaroMean a.1 n : ℝ)) Filter.atTop (nhds (cesaroLimVal a)) :=
  Classical.choose_spec a.2

private noncomputable def cesaroLim : cesaroSpace →ₗ[ℚ] ℝ where
  toFun := cesaroLimVal
  map_add' a b := by
    have ha := tendsto_cesaroLimVal a
    have hb := tendsto_cesaroLimVal b
    have hab := tendsto_cesaroLimVal (a + b)
    have hadd : (fun n => (cesaroMean (a + b).1 n : ℝ)) =
        fun n => (cesaroMean a.1 n : ℝ) + (cesaroMean b.1 n : ℝ) := by
      ext n
      simp [cesaroMean, Finset.sum_add_distrib, add_div]
    rw [hadd] at hab
    exact tendsto_nhds_unique hab (ha.add hb)
  map_smul' c a := by
    have ha := tendsto_cesaroLimVal a
    have hca := tendsto_cesaroLimVal (c • a)
    have hsmul : (fun n => (cesaroMean (c • a).1 n : ℝ)) =
        fun n => (c : ℝ) * (cesaroMean a.1 n : ℝ) := by
      ext n
      simp [cesaroMean, ← Finset.mul_sum, mul_div_assoc]
    rw [hsmul] at hca
    simpa [Algebra.smul_def] using tendsto_nhds_unique hca (ha.const_mul (c : ℝ))

private noncomputable def ratApprox (x : ℝ) (n : ℕ) : ℚ :=
  ((⌊x * ((n : ℝ) + 1)⌋ : ℤ) : ℚ) / ((n : ℚ) + 1)

private lemma tendsto_ratApprox (x : ℝ) :
    Filter.Tendsto (fun n => (ratApprox x n : ℝ)) Filter.atTop (nhds x) := by
  have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hlo : Filter.Tendsto (fun n : ℕ => x - 1 / ((n : ℝ) + 1)) Filter.atTop (nhds x) := by
    simpa using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds ?_ ?_
  · intro n
    dsimp only
    have hd : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt := Int.lt_floor_add_one (x * ((n : ℝ) + 1))
    have hcast : (ratApprox x n : ℝ) = ((⌊x * ((n : ℝ) + 1)⌋ : ℤ) : ℝ) / ((n : ℝ) + 1) := by
      simp [ratApprox]
    rw [hcast, sub_le_iff_le_add, ← add_div, le_div_iff₀ hd]
    linarith
  · intro n
    dsimp only
    have hd : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle := Int.floor_le (x * ((n : ℝ) + 1))
    have hcast : (ratApprox x n : ℝ) = ((⌊x * ((n : ℝ) + 1)⌋ : ℤ) : ℝ) / ((n : ℝ) + 1) := by
      simp [ratApprox]
    rw [hcast, div_le_iff₀ hd]
    exact hle

private lemma surjective_cesaroLim : Function.Surjective cesaroLim := by
  intro x
  have hlim : Filter.Tendsto (fun n => (cesaroMean (invCesaro (ratApprox x)) n : ℝ))
      Filter.atTop (nhds x) := by
    have hfun : (fun n => (cesaroMean (invCesaro (ratApprox x)) n : ℝ)) =
        fun n => (ratApprox x n : ℝ) := by
      ext n
      rw [cesaroMean_invCesaro]
    rw [hfun]
    exact tendsto_ratApprox x
  refine ⟨⟨invCesaro (ratApprox x), ⟨x, hlim⟩⟩, ?_⟩
  exact tendsto_nhds_unique (tendsto_cesaroLimVal _) hlim

private lemma mem_cesaroZero_iff (a : cesaroSpace) :
    a ∈ cesaroZeroSubmodule ↔ cesaroLim a = 0 := by
  constructor
  · intro ha
    exact tendsto_nhds_unique (tendsto_cesaroLimVal a) ha
  · intro h0
    have ht := tendsto_cesaroLimVal a
    change cesaroLimVal a = 0 at h0
    rw [h0] at ht
    exact ht

private lemma cesaroMean_tendsto_zero_of_tendsto_zero {a : ℕ → ℚ}
    (ha : Filter.Tendsto (fun n => (a n : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => (cesaroMean a n : ℝ)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop] at ha ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := ha (ε / 2) (half_pos hε)
  let C : ℝ := ∑ k ∈ Finset.range N, |(a k : ℝ)|
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max N M, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnM : M ≤ n := le_trans (le_max_right _ _) hn
  have hden_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcast : (cesaroMean a n : ℝ) = (∑ k ∈ Finset.range (n + 1), (a k : ℝ)) / ((n : ℝ) + 1) := by
    simp [cesaroMean]
  rw [hcast, abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos]
  have hsplit : ∑ k ∈ Finset.range (n + 1), |(a k : ℝ)| =
      C + ∑ k ∈ Finset.Ico N (n + 1), |(a k : ℝ)| := by
    dsimp only [C]
    rw [← Finset.sum_range_add_sum_Ico (fun k => |(a k : ℝ)|) (Nat.le_succ_of_le hnN)]
  have hsum_le : |∑ k ∈ Finset.range (n + 1), (a k : ℝ)| ≤
      C + ∑ k ∈ Finset.Ico N (n + 1), |(a k : ℝ)| :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq hsplit
  have hcard_le : (Finset.Ico N (n + 1)).card ≤ n + 1 := by
    calc
      (Finset.Ico N (n + 1)).card ≤ (Finset.range (n + 1)).card :=
        Finset.card_le_card fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      _ = n + 1 := Finset.card_range (n + 1)
  have htail : ∑ k ∈ Finset.Ico N (n + 1), |(a k : ℝ)| ≤ ((n : ℝ) + 1) * (ε / 2) := by
    calc
      ∑ k ∈ Finset.Ico N (n + 1), |(a k : ℝ)|
          ≤ ∑ _k ∈ Finset.Ico N (n + 1), (ε / 2) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hdk := hN k (Finset.mem_Ico.mp hk).1
            rw [Real.dist_eq, sub_zero] at hdk
            exact hdk.le
      _ = ((Finset.Ico N (n + 1)).card : ℝ) * (ε / 2) := by simp
      _ ≤ ((n : ℝ) + 1) * (ε / 2) := by
            gcongr
            exact_mod_cast hcard_le
  have hC_lt : C < ((n : ℝ) + 1) * (ε / 2) := by
    have hn_gt : 2 * C / ε < (n : ℝ) + 1 := by
      have hMn : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnM
      linarith
    have hmul := mul_lt_mul_of_pos_right hn_gt (half_pos hε)
    have hEq : 2 * C / ε * (ε / 2) = C := by field_simp [hε.ne']
    linarith
  have hbound : C + ∑ k ∈ Finset.Ico N (n + 1), |(a k : ℝ)| <
      ((n : ℝ) + 1) * (ε / 2) + ((n : ℝ) + 1) * (ε / 2) := by
    linarith
  calc
    |∑ k ∈ Finset.range (n + 1), (a k : ℝ)|
        ≤ C + ∑ k ∈ Finset.Ico N (n + 1), |(a k : ℝ)| := hsum_le
    _ < ((n : ℝ) + 1) * (ε / 2) + ((n : ℝ) + 1) * (ε / 2) := hbound
    _ = ε * ((n : ℝ) + 1) := by ring

private lemma nullSeqSubmodule_le_ker :
    nullSeqSubmodule ≤ LinearMap.ker cesaroLim := by
  intro a ha
  rw [LinearMap.mem_ker, ← mem_cesaroZero_iff]
  exact cesaroMean_tendsto_zero_of_tendsto_zero ha

private def oscSeq (u : ℕ → Bool) (n : ℕ) : ℚ :=
  if n % 2 = 0 then
    if u (Nat.unpair (n / 2)).1 then 1 else 0
  else
    if u (Nat.unpair (n / 2)).1 then -1 else 0

private lemma sum_oscSeq_two_mul (u : ℕ → Bool) (m : ℕ) :
    ∑ r ∈ Finset.range (2 * m), oscSeq u r = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have hm1 : (2 * m) % 2 = 0 := by omega
    have hm2 : (2 * m) / 2 = m := by omega
    have hm3 : (2 * m + 1) % 2 = 1 := by omega
    have hm4 : (2 * m + 1) / 2 = m := by omega
    simp [oscSeq, hm1, hm2, hm3, hm4]
    cases u (Nat.unpair m).1 <;> norm_num

private lemma sum_oscSeq_bounds (u : ℕ → Bool) (n : ℕ) :
    0 ≤ ∑ r ∈ Finset.range (n + 1), oscSeq u r ∧
      ∑ r ∈ Finset.range (n + 1), oscSeq u r ≤ 1 := by
  by_cases hpar : n % 2 = 0
  · have hdecomp : n = 2 * (n / 2) := by omega
    rw [hdecomp, Finset.sum_range_succ, sum_oscSeq_two_mul, zero_add]
    simp only [oscSeq, show (2 * (n / 2)) % 2 = 0 by omega, ↓reduceIte]
    cases u (Nat.unpair ((2 * (n / 2)) / 2)).1 <;> norm_num
  · have hdecomp : n + 1 = 2 * (n / 2 + 1) := by omega
    rw [hdecomp, sum_oscSeq_two_mul]
    norm_num

private lemma oscSeq_tendsto_zero (u : ℕ → Bool) :
    Filter.Tendsto (fun n => (cesaroMean (oscSeq u) n : ℝ)) Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv ?_ ?_
  · intro n
    dsimp only
    have h0 : (0 : ℚ) ≤ ∑ r ∈ Finset.range (n + 1), oscSeq u r := (sum_oscSeq_bounds u n).1
    have h0r : (0 : ℝ) ≤ ((∑ r ∈ Finset.range (n + 1), oscSeq u r : ℚ) : ℝ) := by
      exact_mod_cast h0
    have hcast : (cesaroMean (oscSeq u) n : ℝ) =
        ((∑ r ∈ Finset.range (n + 1), oscSeq u r : ℚ) : ℝ) / ((n : ℝ) + 1) := by
      simp [cesaroMean]
    rw [hcast]
    exact div_nonneg h0r (by positivity)
  · intro n
    dsimp only
    have h1 : ∑ r ∈ Finset.range (n + 1), oscSeq u r ≤ 1 := (sum_oscSeq_bounds u n).2
    have h1r : ((∑ r ∈ Finset.range (n + 1), oscSeq u r : ℚ) : ℝ) ≤ 1 := by
      exact_mod_cast h1
    have hcast : (cesaroMean (oscSeq u) n : ℝ) =
        ((∑ r ∈ Finset.range (n + 1), oscSeq u r : ℚ) : ℝ) / ((n : ℝ) + 1) := by
      simp [cesaroMean]
    rw [hcast]
    exact div_le_div_of_nonneg_right h1r (by positivity)

private def oscSpace (u : ℕ → Bool) : cesaroSpace :=
  ⟨oscSeq u, ⟨0, oscSeq_tendsto_zero u⟩⟩

private lemma cesaroLim_oscSpace (u : ℕ → Bool) : cesaroLim (oscSpace u) = 0 :=
  tendsto_nhds_unique (tendsto_cesaroLimVal (oscSpace u)) (oscSeq_tendsto_zero u)

private lemma exists_pair_ge (k N : ℕ) : ∃ j, N ≤ j ∧ (Nat.unpair j).1 = k := by
  by_contra h
  push Not at h
  have himg : Finset.image (Nat.pair k) (Finset.range (N + 1)) ⊆ Finset.range N := by
    intro j hj
    rw [Finset.mem_image] at hj
    rcases hj with ⟨m, _, rfl⟩
    rw [Finset.mem_range]
    by_contra hge
    exact h (Nat.pair k m) (Nat.le_of_not_lt hge) (by rw [Nat.unpair_pair])
  have hinj : Set.InjOn (Nat.pair k) (Finset.range (N + 1)) := fun m1 _ m2 _ hm => by
    have := congrArg (fun x => (Nat.unpair x).2) hm
    simpa [Nat.unpair_pair] using this
  have hcard := Finset.card_le_card himg
  rw [Finset.card_image_of_injOn hinj, Finset.card_range, Finset.card_range] at hcard
  omega

private lemma oscSpace_sub_not_mem_cauchy {u v : ℕ → Bool} (huv : u ≠ v) :
    oscSpace u - oscSpace v ∉ cauchySubmodule := by
  rintro ⟨L, hL⟩
  have hk : ∃ k, u k ≠ v k := by
    by_contra h
    push Not at h
    exact huv (funext h)
  rcases hk with ⟨k, hne⟩
  rw [Metric.tendsto_atTop] at hL
  obtain ⟨N, hN⟩ := hL (1 / 2) (by norm_num)
  obtain ⟨j, hjN, hjk⟩ := exists_pair_ge k N
  have h1 := hN (2 * j) (by omega)
  have h2 := hN (2 * j + 1) (by omega)
  have hdist : dist (((oscSpace u - oscSpace v).1 (2 * j) : ℚ) : ℝ)
      (((oscSpace u - oscSpace v).1 (2 * j + 1) : ℚ) : ℝ) < 1 := by
    calc
      dist (((oscSpace u - oscSpace v).1 (2 * j) : ℚ) : ℝ)
          (((oscSpace u - oscSpace v).1 (2 * j + 1) : ℚ) : ℝ)
          ≤ dist (((oscSpace u - oscSpace v).1 (2 * j) : ℚ) : ℝ) L +
            dist L (((oscSpace u - oscSpace v).1 (2 * j + 1) : ℚ) : ℝ) := dist_triangle _ _ _
      _ = dist (((oscSpace u - oscSpace v).1 (2 * j) : ℚ) : ℝ) L +
          dist (((oscSpace u - oscSpace v).1 (2 * j + 1) : ℚ) : ℝ) L := by rw [dist_comm L _]
      _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
      _ = 1 := by norm_num
  have hval : (((oscSpace u - oscSpace v).1 (2 * j) : ℚ) : ℝ) -
      (((oscSpace u - oscSpace v).1 (2 * j + 1) : ℚ) : ℝ) =
      if u k then 2 else -2 := by
    have h2j_mod : (2 * j) % 2 = 0 := by omega
    have h2j_div : (2 * j) / 2 = j := by omega
    have h2j1_mod : (2 * j + 1) % 2 = 1 := by omega
    have h2j1_div : (2 * j + 1) / 2 = j := by omega
    change ((oscSeq u (2 * j) - oscSeq v (2 * j) : ℚ) : ℝ) -
      ((oscSeq u (2 * j + 1) - oscSeq v (2 * j + 1) : ℚ) : ℝ) = if u k then 2 else -2
    simp only [oscSeq, h2j_mod, h2j_div, h2j1_mod, h2j1_div, hjk, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide]
    cases huk : u k <;> cases hvk : v k
    · exact absurd (huk.trans hvk.symm) hne
    · norm_num
    · norm_num
    · exact absurd (huk.trans hvk.symm) hne
  rw [Real.dist_eq, hval] at hdist
  cases huk : u k <;> simp [huk] at hdist

private lemma uncountable_seq_bool : Uncountable (ℕ → Bool) := by
  rw [← not_countable_iff]
  intro hc
  have : Countable (ℕ → Bool) := hc
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hg (fun k => !(g k k))
  have h := congrFun hn n
  cases hgn : g n n <;> simp [hgn] at h

end OMA.P_mo_86097

/-- Complete proof of `OMA.S_mo_86097.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_86097.main := by
  open OMA.S_mo_86097 OMA.P_mo_86097 in
  refine ⟨?_, ?_, ?_⟩
  · let f0 : (cesaroSpace ⧸ cesaroZeroSubmodule) →ₗ[ℚ] ℝ :=
      cesaroZeroSubmodule.liftQ cesaroLim fun a ha => (mem_cesaroZero_iff a).mp ha
    have hbij : Function.Bijective f0 := by
      refine ⟨?_, ?_⟩
      · intro q1 q2 hq
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q1
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q2
        rw [Submodule.Quotient.eq, mem_cesaroZero_iff, map_sub, sub_eq_zero]
        exact hq
      · intro x
        obtain ⟨a, ha⟩ := surjective_cesaroLim x
        exact ⟨Submodule.Quotient.mk a, ha⟩
    refine ⟨LinearEquiv.ofBijective f0 hbij, ?_⟩
    intro a
    exact tendsto_cesaroLimVal a
  · let f : (cesaroSpace ⧸ nullSeqSubmodule) →ₗ[ℚ] ℝ :=
      nullSeqSubmodule.liftQ cesaroLim nullSeqSubmodule_le_ker
    refine ⟨f, ?_, ?_, ?_⟩
    · intro x
      obtain ⟨a, ha⟩ := surjective_cesaroLim x
      exact ⟨Submodule.Quotient.mk a, ha⟩
    · let emb : (ℕ → Bool) → LinearMap.ker f := fun u =>
        ⟨Submodule.Quotient.mk (oscSpace u), by
          rw [LinearMap.mem_ker]
          exact cesaroLim_oscSpace u⟩
      have hemb_inj : Function.Injective emb := by
        intro u v huv
        by_contra hne
        have hmk : (Submodule.Quotient.mk (oscSpace u) : cesaroSpace ⧸ nullSeqSubmodule) =
            Submodule.Quotient.mk (oscSpace v) := congrArg Subtype.val huv
        rw [Submodule.Quotient.eq] at hmk
        exact oscSpace_sub_not_mem_cauchy hne ⟨0, hmk⟩
      have : Uncountable (ℕ → Bool) := uncountable_seq_bool
      exact hemb_inj.uncountable
    · intro a
      exact tendsto_cesaroLimVal a
  · let emb : (ℕ → Bool) → (cesaroSpace ⧸ cauchySubmodule) := fun u =>
      Submodule.Quotient.mk (oscSpace u)
    have hemb_inj : Function.Injective emb := by
      intro u v huv
      by_contra hne
      rw [Submodule.Quotient.eq] at huv
      exact oscSpace_sub_not_mem_cauchy hne huv
    have : Uncountable (ℕ → Bool) := uncountable_seq_bool
    exact hemb_inj.uncountable
