import OMAStatements.S_mo_512090
import Mathlib

namespace OMA.P512090

open OMA.S_mo_512090 Filter Topology

def bb (i : ℕ) : ℕ := 8 * (i + 1) ^ 2
def mm (k : ℕ) : ℕ := 8 * k ^ 2 + 8 * k + 4
noncomputable def ss (i : ℕ) : ℝ := (1 / 2 : ℝ) ^ bb i
noncomputable def xs (i : ℕ) : ℝ := 1 - ss i
def nn (k : ℕ) : ℕ := 2 ^ mm k
noncomputable def eD (j : ℕ) : ℝ := ((nn j : ℕ) : ℝ)
noncomputable def eN (j : ℕ) : ℝ := ((nn (2 * j) : ℕ) : ℝ)

theorem bb_mono {i j : ℕ} (h : i ≤ j) : bb i ≤ bb j := by
  unfold bb; gcongr

theorem bb_smono {i j : ℕ} (h : i < j) : bb i < bb j := by
  unfold bb; gcongr

theorem ss_pos (i : ℕ) : 0 < ss i := by unfold ss; positivity

theorem ss_le_one (i : ℕ) : ss i ≤ 1 := by
  unfold ss; exact pow_le_one₀ (by norm_num) (by norm_num)

theorem ss_lt_one (i : ℕ) : ss i < 1 := by
  unfold ss; exact pow_lt_one₀ (by norm_num) (by norm_num) (by unfold bb; positivity)

theorem ss_anti {i j : ℕ} (h : i ≤ j) : ss j ≤ ss i := by
  unfold ss; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (bb_mono h)

theorem bern1 (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) : 1 - n * s ≤ (1 - s) ^ n := by
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -s by linarith) n
  have e : (1 : ℝ) + -s = 1 - s := by ring
  rw [e] at this; linarith

theorem bern2 (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) : (1 - s) ^ n * (n * s) ≤ 1 := by
  have h1 : (1 - s) ^ n * (1 + s) ^ n ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ s by linarith) n
  have h3 : 0 ≤ (1 - s) ^ n := pow_nonneg (by linarith) n
  nlinarith

theorem two_half (a b : ℕ) : (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (a + b) = (1 / 2 : ℝ) ^ b := by
  rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num

theorem est (i k : ℕ) :
    |xs i ^ nn k - (if k ≤ i then 1 else 0)| ≤ (1 / 2 : ℝ) ^ (8 * k + 4) := by
  have hs0 := (ss_pos i).le
  have hs1 := ss_le_one i
  have hx0 : 0 ≤ xs i := by unfold xs; linarith
  have hx1 : xs i ≤ 1 := by unfold xs; linarith
  have hn : ((nn k : ℕ) : ℝ) = (2 : ℝ) ^ mm k := by unfold nn; push_cast; ring
  split_ifs with h
  · have hb1 := bern1 (ss i) hs0 hs1 (nn k)
    have hle : xs i ^ nn k ≤ 1 := pow_le_one₀ hx0 hx1
    have hkey : ((nn k : ℕ) : ℝ) * ss i ≤ (1 / 2 : ℝ) ^ (8 * k + 4) := by
      rw [hn]
      calc (2 : ℝ) ^ mm k * ss i ≤ (2 : ℝ) ^ mm k * ss k :=
            mul_le_mul_of_nonneg_left (ss_anti h) (by positivity)
        _ = (1 / 2 : ℝ) ^ (8 * k + 4) := by
            unfold ss
            rw [show bb k = mm k + (8 * k + 4) by unfold bb mm; ring]
            exact two_half _ _
    rw [abs_of_nonpos (by linarith)]
    unfold xs at hle ⊢
    linarith
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hik : i ≤ k' := by omega
    have hb2 := bern2 (ss i) hs0 hs1 (nn (k' + 1))
    have hp : 0 ≤ xs i ^ nn (k' + 1) := pow_nonneg hx0 _
    rw [sub_zero, abs_of_nonneg hp]
    have hkey : (2 : ℝ) ^ (8 * (k' + 1) + 4) ≤ ((nn (k' + 1) : ℕ) : ℝ) * ss i := by
      rw [hn]
      calc (2 : ℝ) ^ (8 * (k' + 1) + 4)
          = (2 : ℝ) ^ (8 * (k' + 1) + 4) * ((2 : ℝ) ^ bb k' * ss k') := by
            unfold ss; rw [← mul_pow]; norm_num
        _ = (2 : ℝ) ^ mm (k' + 1) * ss k' := by
            rw [show mm (k' + 1) = bb k' + (8 * (k' + 1) + 4) by unfold bb mm; ring, pow_add]
            ring
        _ ≤ (2 : ℝ) ^ mm (k' + 1) * ss i :=
            mul_le_mul_of_nonneg_left (ss_anti hik) (by positivity)
    unfold xs at hb2 hp ⊢
    have h2 : (1 / 2 : ℝ) ^ (8 * (k' + 1) + 4) * (2 : ℝ) ^ (8 * (k' + 1) + 4) = 1 := by
      rw [← mul_pow]; norm_num
    have h3 : 0 < (2 : ℝ) ^ (8 * (k' + 1) + 4) := by positivity
    nlinarith

noncomputable def er (k : ℕ) : ℝ := 1 / 16 * (1 / 16 : ℝ) ^ k

theorem er_nonneg (k : ℕ) : 0 ≤ er k := by unfold er; positivity

theorem est' (i k : ℕ) : |xs i ^ nn k - (if k ≤ i then 1 else 0)| ≤ er k := by
  refine (est i k).trans ?_
  unfold er
  rw [pow_add, pow_mul]
  norm_num
  rw [mul_comm]
  gcongr
  norm_num

theorem er_anti {j k : ℕ} (h : j ≤ k) : er k ≤ er j := by
  unfold er
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) (by norm_num)

theorem geom16 (s : Finset ℕ) : ∑ j ∈ s, (1 / 16 : ℝ) ^ j ≤ 16 / 15 := by
  have hsub : s ⊆ Finset.range (s.sup id + 1) := by
    intro j hj
    rw [Finset.mem_range]
    have := Finset.le_sup (f := id) hj
    simp only [id] at this
    omega
  calc ∑ j ∈ s, (1 / 16 : ℝ) ^ j ≤ ∑ j ∈ Finset.range (s.sup id + 1), (1 / 16 : ℝ) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 16 / 15 := by
        rw [geom_sum_eq (by norm_num)]
        have : 0 ≤ (1 / 16 : ℝ) ^ (s.sup id + 1) := by positivity
        rw [div_le_iff_of_neg (by norm_num)]
        nlinarith

theorem er_sum (s : Finset ℕ) : ∑ j ∈ s, er j ≤ 1 / 15 := by
  unfold er
  rw [← Finset.mul_sum]
  have := geom16 s
  nlinarith

def InSpan (e : ℕ → ℝ) (p : ℝ → ℝ) : Prop :=
  ∃ (s : Finset ℕ) (a : ℕ → ℝ), ∀ z, p z = ∑ j ∈ s, a j * Real.rpow z (e j)

theorem InSpan.congr {e : ℕ → ℝ} {p q : ℝ → ℝ} (h : ∀ z, p z = q z) (hq : InSpan e q) :
    InSpan e p := by
  obtain ⟨s, a, ha⟩ := hq
  exact ⟨s, a, fun z => by rw [h, ha]⟩

theorem InSpan.zero (e : ℕ → ℝ) : InSpan e (fun _ => 0) := ⟨∅, fun _ => 0, fun z => by simp⟩

theorem InSpan.single (e : ℕ → ℝ) (c : ℝ) (j : ℕ) :
    InSpan e (fun z => c * Real.rpow z (e j)) :=
  ⟨{j}, fun _ => c, fun z => by simp⟩

theorem InSpan.add {e : ℕ → ℝ} {p q : ℝ → ℝ} (hp : InSpan e p) (hq : InSpan e q) :
    InSpan e (fun z => p z + q z) := by
  obtain ⟨s, a, ha⟩ := hp
  obtain ⟨t, b, hb⟩ := hq
  refine ⟨s ∪ t, fun j => (if j ∈ s then a j else 0) + (if j ∈ t then b j else 0), fun z => ?_⟩
  show p z + q z = _
  rw [ha, hb]
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.union_inter_cancel_left,
    Finset.union_inter_cancel_right]

theorem InSpan.sum {e : ℕ → ℝ} (s : Finset ℕ) (f : ℕ → ℝ → ℝ) (h : ∀ j ∈ s, InSpan e (f j)) :
    InSpan e (fun z => ∑ j ∈ s, f j z) := by
  induction s using Finset.induction_on with
  | empty => exact InSpan.congr (fun z => by simp) (InSpan.zero e)
  | insert j s hj ih =>
    have h1 := h j (Finset.mem_insert_self j s)
    have h2 := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    exact InSpan.congr (fun z => by rw [Finset.sum_insert hj]) (h1.add h2)

theorem InSpan.cont {e : ℕ → ℝ} (he : ∀ j, 0 ≤ e j) {p : ℝ → ℝ} (hp : InSpan e p) :
    Continuous p := by
  obtain ⟨s, a, ha⟩ := hp
  have : p = fun z => ∑ j ∈ s, a j * Real.rpow z (e j) := funext ha
  rw [this]
  simp only [Real.rpow_eq_pow]
  exact continuous_finset_sum _ (fun j _ => continuous_const.mul (Real.continuous_rpow_const (he j)))

theorem xs_tendsto : Tendsto xs atTop (𝓝 1) := by
  have h1 : Tendsto ss atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)).comp
      (tendsto_atTop_mono (fun i => show i ≤ bb i by unfold bb; nlinarith) tendsto_id)
    exact this
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  show Tendsto (fun i => 1 - ss i) atTop (𝓝 1)
  simpa using this

theorem mem_K_x (i : ℕ) : xs i ∈ pointSet xs := Set.mem_insert_of_mem _ ⟨i, rfl⟩
theorem mem_K_1 : (1 : ℝ) ∈ pointSet xs := Set.mem_insert _ _

theorem K_cases {z : ℝ} (hz : z ∈ pointSet xs) : z = 1 ∨ ∃ i, z = xs i := by
  rcases hz with h | ⟨i, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨i, rfl⟩

theorem rp (z : ℝ) (k : ℕ) : Real.rpow z ((nn k : ℕ) : ℝ) = z ^ nn k := by
  rw [Real.rpow_eq_pow, Real.rpow_natCast]

theorem tdiff (i j : ℕ) :
    ((if j ≤ i then (1 : ℝ) else 0) - (if j + 1 ≤ i then 1 else 0)) = if j = i then 1 else 0 := by
  split_ifs <;> first | ring1 | (exfalso; omega)

theorem step (r : ℝ → ℝ) (M : ℝ) (hr : Tendsto (fun i => r (xs i)) atTop (𝓝 (r 1)))
    (hM : ∀ z ∈ pointSet xs, |r z| ≤ M) :
    ∃ p, InSpan eD p ∧ ∀ z ∈ pointSet xs, |r z - p z| ≤ 7 / 10 * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1 mem_K_1)
  rcases hM0.lt_or_eq with hMp | hM0'
  swap
  · refine ⟨fun _ => 0, InSpan.zero _, fun z hz => ?_⟩
    rw [← hM0', mul_zero, sub_zero]; rw [← hM0'] at hM; exact hM z hz
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hr (M / 20) (by linarith)
  set c := r 1 with hc
  let p : ℝ → ℝ := fun z => c * Real.rpow z (eD 0) +
    ∑ j ∈ Finset.range N, ((r (xs j) - c) * Real.rpow z (eD j) +
      (-(r (xs j) - c)) * Real.rpow z (eD (j + 1)))
  have hp : InSpan eD p := by
    apply (InSpan.single eD c 0).add
    apply InSpan.sum
    intro j _
    exact (InSpan.single eD _ j).add (InSpan.single eD _ (j + 1))
  have hpv : ∀ z, p z = c * z ^ nn 0 +
      ∑ j ∈ Finset.range N, (r (xs j) - c) * (z ^ nn j - z ^ nn (j + 1)) := by
    intro z
    simp only [p, eD, rp]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hc1 : |c| ≤ M := hM 1 mem_K_1
  have hv : ∀ j, |r (xs j) - c| ≤ 2 * M := by
    intro j
    have := hM _ (mem_K_x j)
    calc |r (xs j) - c| ≤ |r (xs j)| + |c| := abs_sub _ _
      _ ≤ 2 * M := by linarith
  refine ⟨p, hp, fun z hz => ?_⟩
  rcases K_cases hz with rfl | ⟨i, rfl⟩
  · rw [hpv]
    simp only [one_pow, sub_self, mul_zero, Finset.sum_const_zero, add_zero, mul_one]
    rw [← hc, sub_self, abs_zero]; positivity
  · -- ideal value
    set T : ℕ → ℝ := fun j => if j ≤ i then 1 else 0 with hT
    set G : ℕ → ℝ := fun j => xs i ^ nn j with hG
    have hGT : ∀ j, |G j - T j| ≤ er j := fun j => est' i j
    have hsumT : ∑ j ∈ Finset.range N, (r (xs j) - c) * (T j - T (j + 1)) =
        if i < N then r (xs i) - c else 0 := by
      simp only [hT, tdiff, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq']
      simp [Finset.mem_range]
    have hI : |r (xs i) - (c * T 0 + ∑ j ∈ Finset.range N, (r (xs j) - c) * (T j - T (j + 1)))|
        ≤ M / 20 := by
      rw [hsumT]
      have hT0 : T 0 = 1 := by simp [hT]
      rw [hT0, mul_one]
      split_ifs with h
      · rw [show r (xs i) - (c + (r (xs i) - c)) = 0 by ring, abs_zero]; positivity
      · have := hN i (by omega)
        rw [Real.dist_eq] at this
        rw [add_zero]; linarith
    have hdiff : |(c * T 0 + ∑ j ∈ Finset.range N, (r (xs j) - c) * (T j - T (j + 1))) -
        p (xs i)| ≤ M / 16 + 2 * M * (1 / 15 + 1 / 15) := by
      rw [hpv]
      have e1 : (c * T 0 + ∑ j ∈ Finset.range N, (r (xs j) - c) * (T j - T (j + 1))) -
          (c * xs i ^ nn 0 + ∑ j ∈ Finset.range N, (r (xs j) - c) * (xs i ^ nn j - xs i ^ nn (j + 1)))
          = c * (T 0 - G 0) + ∑ j ∈ Finset.range N,
              (r (xs j) - c) * ((T j - G j) - (T (j + 1) - G (j + 1))) := by
        have hj : ∀ j, (r (xs j) - c) * (T j - T (j + 1)) -
            (r (xs j) - c) * (xs i ^ nn j - xs i ^ nn (j + 1)) =
            (r (xs j) - c) * ((T j - G j) - (T (j + 1) - G (j + 1))) := by
          intro j; simp only [hG]; ring
        calc _ = c * (T 0 - G 0) + (∑ j ∈ Finset.range N, (r (xs j) - c) * (T j - T (j + 1)) -
              ∑ j ∈ Finset.range N, (r (xs j) - c) * (xs i ^ nn j - xs i ^ nn (j + 1))) := by
              simp only [hG]; ring
          _ = _ := by
              rw [← Finset.sum_sub_distrib]
              congr 1
              exact Finset.sum_congr rfl (fun j _ => hj j)
      rw [e1]
      have b0 : |c * (T 0 - G 0)| ≤ M / 16 := by
        rw [abs_mul, abs_sub_comm]
        have := hGT 0
        have h0 : er 0 = 1 / 16 := by simp [er]
        rw [h0] at this
        calc |c| * |G 0 - T 0| ≤ M * (1 / 16) :=
              mul_le_mul hc1 this (abs_nonneg _) hMp.le
          _ = M / 16 := by ring
      have bs : |∑ j ∈ Finset.range N, (r (xs j) - c) * ((T j - G j) - (T (j + 1) - G (j + 1)))|
          ≤ 2 * M * (1 / 15 + 1 / 15) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j ∈ Finset.range N, |(r (xs j) - c) * ((T j - G j) - (T (j + 1) - G (j + 1)))|
            ≤ ∑ j ∈ Finset.range N, 2 * M * (er j + er (j + 1)) := by
              apply Finset.sum_le_sum
              intro j _
              rw [abs_mul]
              apply mul_le_mul (hv j) _ (abs_nonneg _) (by linarith)
              calc |(T j - G j) - (T (j + 1) - G (j + 1))|
                  ≤ |T j - G j| + |T (j + 1) - G (j + 1)| := abs_sub _ _
                _ ≤ er j + er (j + 1) := by
                    rw [abs_sub_comm (T j), abs_sub_comm (T (j + 1))]
                    exact add_le_add (hGT j) (hGT (j + 1))
          _ = 2 * M * (∑ j ∈ Finset.range N, er j + ∑ j ∈ Finset.range N, er (j + 1)) := by
              rw [← Finset.sum_add_distrib, Finset.mul_sum]
          _ ≤ 2 * M * (1 / 15 + 1 / 15) := by
              apply mul_le_mul_of_nonneg_left _ (by linarith)
              apply add_le_add (er_sum _)
              calc ∑ j ∈ Finset.range N, er (j + 1) ≤ ∑ j ∈ Finset.range N, er j :=
                    Finset.sum_le_sum (fun j _ => er_anti (Nat.le_succ j))
                _ ≤ 1 / 15 := er_sum _
      calc _ ≤ |c * (T 0 - G 0)| + |∑ j ∈ Finset.range N,
              (r (xs j) - c) * ((T j - G j) - (T (j + 1) - G (j + 1)))| := abs_add_le _ _
        _ ≤ M / 16 + 2 * M * (1 / 15 + 1 / 15) := add_le_add b0 bs
    calc |r (xs i) - p (xs i)|
        ≤ |r (xs i) - (c * T 0 + ∑ j ∈ Finset.range N, (r (xs j) - c) * (T j - T (j + 1)))| +
          |(c * T 0 + ∑ j ∈ Finset.range N, (r (xs j) - c) * (T j - T (j + 1))) - p (xs i)| :=
          abs_sub_le _ _ _
      _ ≤ M / 20 + (M / 16 + 2 * M * (1 / 15 + 1 / 15)) := add_le_add hI hdiff
      _ ≤ 7 / 10 * M := by linarith

theorem eD_nonneg (j : ℕ) : 0 ≤ eD j := by unfold eD; positivity

theorem iter (n : ℕ) : ∀ (r : ℝ → ℝ) (M : ℝ), Tendsto (fun i => r (xs i)) atTop (𝓝 (r 1)) →
    (∀ z ∈ pointSet xs, |r z| ≤ M) →
    ∃ p, InSpan eD p ∧ ∀ z ∈ pointSet xs, |r z - p z| ≤ (7 / 10) ^ n * M := by
  induction n with
  | zero =>
    intro r M _ hM
    exact ⟨fun _ => 0, InSpan.zero _, fun z hz => by simpa using hM z hz⟩
  | succ n ih =>
    intro r M hr hM
    obtain ⟨p, hp, hpb⟩ := ih r M hr hM
    have hpc : Continuous p := InSpan.cont eD_nonneg hp
    have h1 := (hpc.tendsto 1).comp xs_tendsto
    obtain ⟨q, hq, hqb⟩ := step (fun z => r z - p z) ((7 / 10) ^ n * M) (hr.sub h1) hpb
    refine ⟨fun z => p z + q z, hp.add hq, fun z hz => ?_⟩
    have := hqb z hz
    calc |r z - (p z + q z)| = |r z - p z - q z| := by ring_nf
      _ ≤ 7 / 10 * ((7 / 10) ^ n * M) := this
      _ = (7 / 10) ^ (n + 1) * M := by ring

theorem dense : UniformlyComplete (pointSet xs) eD := by
  intro f ε hε
  classical
  let F : ℝ → ℝ := fun z => if h : z ∈ pointSet xs then f ⟨z, h⟩ else 0
  have hF : ∀ z (h : z ∈ pointSet xs), F z = f ⟨z, h⟩ := fun z h => by simp [F, h]
  have hcomp : IsCompact (pointSet xs) := xs_tendsto.isCompact_insert_range
  haveI : CompactSpace (pointSet xs) := isCompact_iff_compactSpace.mp hcomp
  obtain ⟨M, hM⟩ := (isCompact_univ (X := pointSet xs)).exists_bound_of_continuousOn
    f.continuous.continuousOn
  have hFM : ∀ z ∈ pointSet xs, |F z| ≤ M := by
    intro z hz
    rw [hF z hz]
    have := hM ⟨z, hz⟩ (Set.mem_univ _)
    rwa [Real.norm_eq_abs] at this
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hFM 1 mem_K_1)
  have hseq : Tendsto (fun i => (⟨xs i, mem_K_x i⟩ : pointSet xs)) atTop
      (𝓝 ⟨1, mem_K_1⟩) := tendsto_subtype_rng.mpr xs_tendsto
  have hFt : Tendsto (fun i => F (xs i)) atTop (𝓝 (F 1)) := by
    have := (f.continuous.tendsto _).comp hseq
    rw [hF 1 mem_K_1]
    refine this.congr (fun i => ?_)
    simp only [Function.comp]
    rw [hF _ (mem_K_x i)]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (M + 1) by positivity)
    (show (7 / 10 : ℝ) < 1 by norm_num)
  obtain ⟨p, ⟨s, a, ha⟩, hp⟩ := iter n F M hFt hFM
  refine ⟨s, a, fun z => ?_⟩
  have h1 := hp z z.2
  rw [hF z z.2, ha] at h1
  have h2 : (7 / 10 : ℝ) ^ n * M < ε := by
    have h3 : (7 / 10 : ℝ) ^ n * (M + 1) < ε := by
      rwa [lt_div_iff₀ (by linarith)] at hn
    have : 0 ≤ (7 / 10 : ℝ) ^ n := by positivity
    nlinarith
  exact lt_of_le_of_lt h1 h2

theorem nondense : ¬ UniformlyComplete (pointSet xs) eN := by
  intro hU
  have hx01 : xs 0 < xs 1 := by
    unfold xs ss
    have := pow_lt_pow_right_of_lt_one₀ (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num) (bb_smono (show 0 < 1 by norm_num))
    linarith
  let g : C(ℝ, ℝ) := ⟨fun z => max 0 (min 1 ((z - xs 0) / (xs 1 - xs 0))), by fun_prop⟩
  obtain ⟨s, a, ha⟩ := hU (g.restrict (pointSet xs)) (1 / 4) (by norm_num)
  have hg : ∀ z : pointSet xs, (g.restrict (pointSet xs)) z =
      max 0 (min 1 (((z : ℝ) - xs 0) / (xs 1 - xs 0))) := fun z => rfl
  set P : ℝ → ℝ := fun z => ∑ j ∈ s, a j * Real.rpow z (eN j) with hPdef
  have hPx : ∀ i, P (xs i) = ∑ j ∈ s, a j * xs i ^ nn (2 * j) := by
    intro i; simp only [hPdef, eN, rp]
  have hb : ∀ i, |P (xs i)| ≤ 5 / 4 := by
    intro i
    have h1 := ha ⟨xs i, mem_K_x i⟩
    rw [hg] at h1
    have h2 : |max 0 (min 1 ((xs i - xs 0) / (xs 1 - xs 0)))| ≤ 1 := by
      rw [abs_le]; constructor
      · have := le_max_left 0 (min 1 ((xs i - xs 0) / (xs 1 - xs 0))); linarith
      · exact max_le (by norm_num) (min_le_left _ _)
    have h3 := abs_sub_abs_le_abs_sub (P (xs i)) (max 0 (min 1 ((xs i - xs 0) / (xs 1 - xs 0))))
    rw [abs_sub_comm] at h3
    have : |max 0 (min 1 ((xs i - xs 0) / (xs 1 - xs 0))) - P (xs i)| < 1 / 4 := h1
    linarith
  have hd : 1 / 2 < P (xs 1) - P (xs 0) := by
    have h0 := ha ⟨xs 0, mem_K_x 0⟩
    have h1 := ha ⟨xs 1, mem_K_x 1⟩
    rw [hg] at h0 h1
    have v0 : max 0 (min 1 ((xs 0 - xs 0) / (xs 1 - xs 0))) = 0 := by simp
    have v1 : max 0 (min 1 ((xs 1 - xs 0) / (xs 1 - xs 0))) = 1 := by
      rw [div_self (by linarith)]; simp
    simp only at h0 h1
    rw [v0] at h0; rw [v1] at h1
    have h0' : |0 - P (xs 0)| < 1 / 4 := h0
    have h1' : |1 - P (xs 1)| < 1 / 4 := h1
    rw [abs_lt] at h0' h1'
    linarith
  -- the approximate triangular structure
  set T : ℕ → ℕ → ℝ := fun i j => if 2 * j ≤ i then 1 else 0 with hT
  -- bound on coefficients
  obtain ⟨A, hA0, hA, hAm⟩ : ∃ A : ℝ, 0 ≤ A ∧ (∀ j ∈ s, |a j| ≤ A) ∧
      (A = 0 ∨ ∃ m ∈ s, |a m| = A) := by
    rcases s.eq_empty_or_nonempty with h | h
    · exact ⟨0, le_refl _, fun j hj => by simp [h] at hj, Or.inl rfl⟩
    · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s (fun j => |a j|) h
      exact ⟨|a m|, abs_nonneg _, hmax, Or.inr ⟨m, hm, rfl⟩⟩
  have tri : ∀ i, |∑ j ∈ s, a j * T i j - P (xs i)| ≤ A * (1 / 15) := by
    intro i
    rw [hPx, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ s, |a j * T i j - a j * xs i ^ nn (2 * j)|
        ≤ ∑ j ∈ s, A * er j := by
          apply Finset.sum_le_sum
          intro j hj
          rw [← mul_sub, abs_mul, abs_sub_comm]
          apply mul_le_mul (hA j hj) _ (abs_nonneg _) hA0
          have e := est' i (2 * j)
          have e2 : T i j = if 2 * j ≤ i then 1 else 0 := rfl
          rw [e2]
          exact e.trans (er_anti (by omega))
      _ = A * ∑ j ∈ s, er j := by rw [Finset.mul_sum]
      _ ≤ A * (1 / 15) := mul_le_mul_of_nonneg_left (er_sum s) hA0
  have hAb : A ≤ 75 / 26 := by
    rcases hAm with h0 | ⟨m, hm, hmA⟩
    · rw [h0]; norm_num
    · have t1 := tri (2 * m)
      have t2 := tri (2 * m - 2)
      have b1 := hb (2 * m)
      have b2 := hb (2 * m - 2)
      have a1 := abs_sub_abs_le_abs_sub (∑ j ∈ s, a j * T (2 * m) j) (P (xs (2 * m)))
      have a2 := abs_sub_abs_le_abs_sub (∑ j ∈ s, a j * T (2 * m - 2) j) (P (xs (2 * m - 2)))
      have a3 := abs_sub (∑ j ∈ s, a j * T (2 * m) j) (∑ j ∈ s, a j * T (2 * m - 2) j)
      by_cases hm0 : m = 0
      · subst hm0
        have hid : a 0 = ∑ j ∈ s, a j * T (2 * 0) j := by
          rw [Finset.sum_eq_single 0]
          · simp [hT]
          · intro j _ hj; simp only [hT]; rw [if_neg (by omega), mul_zero]
          · intro h; exact absurd hm h
        rw [hid] at hmA
        linarith
      · have hid : a m = ∑ j ∈ s, a j * T (2 * m) j - ∑ j ∈ s, a j * T (2 * m - 2) j := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single m]
          · simp only [hT]; rw [if_pos (by omega), if_neg (by omega)]; ring
          · intro j _ hj; simp only [hT]; rw [← mul_sub]
            split_ifs <;> first | ring1 | (exfalso; omega)
          · intro h; exact absurd hm h
        rw [hid] at hmA
        linarith
  have t0 := tri 0
  have t1 := tri 1
  have hsame : ∑ j ∈ s, a j * T 1 j = ∑ j ∈ s, a j * T 0 j := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [hT]
    split_ifs <;> first | ring1 | (exfalso; omega)
  rw [hsame] at t1
  rw [abs_le] at t0 t1
  linarith

end OMA.P512090

open OMA.P512090 in
theorem OMA.solution : type_of% @OMA.S_mo_512090.main := by
  refine ⟨xs, ?_, ?_, xs_tendsto, eD, eN, ?_, ?_, dense, nondense⟩
  · intro i j h
    unfold xs ss
    have := pow_lt_pow_right_of_lt_one₀ (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num) (bb_smono h)
    linarith
  · intro i
    exact ⟨by unfold xs; linarith [ss_lt_one i], by unfold xs; linarith [ss_pos i]⟩
  · refine ⟨?_, fun j => by unfold eD nn; positivity, ?_⟩
    · intro i j h
      unfold eD nn
      push_cast
      exact pow_lt_pow_right₀ (by norm_num) (by unfold mm; nlinarith)
    · refine Summable.of_nonneg_of_le (fun j => by unfold eD nn; positivity) (fun j => ?_)
        (summable_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
          (show (1 / 2 : ℝ) < 1 by norm_num))
      unfold eD nn
      push_cast
      rw [← one_div, ← one_div_pow]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold mm; nlinarith)
  · refine ⟨?_, fun j => by unfold eN nn; positivity, ?_⟩
    · intro i j h
      unfold eN nn
      push_cast
      exact pow_lt_pow_right₀ (by norm_num) (by unfold mm; nlinarith)
    · refine Summable.of_nonneg_of_le (fun j => by unfold eN nn; positivity) (fun j => ?_)
        (summable_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
          (show (1 / 2 : ℝ) < 1 by norm_num))
      unfold eN nn
      push_cast
      rw [← one_div, ← one_div_pow]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold mm; nlinarith)
