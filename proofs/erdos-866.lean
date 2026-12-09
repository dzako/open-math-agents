import OMAStatements.S_erdos_866

/-!
# Erdős Problem 866: direct proof (reduction erdos-866.R1 with its four steps proved)

Credit: @gityosnax

Erdős Problem 866 (Choi, Erdős, Szemerédi). `main` of the statement is the conjunction of six known estimates for
`g_k(N)`. The reduction part below proves three of them outright and reduces the rest to four steps, each
proved further down:

* proved here: `g_3(N) = 2` for all large `N`; the lower halves `log N = O(g_5(N))` (odd numbers plus powers of two)
  and `sqrt N = O(g_6(N))` (odd numbers plus twice an odd Sidon set of Erdős-Turán type);
* H1: `g_4` is bounded (Choi, Erdős, Szemerédi; van Doorn: `g_4(N) ≤ 2032`);
* H2: `g_5(N) = O(log N)`;
* H3: `g_6(N) = O(sqrt N)`;
* H4: `g_k(N) = O(N ^ (1 - 2 ^ (-k)))` for every `k ≥ 3`, and `g_k(N) > N ^ (1 - ε)` for all large `k` and `N`.

The hypotheses are stated with the statement's own `g`, so a step is exactly the corresponding part of the problem.
-/

namespace OMA.R_erdos_866_R1

open Filter

/-- `g_4` is bounded. -/
def H1 : Prop := ∃ C : ℕ, ∀ N : ℕ, OMA.S_erdos_866.g 4 N ≤ C

/-- Upper half of the logarithmic estimate: `g_5(N) = O(log N)`. -/
def H2 : Prop :=
  Asymptotics.IsBigO atTop (fun N : ℕ => (OMA.S_erdos_866.g 5 N : ℝ)) (fun N : ℕ => Real.log N)

/-- Upper half of the square-root estimate: `g_6(N) = O(sqrt N)`. -/
def H3 : Prop :=
  Asymptotics.IsBigO atTop (fun N : ℕ => (OMA.S_erdos_866.g 6 N : ℝ)) (fun N : ℕ => Real.sqrt N)

/-- The general upper bound and the lower bound for large `k`. -/
def H4 : Prop :=
  (∀ k : ℕ, 3 ≤ k →
      Asymptotics.IsBigO atTop (fun N : ℕ => (OMA.S_erdos_866.g k N : ℝ))
        (fun N : ℕ => (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 - ε) < (OMA.S_erdos_866.g k N : ℝ))


/-- The threshold set is never empty: `N + 1` extra elements do not fit in `[1, 2N]`. -/
theorem threshold_succ (k N : ℕ) : OMA.S_erdos_866.IsThreshold k N (N + 1) := by
  intro A hA hcard
  exfalso
  have h := Finset.card_le_card hA
  simp only [Nat.card_Icc] at h
  omega

/-- A set of size `N + m` in `[1, 2N]` without a `k`-configuration forces `g k N > m`. -/
theorem lt_g_of_witness (k N m : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 (2 * N))
    (hcard : N + m ≤ A.card) (hfree : ¬ OMA.S_erdos_866.HasPairwiseSums k A) :
    m < OMA.S_erdos_866.g k N := by
  unfold OMA.S_erdos_866.g
  have hne : ({m : ℕ | OMA.S_erdos_866.IsThreshold k N m} : Set ℕ).Nonempty :=
    ⟨N + 1, threshold_succ k N⟩
  have key : ∀ t ∈ ({m : ℕ | OMA.S_erdos_866.IsThreshold k N m} : Set ℕ), m + 1 ≤ t := by
    intro t ht
    by_contra hlt
    exact hfree (ht A hA (by omega))
  have := le_csInf hne key
  omega

/-- Three distinct powers of two never satisfy all three strict triangle inequalities. -/
theorem pow_two_no_triangle (a b c : ℕ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : 2 ^ c < 2 ^ a + 2 ^ b) (h2 : 2 ^ b < 2 ^ a + 2 ^ c) (h3 : 2 ^ a < 2 ^ b + 2 ^ c) : False := by
  have key : ∀ x y : ℕ, x < y → 2 * 2 ^ x ≤ 2 ^ y := by
    intro x y hxy
    have : 2 ^ (x + 1) ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) hxy
    rw [pow_succ] at this
    linarith
  rcases Nat.lt_or_gt_of_ne hab with hab' | hab'
  · rcases Nat.lt_or_gt_of_ne hbc with hbc' | hbc'
    · have := key a c (by omega); have := key b c hbc'; omega
    · rcases Nat.lt_or_gt_of_ne hac with hac' | hac'
      · have := key a b hab'; have := key c b hbc'; omega
      · have := key a b hab'; have := key c b hbc'; omega
  · rcases Nat.lt_or_gt_of_ne hac with hac' | hac'
    · have := key a c hac'; have := key b c (by omega); omega
    · rcases Nat.lt_or_gt_of_ne hbc with hbc' | hbc'
      · have := key b a hab'; have := key c a hac'; omega
      · have := key b a hab'; have := key c a hac'; omega

/-- The odd numbers of `[1, 2N]` together with the powers `2, 4, …, 2 ^ (J + 1)` (where `2 ^ J ≤ N`) contain no
5-configuration: three witnesses of equal parity would give three distinct even pairwise sums, all powers of two, that
satisfy the strict triangle inequalities. -/
theorem odd_pow_free (N J : ℕ) :
    ¬ OMA.S_erdos_866.HasPairwiseSums 5
      ((Finset.range N).image (fun i => 2 * i + 1) ∪ (Finset.range (J + 1)).image (fun t => 2 ^ (t + 1))) := by
  rintro ⟨b, hinj, hpos, hsum⟩
  set A := (Finset.range N).image (fun i => 2 * i + 1) ∪ (Finset.range (J + 1)).image (fun t => 2 ^ (t + 1))
  have hsum' : ∀ i j : Fin 5, i ≠ j → b i + b j ∈ A := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hsum i j h
    · rw [add_comm]; exact hsum j i h
  -- an even element of `A` is a power of two
  have hpow : ∀ x ∈ A, x % 2 = 0 → ∃ t, x = 2 ^ t := by
    intro x hx hev
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
      omega
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp h
      exact ⟨t + 1, rfl⟩
  -- three witnesses of equal parity
  have hsplit : ((Finset.univ : Finset (Fin 5)).filter (fun i => b i % 2 = 0)).card +
      ((Finset.univ : Finset (Fin 5)).filter (fun i => ¬ b i % 2 = 0)).card = 5 := by
    rw [Finset.card_filter_add_card_filter_not]; simp
  have hthree : ∃ i j l : Fin 5, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ b i % 2 = b j % 2 ∧ b i % 2 = b l % 2 := by
    by_cases h : 2 < ((Finset.univ : Finset (Fin 5)).filter (fun i => b i % 2 = 0)).card
    · obtain ⟨i, j, l, hi, hj, hl, hij, hil, hjl⟩ := Finset.two_lt_card_iff.mp h
      simp only [Finset.mem_filter] at hi hj hl
      exact ⟨i, j, l, hij, hil, hjl, by omega, by omega⟩
    · have h' : 2 < ((Finset.univ : Finset (Fin 5)).filter (fun i => ¬ b i % 2 = 0)).card := by omega
      obtain ⟨i, j, l, hi, hj, hl, hij, hil, hjl⟩ := Finset.two_lt_card_iff.mp h'
      simp only [Finset.mem_filter] at hi hj hl
      exact ⟨i, j, l, hij, hil, hjl, by omega, by omega⟩
  obtain ⟨i, j, l, hij, hil, hjl, hpij, hpil⟩ := hthree
  obtain ⟨x, hx⟩ := hpow _ (hsum' i j hij) (by omega)
  obtain ⟨y, hy⟩ := hpow _ (hsum' i l hil) (by omega)
  obtain ⟨z, hz⟩ := hpow _ (hsum' j l hjl) (by omega)
  have hbij : b i ≠ b j := fun h => hij (hinj h)
  have hbil : b i ≠ b l := fun h => hil (hinj h)
  have hbjl : b j ≠ b l := fun h => hjl (hinj h)
  have pi := hpos i; have pj := hpos j; have pl := hpos l
  have hxy : x ≠ y := by intro h; subst h; omega
  have hxz : x ≠ z := by intro h; subst h; omega
  have hyz : y ≠ z := by intro h; subst h; omega
  exact pow_two_no_triangle x y z hxy hxz hyz (by omega) (by omega) (by omega)

/-- `g_5(N) ≥ log₂ N + 2`, in the form needed for the lower half of the logarithmic estimate. -/
theorem g5_ge_log (N : ℕ) (hN : N ≠ 0) : Nat.log 2 N + 1 < OMA.S_erdos_866.g 5 N := by
  set J := Nat.log 2 N
  set A := (Finset.range N).image (fun i => 2 * i + 1) ∪ (Finset.range (J + 1)).image (fun t => 2 ^ (t + 1))
  have hJ : 2 ^ J ≤ N := Nat.pow_log_le_self 2 hN
  have hsub : A ⊆ Finset.Icc 1 (2 * N) := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      simp only [Finset.mem_range] at hi
      simp only [Finset.mem_Icc]; omega
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
      simp only [Finset.mem_range] at ht
      have h1 : 2 ^ (t + 1) ≤ 2 ^ (J + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
      rw [pow_succ] at h1
      simp only [Finset.mem_Icc]; omega
  have hdisj : Disjoint ((Finset.range N).image (fun i => 2 * i + 1))
      ((Finset.range (J + 1)).image (fun t => 2 ^ (t + 1))) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t, -, ht⟩ := Finset.mem_image.mp hx'
    have : 2 ^ (t + 1) % 2 = 0 := by rw [pow_succ]; simp
    omega
  have hcard : A.card = N + (J + 1) := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (by intro a b h; simp at h; omega),
      Finset.card_image_of_injective _ (by intro a b h; simpa using Nat.pow_right_injective (le_refl 2) h)]
    simp
  exact lt_g_of_witness 5 N (J + 1) A hsub hcard.ge (odd_pow_free N J)

/-- The lower half of the logarithmic estimate for `g_5`. -/
theorem g5_lower : Asymptotics.IsBigO atTop (fun N : ℕ => Real.log N)
    (fun N : ℕ => (OMA.S_erdos_866.g 5 N : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 (eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
  have hN0 : N ≠ 0 := by omega
  have hg := g5_ge_log N hN0
  have hlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hlog : Real.log N < (Nat.log 2 N + 1 : ℕ) * Real.log 2 := by
    rw [← Real.log_pow]
    apply Real.log_lt_log hpos
    exact_mod_cast hlt
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgR : ((Nat.log 2 N + 1 : ℕ) : ℝ) < (OMA.S_erdos_866.g 5 N : ℝ) := by exact_mod_cast hg
  have hJ0 : (0 : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_nonneg (by positivity), one_mul]
  nlinarith

lemma threshold_exists (k N : ℕ) : ∃ m, OMA.S_erdos_866.IsThreshold k N m := by
  refine ⟨N + 1, ?_⟩
  intro A hA hcard
  have h := Finset.card_le_card hA
  simp only [Nat.card_Icc] at h
  omega

lemma threshold_g (k N : ℕ) : OMA.S_erdos_866.IsThreshold k N (OMA.S_erdos_866.g k N) := by
  exact Nat.sInf_mem (threshold_exists k N)

lemma counterexample_lt_g {k N s : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 (2 * N)) (hc : N + s ≤ A.card)
    (hn : ¬ OMA.S_erdos_866.HasPairwiseSums k A) : s < OMA.S_erdos_866.g k N := by
  by_contra h
  exact hn (threshold_g k N A hA (by omega))

lemma odd_image (N x : ℕ) :
    x ∈ (Finset.range N).image (fun i => 2 * i + 1) ↔ 1 ≤ x ∧ x ≤ 2 * N ∧ x % 2 = 1 := by
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨h1, h2, h3⟩
    exact ⟨x / 2, by omega, by omega⟩

lemma odd_card (N : ℕ) : ((Finset.range N).image (fun i => 2 * i + 1)).card = N := by
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro x y h
  dsimp at h
  omega

lemma triangle {A : Finset ℕ} {x y z : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h1 : z < x + y) (h2 : y < x + z) (h3 : x < y + z)
    (hp : (x + y + z) % 2 = 0) : OMA.S_erdos_866.HasPairwiseSums 3 A := by
  refine ⟨![(x + y - z) / 2, (x + z - y) / 2, (y + z - x) / 2], ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> omega
  · intro i
    fin_cases i <;> simp <;> omega
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
    · convert hx using 1; omega
    · convert hy using 1; omega
    · convert hz using 1; omega

lemma g3_lower (N : ℕ) (hN : 1 ≤ N) : 2 ≤ OMA.S_erdos_866.g 3 N := by
  let A := insert 2 ((Finset.range N).image (fun i => 2 * i + 1))
  have h2 : 2 ∉ (Finset.range N).image (fun i => 2 * i + 1) := by
    rw [odd_image]
    omega
  have hc : A.card = N + 1 := by
    simp [A, Finset.card_insert_of_notMem h2, odd_card]
  have hs : A ⊆ Finset.Icc 1 (2 * N) := by
    intro x hx
    simp only [A, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · simp only [Finset.mem_Icc]; omega
    · have h := (odd_image N x).mp hx
      exact Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩
  have hn : ¬ OMA.S_erdos_866.HasPairwiseSums 3 A := by
    rintro ⟨b, hi, hp, hb⟩
    have ho (i j : Fin 3) (hij : i < j) : (b i + b j) % 2 = 1 := by
      have hm := hb i j hij
      simp only [A, Finset.mem_insert] at hm
      rcases hm with he | he
      · have hne : b i ≠ b j := fun h => (ne_of_lt hij) (hi h)
        have := hp i
        have := hp j
        omega
      · exact ((odd_image N _).mp he).2.2
    have h01 := ho 0 1 (by decide)
    have h02 := ho 0 2 (by decide)
    have h12 := ho 1 2 (by decide)
    omega
  have := counterexample_lt_g hs (show N + 1 ≤ A.card by omega) hn
  omega

lemma even_fiber_bound {A : Finset ℕ} (hn : ¬ OMA.S_erdos_866.HasPairwiseSums 3 A)
    {H j : ℕ} (hH : 0 < H) (hj : 1 ≤ j) :
    (A.filter (fun x => x % 2 = 0 ∧ x / H = j)).card ≤ 2 := by
  by_contra hc
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp (by omega :
    2 < (A.filter (fun x => x % 2 = 0 ∧ x / H = j)).card)
  simp only [Finset.mem_filter] at hx hy hz
  have bounds (a : ℕ) (ha : a / H = j) : j * H ≤ a ∧ a < (j + 1) * H := by
    constructor
    · exact (Nat.le_div_iff_mul_le hH).mp (by omega)
    · exact (Nat.div_lt_iff_lt_mul hH).mp (by omega)
  have bx := bounds x hx.2.2
  have byy := bounds y hy.2.2
  have bz := bounds z hz.2.2
  have ht : H ≤ j * H := by nlinarith
  exact hn (triangle hx.1 hy.1 hz.1 hxy hxz hyz (by nlinarith)
    (by nlinarith) (by nlinarith) (by omega))

lemma odd_high_inj {A : Finset ℕ} {N e : ℕ}
    (hn : ¬ OMA.S_erdos_866.HasPairwiseSums 3 A)
    (he : e ∈ A) (hep : e % 2 = 0) (he4 : 4 ≤ e) (heN : e ≤ 2 * N) :
    Set.InjOn (fun x : ℕ => x / 4) ↑(A.filter (fun x => x % 2 = 1 ∧ N ≤ x)) := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
  dsimp at hxy
  by_contra hne
  have hxe : x ≠ e := by omega
  have hye : y ≠ e := by omega
  exact hn (triangle hx.1 hy.1 he hne hxe hye (by omega) (by omega) (by omega)
    (by omega))

lemma g3_upper (N : ℕ) (hN : 1024 ≤ N) : OMA.S_erdos_866.IsThreshold 3 N 2 := by
  intro A hA hc
  by_contra hn
  have hb (x : ℕ) (hx : x ∈ A) : 1 ≤ x ∧ x ≤ 2 * N := Finset.mem_Icc.mp (hA hx)
  obtain ⟨e, he, hep, he4⟩ : ∃ e ∈ A, e % 2 = 0 ∧ 4 ≤ e := by
    by_contra he
    push Not at he
    have hs : A ⊆ insert 2 ((Finset.range N).image (fun i => 2 * i + 1)) := by
      intro x hx
      by_cases h2 : x = 2
      · simp [h2]
      · apply Finset.mem_insert_of_mem
        rw [odd_image]
        have := hb x hx
        have := he x hx
        omega
    have hd := Finset.card_le_card hs
    have hi := Finset.card_insert_le 2 ((Finset.range N).image (fun i => 2 * i + 1))
    rw [odd_card] at hi
    omega
  let E := A.filter (fun x => x % 2 = 0)
  let O := A.filter (fun x => x % 2 = 1)
  have hEO : E.card + O.card = A.card := by
    have := Finset.card_filter_add_card_filter_not (s := A) (fun x : ℕ => x % 2 = 0)
    have heq : A.filter (fun x => ¬ x % 2 = 0) = O := by
      ext x
      simp only [O, Finset.mem_filter]
      have hp : (¬ x % 2 = 0) ↔ x % 2 = 1 := by omega
      rw [hp]
    rwa [heq] at this
  let H := N / 16 + 1
  have hH : 0 < H := by dsimp [H]; omega
  have hNH : N < 16 * H := by dsimp [H]; omega
  have hsmall : (E.filter (fun x => x < H)).card ≤ H := by
    calc
      _ ≤ (Finset.range H).card := Finset.card_le_card (by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_range] at *
        exact hx.2)
      _ = H := Finset.card_range H
  have hlarge : (E.filter (fun x => ¬ x < H)).card ≤ 66 := by
    have hc' := Finset.card_le_mul_card_image_of_maps_to
      (f := fun x : ℕ => x / H) (s := E.filter (fun x => ¬ x < H))
      (t := Finset.range 33) (fun x hx => ?_) 2 (fun j hj => ?_)
    · simpa using hc'
    · rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hH]
      have hxA : x ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
      have := (hb x hxA).2
      nlinarith
    · by_cases hj0 : j = 0
      · have hz : {a ∈ E.filter (fun x => ¬ x < H) | a / H = j} = ∅ := by
          ext x
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          intro hx
          have hd := Nat.div_lt_iff_lt_mul (x := x) (y := 1) hH
          have : x / H < 1 := by omega
          have := hd.mp this
          omega
        rw [hz]
        simp
      · have hs : {a ∈ E.filter (fun x => ¬ x < H) | a / H = j} ⊆
            A.filter (fun x => x % 2 = 0 ∧ x / H = j) := by
          intro x hx
          simp only [Finset.mem_filter, E] at *
          exact ⟨hx.1.1.1, hx.1.1.2, hx.2⟩
        exact (Finset.card_le_card hs).trans (even_fiber_bound hn hH (by omega))
  have hE : E.card ≤ N / 16 + 67 := by
    have := Finset.card_filter_add_card_filter_not (s := E) (fun x : ℕ => x < H)
    have hHval : H = N / 16 + 1 := rfl
    omega
  have holow : (O.filter (fun x => x < N)).card ≤ N / 2 + 1 := by
    have hh := Finset.card_le_card_of_injOn (s := O.filter (fun x => x < N))
      (t := Finset.range (N / 2 + 1)) (fun x : ℕ => x / 2) ?_ ?_
    · simpa using hh
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, O] at *
      omega
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter, O] at hx hy
      dsimp at hxy
      omega
  have hohigh : (O.filter (fun x => ¬ x < N)).card ≤ N / 2 + 1 - N / 4 := by
    have hh := Finset.card_le_card_of_injOn (s := O.filter (fun x => ¬ x < N))
      (t := Finset.Icc (N / 4) (N / 2)) (fun x : ℕ => x / 4) ?_ ?_
    · simpa only [Nat.card_Icc] using hh
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, O] at hx
      have := hb x hx.1.1
      simp only [Finset.mem_coe, Finset.mem_Icc]
      omega
    · intro x hx y hy hxy
      apply odd_high_inj hn he hep he4 (hb e he).2
      · simpa only [Finset.mem_coe, Finset.mem_filter, O, not_lt, and_assoc] using hx
      · simpa only [Finset.mem_coe, Finset.mem_filter, O, not_lt, and_assoc] using hy
      · exact hxy
  have hO := Finset.card_filter_add_card_filter_not (s := O) (fun x : ℕ => x < N)
  omega

theorem g3_eventually : ∀ᶠ N : ℕ in Filter.atTop, OMA.S_erdos_866.g 3 N = 2 := by
  filter_upwards [Filter.eventually_ge_atTop 1024] with N hN
  exact le_antisymm (Nat.sInf_le (g3_upper N hN)) (g3_lower N (by omega))

lemma et_inj {p i j : ℕ} (hp : 0 < p)
    (h : 2 * p * i + i ^ 2 % p = 2 * p * j + j ^ 2 % p) : i = j := by
  have hi := Nat.mod_lt (i ^ 2) hp
  have hj := Nat.mod_lt (j ^ 2) hp
  rcases lt_trichotomy i j with hij | hij | hij
  · have := Nat.mul_le_mul_left (2 * p) (show i + 1 ≤ j by omega)
    simp only [Nat.mul_add, Nat.mul_one] at this
    omega
  · exact hij
  · have := Nat.mul_le_mul_left (2 * p) (show j + 1 ≤ i by omega)
    simp only [Nat.mul_add, Nat.mul_one] at this
    omega

lemma et_sidon {p i j k l : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hi : i < p) (_hj : j < p) (hk : k < p) (hl : l < p)
    (h : (2 * p * i + i ^ 2 % p) + (2 * p * j + j ^ 2 % p) =
      (2 * p * k + k ^ 2 % p) + (2 * p * l + l ^ 2 % p)) : i = k ∨ i = l := by
  have hp0 : 0 < p := hp.pos
  have ri := Nat.mod_lt (i ^ 2) hp0
  have rj := Nat.mod_lt (j ^ 2) hp0
  have rk := Nat.mod_lt (k ^ 2) hp0
  have rl := Nat.mod_lt (l ^ 2) hp0
  have hsum : i + j = k + l := by
    rcases lt_trichotomy (i + j) (k + l) with hs | hs | hs
    · have := Nat.mul_le_mul_left (2 * p) (show i + j + 1 ≤ k + l by omega)
      simp only [Nat.mul_add, Nat.mul_one] at this
      omega
    · exact hs
    · have := Nat.mul_le_mul_left (2 * p) (show k + l + 1 ≤ i + j by omega)
      simp only [Nat.mul_add, Nat.mul_one] at this
      omega
  let : Fact p.Prime := ⟨hp⟩
  have hs : (i : ZMod p) + j = k + l := by
    simpa only [Nat.cast_add] using congrArg (fun n : ℕ => (n : ZMod p)) hsum
  have hq : (i : ZMod p) ^ 2 + (j : ZMod p) ^ 2 =
      (k : ZMod p) ^ 2 + (l : ZMod p) ^ 2 := by
    have hm := congrArg (fun n : ℕ => (n : ZMod p)) h
    push_cast at hm
    simpa only [ZMod.natCast_self, ZMod.natCast_mod, Nat.cast_pow, mul_zero, zero_mul, zero_add] using hm
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hh
    have hv := congrArg ZMod.val hh
    have hv2 : (2 : ZMod p).val = 2 := ZMod.val_natCast_of_lt hp2
    rw [hv2, ZMod.val_zero] at hv
    omega
  have hf : (i - k : ZMod p) * (i - l) = 0 := by
    have he : (2 : ZMod p) * ((i - k) * (i - l)) = 0 := by
      calc
        _ = ((i : ZMod p) ^ 2 + j ^ 2 - k ^ 2 - l ^ 2) +
            ((i + j) - (k + l)) * (i - j - k - l) := by ring
        _ = 0 := by rw [hs, hq]; ring
    exact (mul_eq_zero.mp he).resolve_left htwo
  rcases mul_eq_zero.mp hf with hh | hh
  · left
    have he := congrArg ZMod.val (sub_eq_zero.mp hh)
    simpa only [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hk] using he
  · right
    have he := congrArg ZMod.val (sub_eq_zero.mp hh)
    simpa only [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hl] using he


lemma no_six_of_sidon {N : ℕ} {D : Finset ℕ}
    (hodd : ∀ d ∈ D, d % 2 = 1)
    (hsid : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D,
      a + b = c + d → a = c ∨ a = d) :
    ¬ OMA.S_erdos_866.HasPairwiseSums 6
      (((Finset.range N).image (fun i => 2 * i + 1)) ∪ D.image (fun d => 2 * d)) := by
  rintro ⟨b, hinj, hpos, hsum⟩
  have hpair (i j : Fin 6) (hij : i ≠ j) :
      b i + b j ∈ ((Finset.range N).image (fun i => 2 * i + 1)) ∪ D.image (fun d => 2 * d) := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hsum i j h
    · simpa only [Nat.add_comm] using hsum j i h
  have hd (i j : Fin 6) (hij : i ≠ j) (he : (b i + b j) % 2 = 0) :
      ∃ d ∈ D, b i + b j = 2 * d := by
    rcases Finset.mem_union.mp (hpair i j hij) with ho | hd
    · obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp ho
      omega
    · obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp hd
      exact ⟨d, hd, heq.symm⟩
  let E := Finset.univ.filter (fun i : Fin 6 => b i % 2 = 0)
  let O := Finset.univ.filter (fun i : Fin 6 => b i % 2 = 1)
  have hE : E.card ≤ 2 := by
    by_contra hc
    obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp (by omega : 2 < E.card)
    have hi' : b i % 2 = 0 := (Finset.mem_filter.mp hi).2
    have hj' : b j % 2 = 0 := (Finset.mem_filter.mp hj).2
    have hk' : b k % 2 = 0 := (Finset.mem_filter.mp hk).2
    obtain ⟨x, hx, hx'⟩ := hd i j hij (by omega)
    obtain ⟨y, hy, hy'⟩ := hd i k hik (by omega)
    obtain ⟨z, hz, hz'⟩ := hd j k hjk (by omega)
    have := hodd x hx
    have := hodd y hy
    have := hodd z hz
    omega
  have hO : O.card ≤ 3 := by
    by_contra hc
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < O.card)
    have hc' : 2 < (O.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
    obtain ⟨j, hj, k, hk, l, hl, hjk, hjl, hkl⟩ := Finset.two_lt_card.mp hc'
    simp only [Finset.mem_erase] at hj hk hl
    have hi' : b i % 2 = 1 := (Finset.mem_filter.mp hi).2
    have hj' : b j % 2 = 1 := (Finset.mem_filter.mp hj.2).2
    have hk' : b k % 2 = 1 := (Finset.mem_filter.mp hk.2).2
    have hl' : b l % 2 = 1 := (Finset.mem_filter.mp hl.2).2
    obtain ⟨x, hx, hx'⟩ := hd i j (Ne.symm hj.1) (by omega)
    obtain ⟨y, hy, hy'⟩ := hd k l hkl (by omega)
    obtain ⟨z, hz, hz'⟩ := hd i k (Ne.symm hk.1) (by omega)
    obtain ⟨w, hw, hw'⟩ := hd j l hjl (by omega)
    rcases hsid x hx y hy z hz w hw (by omega) with he | he
    · exact hjk (hinj (by omega))
    · exact hl.1 (hinj (by omega))
  have htotal : E.card + O.card = 6 := by
    have hh := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6)))
      (fun i => b i % 2 = 0)
    have heq : (Finset.univ.filter (fun i : Fin 6 => ¬ b i % 2 = 0)) = O := by
      ext i
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [heq] at hh
    simpa only [Finset.card_univ, Fintype.card_fin] using hh
  omega

lemma prime_lower (N p : ℕ) (hp : p.Prime) (hp2 : 2 < p) (hsize : 4 * p ^ 2 ≤ N) :
    p < OMA.S_erdos_866.g 6 N := by
  let f : ℕ → ℕ := fun i => 2 * (2 * p * i + i ^ 2 % p) + 1
  let D := (Finset.range p).image f
  let A := ((Finset.range N).image (fun i => 2 * i + 1)) ∪ D.image (fun d => 2 * d)
  have hf : Function.Injective f := by
    intro i j he
    apply et_inj hp.pos
    dsimp [f] at he
    omega
  have hDcard : D.card = p := by
    simp only [D, Finset.card_image_of_injective _ hf, Finset.card_range]
  have hodd : ∀ d ∈ D, d % 2 = 1 := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    dsimp [f]
    omega
  have hDsize : ∀ d ∈ D, 1 ≤ d ∧ d ≤ N := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    have hi' := Finset.mem_range.mp hi
    have hr := Nat.mod_lt (i ^ 2) hp.pos
    have hmul := Nat.mul_le_mul_left (4 * p) (show i + 1 ≤ p by omega)
    dsimp [f]
    constructor
    · omega
    · nlinarith
  have hsid : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D,
      a + b = c + d → a = c ∨ a = d := by
    intro a ha b hb c hc d hd he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hd
    have he' : (2 * p * i + i ^ 2 % p) + (2 * p * j + j ^ 2 % p) =
        (2 * p * k + k ^ 2 % p) + (2 * p * l + l ^ 2 % p) := by
      dsimp [f] at he
      omega
    rcases et_sidon hp hp2 (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      (Finset.mem_range.mp hk) (Finset.mem_range.mp hl) he' with he | he
    · exact Or.inl (congrArg f he)
    · exact Or.inr (congrArg f he)
  have hA : A ⊆ Finset.Icc 1 (2 * N) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have hh := (odd_image N x).mp hx
      exact Finset.mem_Icc.mpr ⟨hh.1, hh.2.1⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      have hh := hDsize d hd
      simp only [Finset.mem_Icc]
      omega
  have hc : A.card = N + p := by
    have hdis : Disjoint ((Finset.range N).image (fun i => 2 * i + 1))
        (D.image (fun d => 2 * d)) := by
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      have hh := (odd_image N x).mp hx
      obtain ⟨d, hd, he⟩ := Finset.mem_image.mp hx'
      omega
    have hi2 : Function.Injective (fun d : ℕ => 2 * d) := by
      intro x y he
      dsimp at he
      omega
    dsimp [A]
    rw [Finset.card_union_of_disjoint hdis, odd_card, Finset.card_image_of_injective _ hi2, hDcard]
  exact counterexample_lt_g hA (by omega) (no_six_of_sidon hodd hsid)

theorem g6_lower : Asymptotics.IsBigO Filter.atTop (fun N : ℕ => Real.sqrt N)
      (fun N : ℕ => (OMA.S_erdos_866.g 6 N : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound 4
  filter_upwards [Filter.eventually_ge_atTop 64] with N hN
  have hs8 : 8 ≤ Nat.sqrt N := (Nat.le_sqrt).mpr (by omega)
  let r := Nat.sqrt N / 4
  have hr : 2 ≤ r := by dsimp [r]; omega
  obtain ⟨p, hp, hpr, hp2r⟩ := Nat.exists_prime_lt_and_le_two_mul r (by omega)
  have hp2 : 2 < p := by omega
  have hps : 2 * p ≤ Nat.sqrt N := by
    have hh := Nat.div_mul_le_self (Nat.sqrt N) 4
    dsimp [r] at hp2r
    omega
  have hsize : 4 * p ^ 2 ≤ N := by
    calc
      4 * p ^ 2 = (2 * p) * (2 * p) := by ring
      _ ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_self_le_mul_self hps
      _ ≤ N := Nat.sqrt_le N
  have hg := prime_lower N p hp hp2 hsize
  have hnat : Nat.sqrt N + 1 ≤ 4 * OMA.S_erdos_866.g 6 N := by
    dsimp [r] at hpr
    omega
  have hreal : Real.sqrt (N : ℝ) ≤ (Nat.sqrt N : ℝ) + 1 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · have hh := Nat.lt_succ_sqrt N
      have hh' : N ≤ (Nat.sqrt N + 1) ^ 2 := by nlinarith
      exact_mod_cast hh'
  have hh : Real.sqrt (N : ℝ) ≤ 4 * (OMA.S_erdos_866.g 6 N : ℝ) :=
    hreal.trans (by exact_mod_cast hnat)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (show (0 : ℝ) ≤ (OMA.S_erdos_866.g 6 N : ℝ) by positivity)] using hh

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_erdos_866.main := by
  intro h1 h2 h3 h4
  exact ⟨g3_eventually, h1, h2.antisymm g5_lower, h3.antisymm g6_lower, h4.1, h4.2⟩

end OMA.R_erdos_866_R1

/-! ## Step H1 -/

namespace OMA.E866S1
open Finset

lemma u45_mono {k : ℕ} {A B : Finset ℕ} (h : A ⊆ B)
    (hc : OMA.S_erdos_866.HasPairwiseSums k A) :
    OMA.S_erdos_866.HasPairwiseSums k B := by
  obtain ⟨b, hi, hp, hs⟩ := hc
  exact ⟨b, hi, hp, fun i j hij => h (hs i j hij)⟩

lemma u45_restrict {A : Finset ℕ}
    (hc : OMA.S_erdos_866.HasPairwiseSums 5 A) :
    OMA.S_erdos_866.HasPairwiseSums 4 A := by
  obtain ⟨b, hi, hp, hs⟩ := hc
  refine ⟨fun i => b (Fin.castLE (by omega) i), ?_, ?_, ?_⟩
  · intro i j h
    have he := congrArg (fun z : Fin 5 => z.val) (hi h)
    exact Fin.ext he
  · intro i
    exact hp _
  · intro i j hij
    exact hs _ _ hij

lemma u45_difference (Q u B : ℕ) (S T : Finset ℕ)
    (hS : S ⊆ Icc (u + 1) (u + Q))
    (hsize : 4 * T.card + 4 ≤ S.card) (hB : 0 < B)
    (hpow : 4 * Q * B ≤ S.card ^ 2) :
    ∃ d, 0 < d ∧ d ∉ T ∧ B ≤ (S.filter (fun x => x + d ∈ S)).card := by
  classical
  let P := (S ×ˢ S).filter (fun p => p.1 < p.2)
  let V := P.filter (fun p => p.2 - p.1 ∈ T)
  let W := P.filter (fun p => p.2 - p.1 ∉ T)
  have hsplit : V.card + W.card = P.card :=
    card_filter_add_card_filter_not (fun p : ℕ × ℕ => p.2 - p.1 ∈ T)
  have hv : V.card ≤ T.card * S.card := by
    apply (card_le_card_of_injOn (fun p : ℕ × ℕ => (p.2 - p.1, p.1)) ?_ ?_).trans_eq
      (card_product T S)
    · intro p hp
      simp only [V, P, mem_coe, mem_filter, mem_product] at hp ⊢
      exact ⟨hp.2, hp.1.1.1⟩
    · intro p hp q hq he
      simp only [V, P, mem_coe, mem_filter, mem_product] at hp hq
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      apply Prod.ext <;> dsimp at * <;> omega
  have hp : S.card * (S.card - 1) ≤ 2 * P.card + 1 := by
    have he : P.card = S.card * (S.card - 1) / 2 := by
      dsimp [P]
      rw [card_product_filter_lt, Nat.choose_two_right]
    omega
  have hs : 0 < S.card := by omega
  have hcalc : Q * B ≤ W.card := by
    have hsub : S.card - 1 + 1 = S.card := Nat.sub_add_cancel hs
    nlinarith
  have hQ : 0 < Q := by
    obtain ⟨x, hx⟩ := card_pos.mp hs
    have := mem_Icc.mp (hS hx)
    omega
  have hw : W.Nonempty := card_pos.mp (by nlinarith)
  let U := (Icc 1 Q) \ T
  have maps : ∀ p ∈ W, p.2 - p.1 ∈ U := by
    intro p hp
    simp only [W, P, mem_filter, mem_product] at hp
    have h1 := mem_Icc.mp (hS hp.1.1.1)
    have h2 := mem_Icc.mp (hS hp.1.1.2)
    simp only [U, mem_sdiff, mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hp.2⟩
  have hu : U.Nonempty := by
    obtain ⟨p, hp⟩ := hw
    exact ⟨_, maps p hp⟩
  have huc : U.card ≤ Q := by
    have := card_le_card (sdiff_subset : U ⊆ Icc 1 Q)
    simpa using this
  obtain ⟨d, hd, hc⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to maps hu
    ((Nat.mul_le_mul_right B huc).trans hcalc)
  have hd' := mem_sdiff.mp hd
  refine ⟨d, (mem_Icc.mp hd'.1).1, hd'.2, hc.trans ?_⟩
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => p.1)
  · intro p hp
    simp only [mem_coe, mem_filter, W, P, mem_product] at hp ⊢
    refine ⟨hp.1.1.1.1, ?_⟩
    have he : p.1 + d = p.2 := by omega
    rw [he]
    exact hp.1.1.1.2
  · intro p hp q hq he
    simp only [mem_coe, mem_filter, W, P, mem_product] at hp hq
    apply Prod.ext <;> dsimp at * <;> omega

lemma u45_extend (Q u B : ℕ) (D S T : Finset ℕ)
    (hS : S ⊆ Icc (u + 1) (u + Q))
    (hsize : 4 * T.card + 4 ≤ S.card) (hB : 0 < B)
    (hpow : 4 * Q * B ≤ S.card ^ 2)
    (hinv : ∀ x ∈ S, x ∈ D ∧ (∀ d ∈ T, x + d ∈ D) ∧
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → x + a + b ∈ D)) :
    ∃ S' T' : Finset ℕ, S' ⊆ Icc (u + 1) (u + Q) ∧
      T'.card = T.card + 1 ∧ B ≤ S'.card ∧
      (∀ x ∈ S', x ∈ D ∧ (∀ d ∈ T', x + d ∈ D) ∧
        (∀ a ∈ T', ∀ b ∈ T', a ≠ b → x + a + b ∈ D)) := by
  classical
  obtain ⟨d, hd, hdt, hc⟩ := u45_difference Q u B S T hS hsize hB hpow
  refine ⟨S.filter (fun x => x + d ∈ S), insert d T,
    (filter_subset _ _).trans hS, card_insert_of_notMem hdt, hc, ?_⟩
  intro x hx
  obtain ⟨hx, hxd⟩ := mem_filter.mp hx
  obtain ⟨hxD, hsingle, hpair⟩ := hinv x hx
  obtain ⟨hxdD, hsingle', hpair'⟩ := hinv (x + d) hxd
  refine ⟨hxD, ?_, ?_⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hxdD
    · exact hsingle a ha
  · intro a ha b hb hab
    by_cases had : a = d
    · subst a
      have hbT : b ∈ T := (mem_insert.mp hb).resolve_left (Ne.symm hab)
      exact hsingle' b hbT
    · have haT : a ∈ T := (mem_insert.mp ha).resolve_left had
      by_cases hbd : b = d
      · subst b
        simpa only [Nat.add_right_comm] using hsingle' a haT
      · exact hpair a haT b ((mem_insert.mp hb).resolve_left hbd) hab

lemma u45_cube (Q u : ℕ) (hQ : Q = 2 ^ 260) (D : Finset ℕ)
    (hD : D ⊆ Icc (u + 1) (u + Q)) (hc : 2 ^ 254 ≤ D.card) :
    OMA.S_erdos_866.HasPairwiseSums 5 (D.image (fun x => 2 * x)) := by
  classical
  have hQnum : Q = 1852673427797059126777135760139006525652319754650249024631321344126610074238976 := by
    rw [hQ, show 260 = 130 + 130 from rfl, pow_add]
    norm_num
  have h0 : ∀ x ∈ D, x ∈ D ∧ (∀ d ∈ (∅ : Finset ℕ), x + d ∈ D) ∧
      (∀ a ∈ (∅ : Finset ℕ), ∀ b ∈ (∅ : Finset ℕ), a ≠ b → x + a + b ∈ D) := by
    simp
  obtain ⟨S1, T1, hs1, ht1, hc1, h1⟩ :=
    u45_extend Q u (2 ^ 246) D D (∅) hD
      (by simp only [card_empty];
          have hb : 4 ≤ (2 : ℕ) ^ 254 := by norm_num
          omega)
      (by positivity)
      (by have hb : 4 * Q * 2 ^ 246 = ((2 : ℕ) ^ 254) ^ 2 := by rw [hQnum]; norm_num
          rw [hb]
          exact Nat.pow_le_pow_left hc 2) h0
  simp only [card_empty] at ht1
  obtain ⟨S2, T2, hs2, ht2, hc2, h2⟩ :=
    u45_extend Q u (2 ^ 230) D S1 (T1) hs1
      (by rw [ht1];
          have hb : 8 ≤ (2 : ℕ) ^ 246 := by norm_num
          omega)
      (by positivity)
      (by have hb : 4 * Q * 2 ^ 230 = ((2 : ℕ) ^ 246) ^ 2 := by rw [hQnum]; norm_num
          rw [hb]
          exact Nat.pow_le_pow_left hc1 2) h1
  obtain ⟨S3, T3, hs3, ht3, hc3, h3⟩ :=
    u45_extend Q u (2 ^ 198) D S2 (T2) hs2
      (by rw [ht2];
          have hb : 12 ≤ (2 : ℕ) ^ 230 := by norm_num
          omega)
      (by positivity)
      (by have hb : 4 * Q * 2 ^ 198 = ((2 : ℕ) ^ 230) ^ 2 := by rw [hQnum]; norm_num
          rw [hb]
          exact Nat.pow_le_pow_left hc2 2) h2
  obtain ⟨S4, T4, hs4, ht4, hc4, h4⟩ :=
    u45_extend Q u (2 ^ 134) D S3 (T3) hs3
      (by rw [ht3];
          have hb : 16 ≤ (2 : ℕ) ^ 198 := by norm_num
          omega)
      (by positivity)
      (by have hb : 4 * Q * 2 ^ 134 = ((2 : ℕ) ^ 198) ^ 2 := by rw [hQnum]; norm_num
          rw [hb]
          exact Nat.pow_le_pow_left hc3 2) h3
  obtain ⟨S5, T5, hs5, ht5, hc5, h5⟩ :=
    u45_extend Q u (2 ^ 6) D S4 (T4) hs4
      (by rw [ht4];
          have hb : 20 ≤ (2 : ℕ) ^ 134 := by norm_num
          omega)
      (by positivity)
      (by have hb : 4 * Q * 2 ^ 6 = ((2 : ℕ) ^ 134) ^ 2 := by rw [hQnum]; norm_num
          rw [hb]
          exact Nat.pow_le_pow_left hc4 2) h4
  have ht : T5.card = 5 := by omega
  obtain ⟨c, hcS⟩ := card_pos.mp (show 0 < S5.card by
    have : 0 < (2 : ℕ) ^ 6 := by positivity
    omega)
  have hcpos := (mem_Icc.mp (hs5 hcS)).1
  let d := T5.orderEmbOfFin ht
  have hd (i : Fin 5) : d i ∈ T5 := T5.orderEmbOfFin_mem ht i
  refine ⟨fun i => c + 2 * d i, ?_, ?_, ?_⟩
  · intro i j he
    apply d.injective
    dsimp at he
    omega
  · intro i
    dsimp
    omega
  · intro i j hij
    have hne : d i ≠ d j := fun he => (ne_of_lt hij) (d.injective he)
    have hm := (h5 c hcS).2.2 (d i) (hd i) (d j) (hd j) hne
    apply mem_image.mpr
    refine ⟨c + d i + d j, hm, ?_⟩
    dsimp
    ring

lemma u45_sparse (Q : ℕ) (hQ : Q = 2 ^ 260) (E : Finset ℕ)
    (hn : ¬ OMA.S_erdos_866.HasPairwiseSums 5 (E.image (fun x => 2 * x))) :
    ∀ t u : ℕ, 64 * (E ∩ Icc (u + 1) (u + t)).card ≤ t + 64 * Q := by
  classical
  have hQpos : 0 < Q := by rw [hQ]; positivity
  have hQB : 64 * (2 : ℕ) ^ 254 = Q := by
    rw [hQ, show 260 = 254 + 6 from rfl, pow_add]
    ring
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro u
    by_cases ht : t < Q
    · have hc := card_le_card (inter_subset_right : E ∩ Icc (u + 1) (u + t) ⊆ Icc (u + 1) (u + t))
      have he : (Icc (u + 1) (u + t)).card = t := by rw [Nat.card_Icc]; omega
      rw [he] at hc
      omega
    · have hb : 64 * (E ∩ Icc (u + 1) (u + Q)).card ≤ Q := by
        have hc : (E ∩ Icc (u + 1) (u + Q)).card < 2 ^ 254 := by
          by_contra hh
          apply hn
          apply u45_mono (image_subset_image inter_subset_left)
          exact u45_cube Q u hQ _ inter_subset_right (by omega)
        omega
      have hi := ih (t - Q) (by omega) (u + Q)
      have he : E ∩ Icc (u + 1) (u + t) =
          (E ∩ Icc (u + 1) (u + Q)) ∪
          (E ∩ Icc (u + Q + 1) (u + Q + (t - Q))) := by
        ext x
        simp only [mem_inter, mem_union, mem_Icc]
        by_cases hx : x ∈ E <;> simp only [hx, true_and, false_and, false_or]
        have hqt : Q ≤ t := Nat.le_of_not_gt ht
        have heqt : Q + (t - Q) = t := Nat.add_sub_of_le hqt
        omega
      rw [he]
      have hc := card_union_le (E ∩ Icc (u + 1) (u + Q))
        (E ∩ Icc (u + Q + 1) (u + Q + (t - Q)))
      omega

lemma u45_top (Q : ℕ) (E : Finset ℕ) (hQ : 1 ≤ Q)
    (hp : ∀ x ∈ E, 1 ≤ x) (hc : 4 * Q < E.card)
    (hsp : ∀ t u : ℕ, 64 * (E ∩ Icc (u + 1) (u + t)).card ≤ t + 64 * Q) :
    ∃ L ∈ E, 16 * E.card < L ∧
      E.card < 2 * (E ∩ Icc 1 (L - 16 * E.card)).card := by
  classical
  have hne : E.Nonempty := card_pos.mp (by omega)
  let L := E.max' hne
  have hL : L ∈ E := E.max'_mem hne
  have hmax : ∀ x ∈ E, x ≤ L := fun x hx => E.le_max' x hx
  have he : E ∩ Icc 1 L = E := by
    apply inter_eq_left.mpr
    intro x hx
    exact mem_Icc.mpr ⟨hp x hx, hmax x hx⟩
  have hall := hsp L 0
  simp only [zero_add, he] at hall
  have hmargin : 16 * E.card < L := by omega
  let F := E ∩ Icc 1 (L - 16 * E.card)
  have htail : E \ F ⊆ E ∩ Icc (L - 16 * E.card + 1)
      (L - 16 * E.card + 16 * E.card) := by
    intro x hx
    simp only [mem_sdiff, F, mem_inter, mem_Icc] at hx ⊢
    have hxp := hp x hx.1
    have hxm := hmax x hx.1
    have hxn : ¬ x ≤ L - 16 * E.card := by
      intro hh
      exact hx.2 ⟨hx.1, hxp, hh⟩
    exact ⟨hx.1, by omega, by omega⟩
  have ht := hsp (16 * E.card) (L - 16 * E.card)
  have htc := card_le_card htail
  have hsplit : (E \ F).card + F.card = E.card :=
    card_sdiff_add_card_eq_card inter_subset_left
  refine ⟨L, hL, hmargin, ?_⟩
  change E.card < 2 * F.card
  omega

lemma u45_parity (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 (2 * N)) :
    A.card + (((range N).image (fun i => 2 * i + 1)) \ A).card =
      N + ((Icc 1 N).filter (fun e => 2 * e ∈ A)).card := by
  classical
  let O := (range N).image (fun i => 2 * i + 1)
  let E := (Icc 1 N).filter (fun e => 2 * e ∈ A)
  have he : A = (O ∩ A) ∪ E.image (fun e => 2 * e) := by
    ext x
    constructor
    · intro hx
      have hb := mem_Icc.mp (hA hx)
      by_cases hodd : x % 2 = 1
      · exact mem_union_left _ (mem_inter.mpr ⟨
          (OMA.R_erdos_866_R1.odd_image N x).mpr ⟨hb.1, hb.2, hodd⟩, hx⟩)
      · apply mem_union_right
        apply mem_image.mpr
        refine ⟨x / 2, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
        · convert hx using 1; omega
        · omega
    · intro hx
      rcases mem_union.mp hx with hx | hx
      · exact (mem_inter.mp hx).2
      · obtain ⟨e, he, rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp he).2
  have hdis : Disjoint (O ∩ A) (E.image (fun e => 2 * e)) := by
    apply disjoint_left.mpr
    intro x hx hx'
    have ho := (OMA.R_erdos_866_R1.odd_image N x).mp (mem_inter.mp hx).1
    obtain ⟨e, he, hxe⟩ := mem_image.mp hx'
    omega
  have hec : (E.image (fun e => 2 * e)).card = E.card :=
    card_image_of_injective _ (by intro a b h; dsimp at h; omega)
  have hc : A.card = (O ∩ A).card + E.card := by
    conv_lhs => rw [he]
    rw [card_union_of_disjoint hdis, hec]
  have ho : O.card = N := OMA.R_erdos_866_R1.odd_card N
  have hs := card_sdiff_add_card_inter O A
  change A.card + (O \ A).card = N + E.card
  omega


lemma u45_append (r : ℕ) (A : Finset ℕ) (x : Fin r → ℕ)
    (hi : Function.Injective x) (hp : ∀ i, 0 < x i)
    (hs : ∀ i j, i ≠ j → x i + x j ∈ A)
    (y z : ℕ) (hy : 0 < y) (hz : 0 < z) (hyz : y ≠ z)
    (hcross : ∀ i, x i ≠ y ∧ x i ≠ z ∧ x i + y ∈ A ∧ x i + z ∈ A)
    (hsum : y + z ∈ A) : OMA.S_erdos_866.HasPairwiseSums (r + 2) A := by
  refine ⟨Fin.append x ![y, z], ?_, ?_, ?_⟩
  · intro i j he
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left] at he
        exact congrArg (Fin.castAdd 2) (hi he)
      | right j =>
        fin_cases j <;> simp at he
        · exact ((hcross i).1 he).elim
        · exact ((hcross i).2.1 he).elim
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        fin_cases i <;> simp at he
        · exact ((hcross j).1 he.symm).elim
        · exact ((hcross j).2.1 he.symm).elim
      | right j =>
        fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    induction i using Fin.addCases with
    | left i => simpa using hp i
    | right i => fin_cases i <;> simpa
  · intro i j hij
    have hne := ne_of_lt hij
    clear hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left]
        exact hs i j (fun he => hne (congrArg (Fin.castAdd 2) he))
      | right j =>
        fin_cases j
        · simpa using (hcross i).2.2.1
        · simpa using (hcross i).2.2.2
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        fin_cases i
        · simpa [Nat.add_comm] using (hcross j).2.2.1
        · simpa [Nat.add_comm] using (hcross j).2.2.2
      | right j =>
        fin_cases i <;> fin_cases j <;> simp_all [Nat.add_comm]

lemma u45_complete (N L h r p : ℕ) (A : Finset ℕ)
    (hL : L ≤ N) (hcenter : 2 * L ∈ A) (hh : 0 < h)
    (hm : (((range N).image (fun i => 2 * i + 1)) \ A).card ≤ h)
    (hmargin : 16 * h < L) (hr : r ≤ 3) (hpp : p < 2)
    (x : Fin r → ℕ) (hi : Function.Injective x)
    (hp : ∀ i, 0 < x i) (hb : ∀ i, x i ≤ L - 16 * h)
    (hpar : ∀ i, x i % 2 = p) (hs : ∀ i j, i ≠ j → x i + x j ∈ A) :
    OMA.S_erdos_866.HasPairwiseSums (r + 2) A := by
  classical
  let M := ((range N).image (fun i => 2 * i + 1)) \ A
  let e := if (L + 1) % 2 = p then 2 else 1
  have he : 1 ≤ e ∧ e ≤ 2 ∧ (L + e) % 2 ≠ p := by
    dsimp [e]
    split_ifs <;> omega
  let P := (range (8 * h)).image (fun j => 2 * j + e)
  have hPc : P.card = 8 * h := by
    rw [card_image_of_injective _ (by intro a b heq; dsimp at heq; omega), card_range]
  have hP (d : ℕ) (hd : d ∈ P) : 1 ≤ d ∧ d ≤ 16 * h ∧ (L + d) % 2 ≠ p := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hd
    have hj' := mem_range.mp hj
    omega
  let f : (Fin r × Fin 2) → ℕ → ℕ := fun v d =>
    if v.2 = 0 then x v.1 + (L - d) else x v.1 + (L + d)
  have hfb (v : Fin r × Fin 2) (d : ℕ) (hd : d ∈ P) :
      1 ≤ f v d ∧ f v d ≤ 2 * N ∧ f v d % 2 = 1 := by
    have hd' := hP d hd
    have hxp := hp v.1
    have hxb := hb v.1
    have hxp' := hpar v.1
    dsimp [f]
    split_ifs <;> omega
  have hfi (v : Fin r × Fin 2) : Set.InjOn (f v) ↑P := by
    intro d hd d' hd' heq
    have hd1 := hP d hd
    have hd2 := hP d' hd'
    dsimp [f] at heq
    split_ifs at heq <;> omega
  let Bad := (univ : Finset (Fin r × Fin 2)).biUnion
    (fun v => P.filter (fun d => f v d ∉ A))
  have hbad : Bad.card ≤ 2 * r * h := by
    calc
      Bad.card ≤ ∑ v : Fin r × Fin 2, (P.filter (fun d => f v d ∉ A)).card := card_biUnion_le
      _ ≤ ∑ _v : Fin r × Fin 2, M.card := by
        apply sum_le_sum
        intro v hv
        apply card_le_card_of_injOn (f v)
        · intro d hd
          obtain ⟨hd, hdn⟩ := mem_filter.mp hd
          exact mem_sdiff.mpr ⟨(OMA.R_erdos_866_R1.odd_image N _).mpr (hfb v d hd), hdn⟩
        · exact (hfi v).mono (filter_subset _ _)
      _ = 2 * r * M.card := by
        simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
        ring
      _ ≤ 2 * r * h := Nat.mul_le_mul_left _ hm
  obtain ⟨d, hdP, hdB⟩ : ∃ d ∈ P, d ∉ Bad := by
    by_contra hn
    push Not at hn
    have hc := card_le_card hn
    have hh' : 2 * r * h ≤ 6 * h := Nat.mul_le_mul_right h (by omega)
    omega
  have hd := hP d hdP
  have hgood (i : Fin r) : x i + (L - d) ∈ A ∧ x i + (L + d) ∈ A := by
    constructor
    · by_contra hn
      apply hdB
      exact mem_biUnion.mpr ⟨(i, 0), mem_univ _, mem_filter.mpr ⟨hdP, by simpa [f] using hn⟩⟩
    · by_contra hn
      apply hdB
      exact mem_biUnion.mpr ⟨(i, 1), mem_univ _, mem_filter.mpr ⟨hdP, by simpa [f] using hn⟩⟩
  apply u45_append r A x hi hp hs (L - d) (L + d) (by omega) (by omega) (by omega)
  · intro i
    have hpi := hpar i
    exact ⟨by omega, by omega, (hgood i).1, (hgood i).2⟩
  · convert hcenter using 1; omega

lemma u45_threshold4 (Q : ℕ) (hQ : Q = 2 ^ 260) (N : ℕ) :
    OMA.S_erdos_866.IsThreshold 4 N (4 * Q + 1) := by
  classical
  intro A hA hc
  by_contra hn
  let E := (Icc 1 N).filter (fun e => 2 * e ∈ A)
  have hE (e : ℕ) (he : e ∈ E) : 1 ≤ e ∧ e ≤ N ∧ 2 * e ∈ A := by
    obtain ⟨he, heA⟩ := mem_filter.mp he
    exact ⟨(mem_Icc.mp he).1, (mem_Icc.mp he).2, heA⟩
  have hpar := u45_parity N A hA
  change A.card + (((range N).image (fun i => 2 * i + 1)) \ A).card = N + E.card at hpar
  have hlarge : 4 * Q < E.card := by omega
  have hm : (((range N).image (fun i => 2 * i + 1)) \ A).card ≤ E.card := by omega
  have hdouble : E.image (fun e => 2 * e) ⊆ A := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    exact (hE e he).2.2
  have hfree : ¬ OMA.S_erdos_866.HasPairwiseSums 5 (E.image (fun e => 2 * e)) :=
    fun hh => hn (u45_restrict (u45_mono hdouble hh))
  have hQ1 : 1 ≤ Q := by
    have hh : 0 < Q := by rw [hQ]; positivity
    omega
  obtain ⟨L, hLE, hmargin, hF⟩ := u45_top Q E hQ1
    (fun e he => (hE e he).1) hlarge (u45_sparse Q hQ E hfree)
  let T := L - 16 * E.card
  let F := E ∩ Icc 1 T
  have hFc : 3 ≤ F.card := by change E.card < 2 * F.card at hF; omega
  obtain ⟨e, heF, he2, heT⟩ : ∃ e ∈ F, 2 ≤ e ∧ e + 1 ≤ T := by
    by_contra hh
    have hsub : F ⊆ {1, T} := by
      intro e he
      have hb := mem_Icc.mp (mem_inter.mp he).2
      have hn' : ¬ (2 ≤ e ∧ e + 1 ≤ T) := by
        intro ha
        exact hh ⟨e, he, ha⟩
      simp only [mem_insert, mem_singleton]
      omega
    have hb := (card_le_card hsub).trans (card_le_two : ({1, T} : Finset ℕ).card ≤ 2)
    omega
  have heA := (hE e (mem_inter.mp heF).1).2.2
  have hLb := hE L hLE
  apply hn
  apply u45_complete N L E.card 2 ((e - 1) % 2) A hLb.2.1 hLb.2.2
    (by omega) hm hmargin (by omega) (Nat.mod_lt _ (by omega)) ![e - 1, e + 1]
  · intro i j heq
    fin_cases i <;> fin_cases j <;> simp at heq ⊢
    all_goals omega
  · intro i
    fin_cases i <;> simp
    all_goals omega
  · intro i
    change (![e - 1, e + 1] : Fin 2 → ℕ) i ≤ T
    fin_cases i <;> simp
    all_goals omega
  · intro i
    fin_cases i <;> simp
    all_goals omega
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · convert heA using 1; simp; omega
    · convert heA using 1; simp; omega
    · exact (hij rfl).elim

theorem stepProof : OMA.R_erdos_866_R1.H1 := by
  refine ⟨4 * 2 ^ 260 + 1, fun N => ?_⟩
  exact Nat.sInf_le (u45_threshold4 (2 ^ 260) rfl N)

end OMA.E866S1

/-! ## Step H2 -/

namespace OMA.E866S2
open Finset

lemma u45_mono {k : ℕ} {A B : Finset ℕ} (h : A ⊆ B)
    (hc : OMA.S_erdos_866.HasPairwiseSums k A) :
    OMA.S_erdos_866.HasPairwiseSums k B := by
  obtain ⟨b, hi, hp, hs⟩ := hc
  exact ⟨b, hi, hp, fun i j hij => h (hs i j hij)⟩

lemma u45_restrict {A : Finset ℕ}
    (hc : OMA.S_erdos_866.HasPairwiseSums 5 A) :
    OMA.S_erdos_866.HasPairwiseSums 4 A := by
  obtain ⟨b, hi, hp, hs⟩ := hc
  refine ⟨fun i => b (Fin.castLE (by omega) i), ?_, ?_, ?_⟩
  · intro i j h
    have he := congrArg (fun z : Fin 5 => z.val) (hi h)
    exact Fin.ext he
  · intro i
    exact hp _
  · intro i j hij
    exact hs _ _ hij

lemma u45_difference (Q u B : ℕ) (S T : Finset ℕ)
    (hS : S ⊆ Icc (u + 1) (u + Q))
    (hsize : 4 * T.card + 4 ≤ S.card) (hB : 0 < B)
    (hpow : 4 * Q * B ≤ S.card ^ 2) :
    ∃ d, 0 < d ∧ d ∉ T ∧ B ≤ (S.filter (fun x => x + d ∈ S)).card := by
  classical
  let P := (S ×ˢ S).filter (fun p => p.1 < p.2)
  let V := P.filter (fun p => p.2 - p.1 ∈ T)
  let W := P.filter (fun p => p.2 - p.1 ∉ T)
  have hsplit : V.card + W.card = P.card :=
    card_filter_add_card_filter_not (fun p : ℕ × ℕ => p.2 - p.1 ∈ T)
  have hv : V.card ≤ T.card * S.card := by
    apply (card_le_card_of_injOn (fun p : ℕ × ℕ => (p.2 - p.1, p.1)) ?_ ?_).trans_eq
      (card_product T S)
    · intro p hp
      simp only [V, P, mem_coe, mem_filter, mem_product] at hp ⊢
      exact ⟨hp.2, hp.1.1.1⟩
    · intro p hp q hq he
      simp only [V, P, mem_coe, mem_filter, mem_product] at hp hq
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      apply Prod.ext <;> dsimp at * <;> omega
  have hp : S.card * (S.card - 1) ≤ 2 * P.card + 1 := by
    have he : P.card = S.card * (S.card - 1) / 2 := by
      dsimp [P]
      rw [card_product_filter_lt, Nat.choose_two_right]
    omega
  have hs : 0 < S.card := by omega
  have hcalc : Q * B ≤ W.card := by
    have hsub : S.card - 1 + 1 = S.card := Nat.sub_add_cancel hs
    nlinarith
  have hQ : 0 < Q := by
    obtain ⟨x, hx⟩ := card_pos.mp hs
    have := mem_Icc.mp (hS hx)
    omega
  have hw : W.Nonempty := card_pos.mp (by nlinarith)
  let U := (Icc 1 Q) \ T
  have maps : ∀ p ∈ W, p.2 - p.1 ∈ U := by
    intro p hp
    simp only [W, P, mem_filter, mem_product] at hp
    have h1 := mem_Icc.mp (hS hp.1.1.1)
    have h2 := mem_Icc.mp (hS hp.1.1.2)
    simp only [U, mem_sdiff, mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hp.2⟩
  have hu : U.Nonempty := by
    obtain ⟨p, hp⟩ := hw
    exact ⟨_, maps p hp⟩
  have huc : U.card ≤ Q := by
    have := card_le_card (sdiff_subset : U ⊆ Icc 1 Q)
    simpa using this
  obtain ⟨d, hd, hc⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to maps hu
    ((Nat.mul_le_mul_right B huc).trans hcalc)
  have hd' := mem_sdiff.mp hd
  refine ⟨d, (mem_Icc.mp hd'.1).1, hd'.2, hc.trans ?_⟩
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => p.1)
  · intro p hp
    simp only [mem_coe, mem_filter, W, P, mem_product] at hp ⊢
    refine ⟨hp.1.1.1.1, ?_⟩
    have he : p.1 + d = p.2 := by omega
    rw [he]
    exact hp.1.1.1.2
  · intro p hp q hq he
    simp only [mem_coe, mem_filter, W, P, mem_product] at hp hq
    apply Prod.ext <;> dsimp at * <;> omega

lemma u45_extend (Q u B : ℕ) (D S T : Finset ℕ)
    (hS : S ⊆ Icc (u + 1) (u + Q))
    (hsize : 4 * T.card + 4 ≤ S.card) (hB : 0 < B)
    (hpow : 4 * Q * B ≤ S.card ^ 2)
    (hinv : ∀ x ∈ S, x ∈ D ∧ (∀ d ∈ T, x + d ∈ D) ∧
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → x + a + b ∈ D)) :
    ∃ S' T' : Finset ℕ, S' ⊆ Icc (u + 1) (u + Q) ∧
      T'.card = T.card + 1 ∧ B ≤ S'.card ∧
      (∀ x ∈ S', x ∈ D ∧ (∀ d ∈ T', x + d ∈ D) ∧
        (∀ a ∈ T', ∀ b ∈ T', a ≠ b → x + a + b ∈ D)) := by
  classical
  obtain ⟨d, hd, hdt, hc⟩ := u45_difference Q u B S T hS hsize hB hpow
  refine ⟨S.filter (fun x => x + d ∈ S), insert d T,
    (filter_subset _ _).trans hS, card_insert_of_notMem hdt, hc, ?_⟩
  intro x hx
  obtain ⟨hx, hxd⟩ := mem_filter.mp hx
  obtain ⟨hxD, hsingle, hpair⟩ := hinv x hx
  obtain ⟨hxdD, hsingle', hpair'⟩ := hinv (x + d) hxd
  refine ⟨hxD, ?_, ?_⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hxdD
    · exact hsingle a ha
  · intro a ha b hb hab
    by_cases had : a = d
    · subst a
      have hbT : b ∈ T := (mem_insert.mp hb).resolve_left (Ne.symm hab)
      exact hsingle' b hbT
    · have haT : a ∈ T := (mem_insert.mp ha).resolve_left had
      by_cases hbd : b = d
      · subst b
        simpa only [Nat.add_right_comm] using hsingle' a haT
      · exact hpair a haT b ((mem_insert.mp hb).resolve_left hbd) hab

lemma u45_cube (Q u : ℕ) (hQ : Q = 2 ^ 260) (D : Finset ℕ)
    (hD : D ⊆ Icc (u + 1) (u + Q)) (hc : 2 ^ 254 ≤ D.card) :
    OMA.S_erdos_866.HasPairwiseSums 5 (D.image (fun x => 2 * x)) := by
  classical
  have hQnum : Q = 1852673427797059126777135760139006525652319754650249024631321344126610074238976 := by
    rw [hQ, show 260 = 130 + 130 from rfl, pow_add]
    norm_num
  have h0 : ∀ x ∈ D, x ∈ D ∧ (∀ d ∈ (∅ : Finset ℕ), x + d ∈ D) ∧
      (∀ a ∈ (∅ : Finset ℕ), ∀ b ∈ (∅ : Finset ℕ), a ≠ b → x + a + b ∈ D) := by
    simp
  obtain ⟨S1, T1, hs1, ht1, hc1, h1⟩ :=
    u45_extend Q u (2 ^ 246) D D (∅) hD
      (by simp only [card_empty];
          have hb : 4 ≤ (2 : ℕ) ^ 254 := by norm_num
          omega)
      (by positivity)
      (by have hb : 4 * Q * 2 ^ 246 = ((2 : ℕ) ^ 254) ^ 2 := by rw [hQnum]; norm_num
          rw [hb]
          exact Nat.pow_le_pow_left hc 2) h0
  simp only [card_empty] at ht1
  obtain ⟨S2, T2, hs2, ht2, hc2, h2⟩ :=
    u45_extend Q u (2 ^ 230) D S1 (T1) hs1
      (by rw [ht1];
          have hb : 8 ≤ (2 : ℕ) ^ 246 := by norm_num
          omega)
      (by positivity)
      (by have hb : 4 * Q * 2 ^ 230 = ((2 : ℕ) ^ 246) ^ 2 := by rw [hQnum]; norm_num
          rw [hb]
          exact Nat.pow_le_pow_left hc1 2) h1
  obtain ⟨S3, T3, hs3, ht3, hc3, h3⟩ :=
    u45_extend Q u (2 ^ 198) D S2 (T2) hs2
      (by rw [ht2];
          have hb : 12 ≤ (2 : ℕ) ^ 230 := by norm_num
          omega)
      (by positivity)
      (by have hb : 4 * Q * 2 ^ 198 = ((2 : ℕ) ^ 230) ^ 2 := by rw [hQnum]; norm_num
          rw [hb]
          exact Nat.pow_le_pow_left hc2 2) h2
  obtain ⟨S4, T4, hs4, ht4, hc4, h4⟩ :=
    u45_extend Q u (2 ^ 134) D S3 (T3) hs3
      (by rw [ht3];
          have hb : 16 ≤ (2 : ℕ) ^ 198 := by norm_num
          omega)
      (by positivity)
      (by have hb : 4 * Q * 2 ^ 134 = ((2 : ℕ) ^ 198) ^ 2 := by rw [hQnum]; norm_num
          rw [hb]
          exact Nat.pow_le_pow_left hc3 2) h3
  obtain ⟨S5, T5, hs5, ht5, hc5, h5⟩ :=
    u45_extend Q u (2 ^ 6) D S4 (T4) hs4
      (by rw [ht4];
          have hb : 20 ≤ (2 : ℕ) ^ 134 := by norm_num
          omega)
      (by positivity)
      (by have hb : 4 * Q * 2 ^ 6 = ((2 : ℕ) ^ 134) ^ 2 := by rw [hQnum]; norm_num
          rw [hb]
          exact Nat.pow_le_pow_left hc4 2) h4
  have ht : T5.card = 5 := by omega
  obtain ⟨c, hcS⟩ := card_pos.mp (show 0 < S5.card by
    have : 0 < (2 : ℕ) ^ 6 := by positivity
    omega)
  have hcpos := (mem_Icc.mp (hs5 hcS)).1
  let d := T5.orderEmbOfFin ht
  have hd (i : Fin 5) : d i ∈ T5 := T5.orderEmbOfFin_mem ht i
  refine ⟨fun i => c + 2 * d i, ?_, ?_, ?_⟩
  · intro i j he
    apply d.injective
    dsimp at he
    omega
  · intro i
    dsimp
    omega
  · intro i j hij
    have hne : d i ≠ d j := fun he => (ne_of_lt hij) (d.injective he)
    have hm := (h5 c hcS).2.2 (d i) (hd i) (d j) (hd j) hne
    apply mem_image.mpr
    refine ⟨c + d i + d j, hm, ?_⟩
    dsimp
    ring

lemma u45_sparse (Q : ℕ) (hQ : Q = 2 ^ 260) (E : Finset ℕ)
    (hn : ¬ OMA.S_erdos_866.HasPairwiseSums 5 (E.image (fun x => 2 * x))) :
    ∀ t u : ℕ, 64 * (E ∩ Icc (u + 1) (u + t)).card ≤ t + 64 * Q := by
  classical
  have hQpos : 0 < Q := by rw [hQ]; positivity
  have hQB : 64 * (2 : ℕ) ^ 254 = Q := by
    rw [hQ, show 260 = 254 + 6 from rfl, pow_add]
    ring
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro u
    by_cases ht : t < Q
    · have hc := card_le_card (inter_subset_right : E ∩ Icc (u + 1) (u + t) ⊆ Icc (u + 1) (u + t))
      have he : (Icc (u + 1) (u + t)).card = t := by rw [Nat.card_Icc]; omega
      rw [he] at hc
      omega
    · have hb : 64 * (E ∩ Icc (u + 1) (u + Q)).card ≤ Q := by
        have hc : (E ∩ Icc (u + 1) (u + Q)).card < 2 ^ 254 := by
          by_contra hh
          apply hn
          apply u45_mono (image_subset_image inter_subset_left)
          exact u45_cube Q u hQ _ inter_subset_right (by omega)
        omega
      have hi := ih (t - Q) (by omega) (u + Q)
      have he : E ∩ Icc (u + 1) (u + t) =
          (E ∩ Icc (u + 1) (u + Q)) ∪
          (E ∩ Icc (u + Q + 1) (u + Q + (t - Q))) := by
        ext x
        simp only [mem_inter, mem_union, mem_Icc]
        by_cases hx : x ∈ E <;> simp only [hx, true_and, false_and, false_or]
        have hqt : Q ≤ t := Nat.le_of_not_gt ht
        have heqt : Q + (t - Q) = t := Nat.add_sub_of_le hqt
        omega
      rw [he]
      have hc := card_union_le (E ∩ Icc (u + 1) (u + Q))
        (E ∩ Icc (u + Q + 1) (u + Q + (t - Q)))
      omega

lemma u45_top (Q : ℕ) (E : Finset ℕ) (hQ : 1 ≤ Q)
    (hp : ∀ x ∈ E, 1 ≤ x) (hc : 4 * Q < E.card)
    (hsp : ∀ t u : ℕ, 64 * (E ∩ Icc (u + 1) (u + t)).card ≤ t + 64 * Q) :
    ∃ L ∈ E, 16 * E.card < L ∧
      E.card < 2 * (E ∩ Icc 1 (L - 16 * E.card)).card := by
  classical
  have hne : E.Nonempty := card_pos.mp (by omega)
  let L := E.max' hne
  have hL : L ∈ E := E.max'_mem hne
  have hmax : ∀ x ∈ E, x ≤ L := fun x hx => E.le_max' x hx
  have he : E ∩ Icc 1 L = E := by
    apply inter_eq_left.mpr
    intro x hx
    exact mem_Icc.mpr ⟨hp x hx, hmax x hx⟩
  have hall := hsp L 0
  simp only [zero_add, he] at hall
  have hmargin : 16 * E.card < L := by omega
  let F := E ∩ Icc 1 (L - 16 * E.card)
  have htail : E \ F ⊆ E ∩ Icc (L - 16 * E.card + 1)
      (L - 16 * E.card + 16 * E.card) := by
    intro x hx
    simp only [mem_sdiff, F, mem_inter, mem_Icc] at hx ⊢
    have hxp := hp x hx.1
    have hxm := hmax x hx.1
    have hxn : ¬ x ≤ L - 16 * E.card := by
      intro hh
      exact hx.2 ⟨hx.1, hxp, hh⟩
    exact ⟨hx.1, by omega, by omega⟩
  have ht := hsp (16 * E.card) (L - 16 * E.card)
  have htc := card_le_card htail
  have hsplit : (E \ F).card + F.card = E.card :=
    card_sdiff_add_card_eq_card inter_subset_left
  refine ⟨L, hL, hmargin, ?_⟩
  change E.card < 2 * F.card
  omega

lemma u45_parity (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 (2 * N)) :
    A.card + (((range N).image (fun i => 2 * i + 1)) \ A).card =
      N + ((Icc 1 N).filter (fun e => 2 * e ∈ A)).card := by
  classical
  let O := (range N).image (fun i => 2 * i + 1)
  let E := (Icc 1 N).filter (fun e => 2 * e ∈ A)
  have he : A = (O ∩ A) ∪ E.image (fun e => 2 * e) := by
    ext x
    constructor
    · intro hx
      have hb := mem_Icc.mp (hA hx)
      by_cases hodd : x % 2 = 1
      · exact mem_union_left _ (mem_inter.mpr ⟨
          (OMA.R_erdos_866_R1.odd_image N x).mpr ⟨hb.1, hb.2, hodd⟩, hx⟩)
      · apply mem_union_right
        apply mem_image.mpr
        refine ⟨x / 2, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
        · convert hx using 1; omega
        · omega
    · intro hx
      rcases mem_union.mp hx with hx | hx
      · exact (mem_inter.mp hx).2
      · obtain ⟨e, he, rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp he).2
  have hdis : Disjoint (O ∩ A) (E.image (fun e => 2 * e)) := by
    apply disjoint_left.mpr
    intro x hx hx'
    have ho := (OMA.R_erdos_866_R1.odd_image N x).mp (mem_inter.mp hx).1
    obtain ⟨e, he, hxe⟩ := mem_image.mp hx'
    omega
  have hec : (E.image (fun e => 2 * e)).card = E.card :=
    card_image_of_injective _ (by intro a b h; dsimp at h; omega)
  have hc : A.card = (O ∩ A).card + E.card := by
    conv_lhs => rw [he]
    rw [card_union_of_disjoint hdis, hec]
  have ho : O.card = N := OMA.R_erdos_866_R1.odd_card N
  have hs := card_sdiff_add_card_inter O A
  change A.card + (O \ A).card = N + E.card
  omega


lemma u45_append (r : ℕ) (A : Finset ℕ) (x : Fin r → ℕ)
    (hi : Function.Injective x) (hp : ∀ i, 0 < x i)
    (hs : ∀ i j, i ≠ j → x i + x j ∈ A)
    (y z : ℕ) (hy : 0 < y) (hz : 0 < z) (hyz : y ≠ z)
    (hcross : ∀ i, x i ≠ y ∧ x i ≠ z ∧ x i + y ∈ A ∧ x i + z ∈ A)
    (hsum : y + z ∈ A) : OMA.S_erdos_866.HasPairwiseSums (r + 2) A := by
  refine ⟨Fin.append x ![y, z], ?_, ?_, ?_⟩
  · intro i j he
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left] at he
        exact congrArg (Fin.castAdd 2) (hi he)
      | right j =>
        fin_cases j <;> simp at he
        · exact ((hcross i).1 he).elim
        · exact ((hcross i).2.1 he).elim
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        fin_cases i <;> simp at he
        · exact ((hcross j).1 he.symm).elim
        · exact ((hcross j).2.1 he.symm).elim
      | right j =>
        fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    induction i using Fin.addCases with
    | left i => simpa using hp i
    | right i => fin_cases i <;> simpa
  · intro i j hij
    have hne := ne_of_lt hij
    clear hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left]
        exact hs i j (fun he => hne (congrArg (Fin.castAdd 2) he))
      | right j =>
        fin_cases j
        · simpa using (hcross i).2.2.1
        · simpa using (hcross i).2.2.2
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        fin_cases i
        · simpa [Nat.add_comm] using (hcross j).2.2.1
        · simpa [Nat.add_comm] using (hcross j).2.2.2
      | right j =>
        fin_cases i <;> fin_cases j <;> simp_all [Nat.add_comm]

lemma u45_complete (N L h r p : ℕ) (A : Finset ℕ)
    (hL : L ≤ N) (hcenter : 2 * L ∈ A) (hh : 0 < h)
    (hm : (((range N).image (fun i => 2 * i + 1)) \ A).card ≤ h)
    (hmargin : 16 * h < L) (hr : r ≤ 3) (hpp : p < 2)
    (x : Fin r → ℕ) (hi : Function.Injective x)
    (hp : ∀ i, 0 < x i) (hb : ∀ i, x i ≤ L - 16 * h)
    (hpar : ∀ i, x i % 2 = p) (hs : ∀ i j, i ≠ j → x i + x j ∈ A) :
    OMA.S_erdos_866.HasPairwiseSums (r + 2) A := by
  classical
  let M := ((range N).image (fun i => 2 * i + 1)) \ A
  let e := if (L + 1) % 2 = p then 2 else 1
  have he : 1 ≤ e ∧ e ≤ 2 ∧ (L + e) % 2 ≠ p := by
    dsimp [e]
    split_ifs <;> omega
  let P := (range (8 * h)).image (fun j => 2 * j + e)
  have hPc : P.card = 8 * h := by
    rw [card_image_of_injective _ (by intro a b heq; dsimp at heq; omega), card_range]
  have hP (d : ℕ) (hd : d ∈ P) : 1 ≤ d ∧ d ≤ 16 * h ∧ (L + d) % 2 ≠ p := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hd
    have hj' := mem_range.mp hj
    omega
  let f : (Fin r × Fin 2) → ℕ → ℕ := fun v d =>
    if v.2 = 0 then x v.1 + (L - d) else x v.1 + (L + d)
  have hfb (v : Fin r × Fin 2) (d : ℕ) (hd : d ∈ P) :
      1 ≤ f v d ∧ f v d ≤ 2 * N ∧ f v d % 2 = 1 := by
    have hd' := hP d hd
    have hxp := hp v.1
    have hxb := hb v.1
    have hxp' := hpar v.1
    dsimp [f]
    split_ifs <;> omega
  have hfi (v : Fin r × Fin 2) : Set.InjOn (f v) ↑P := by
    intro d hd d' hd' heq
    have hd1 := hP d hd
    have hd2 := hP d' hd'
    dsimp [f] at heq
    split_ifs at heq <;> omega
  let Bad := (univ : Finset (Fin r × Fin 2)).biUnion
    (fun v => P.filter (fun d => f v d ∉ A))
  have hbad : Bad.card ≤ 2 * r * h := by
    calc
      Bad.card ≤ ∑ v : Fin r × Fin 2, (P.filter (fun d => f v d ∉ A)).card := card_biUnion_le
      _ ≤ ∑ _v : Fin r × Fin 2, M.card := by
        apply sum_le_sum
        intro v hv
        apply card_le_card_of_injOn (f v)
        · intro d hd
          obtain ⟨hd, hdn⟩ := mem_filter.mp hd
          exact mem_sdiff.mpr ⟨(OMA.R_erdos_866_R1.odd_image N _).mpr (hfb v d hd), hdn⟩
        · exact (hfi v).mono (filter_subset _ _)
      _ = 2 * r * M.card := by
        simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
        ring
      _ ≤ 2 * r * h := Nat.mul_le_mul_left _ hm
  obtain ⟨d, hdP, hdB⟩ : ∃ d ∈ P, d ∉ Bad := by
    by_contra hn
    push Not at hn
    have hc := card_le_card hn
    have hh' : 2 * r * h ≤ 6 * h := Nat.mul_le_mul_right h (by omega)
    omega
  have hd := hP d hdP
  have hgood (i : Fin r) : x i + (L - d) ∈ A ∧ x i + (L + d) ∈ A := by
    constructor
    · by_contra hn
      apply hdB
      exact mem_biUnion.mpr ⟨(i, 0), mem_univ _, mem_filter.mpr ⟨hdP, by simpa [f] using hn⟩⟩
    · by_contra hn
      apply hdB
      exact mem_biUnion.mpr ⟨(i, 1), mem_univ _, mem_filter.mpr ⟨hdP, by simpa [f] using hn⟩⟩
  apply u45_append r A x hi hp hs (L - d) (L + d) (by omega) (by omega) (by omega)
  · intro i
    have hpi := hpar i
    exact ⟨by omega, by omega, (hgood i).1, (hgood i).2⟩
  · convert hcenter using 1; omega


lemma u45_ordered_three (S : Finset ℕ) (hc : 2 < S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < b ∧ b < c := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.mp hc
  rcases lt_or_gt_of_ne hab with hab | hab
  · rcases lt_or_gt_of_ne hbc with hbc | hbc
    · exact ⟨a, ha, b, hb, c, hc, hab, hbc⟩
    · rcases lt_or_gt_of_ne hac with hac | hac
      · exact ⟨a, ha, c, hc, b, hb, hac, hbc⟩
      · exact ⟨c, hc, a, ha, b, hb, hac, hab⟩
  · rcases lt_or_gt_of_ne hac with hac | hac
    · exact ⟨b, hb, a, ha, c, hc, hab, hac⟩
    · rcases lt_or_gt_of_ne hbc with hbc | hbc
      · exact ⟨b, hb, c, hc, a, ha, hbc, hac⟩
      · exact ⟨c, hc, b, hb, a, ha, hbc, hab⟩

lemma u45_triangle_count (t : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 t)
    (hn : ¬ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < b ∧ b < c ∧ c < a + b) :
    S.card ≤ 2 * Nat.log 2 t + 2 := by
  classical
  have hh := card_le_mul_card_image_of_maps_to
    (f := fun a : ℕ => Nat.log 2 a) (s := S) (t := range (Nat.log 2 t + 1))
    (fun a ha => ?_) 2 (fun j hj => ?_)
  · simpa only [card_range, Nat.mul_add, Nat.mul_one] using hh
  · apply mem_range.mpr
    have ha' := mem_Icc.mp (hS ha)
    have := Nat.log_mono_right ha'.2 (b := 2)
    omega
  · by_contra hc
    obtain ⟨a, ha, b, hb, c, hc, hab, hbc⟩ := u45_ordered_three
      (S.filter (fun a => Nat.log 2 a = j)) (by omega)
    simp only [mem_filter] at ha hb hc
    have hap := (mem_Icc.mp (hS ha.1)).1
    have hbp := (mem_Icc.mp (hS hb.1)).1
    have hpa := Nat.pow_log_le_self 2 (show a ≠ 0 by omega)
    have hpb := Nat.pow_log_le_self 2 (show b ≠ 0 by omega)
    have hpc := Nat.lt_pow_succ_log_self (by omega : 1 < 2) c
    rw [ha.2] at hpa
    rw [hb.2] at hpb
    rw [hc.2, pow_succ] at hpc
    exact hn ⟨a, ha.1, b, hb.1, c, hc.1, hab, hbc, by omega⟩

lemma u45_triangle_exists (t : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 t)
    (hc : 2 * Nat.log 2 t + 2 < S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < b ∧ b < c ∧ c < a + b := by
  by_contra hn
  have := u45_triangle_count t S hS hn
  omega

lemma u45_balanced (t : ℕ) (F : Finset ℕ) (hF : F ⊆ Icc 1 t)
    (hc : 4 * Nat.log 2 t + 5 < F.card) :
    ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F,
      a < b ∧ b < c ∧ c < a + b ∧ b + c ≤ a + t := by
  classical
  let S := F.erase t
  let U := S.filter (fun x => 2 * x ≤ t)
  let V := S.filter (fun x => ¬ 2 * x ≤ t)
  have hSc : F.card - 1 ≤ S.card := pred_card_le_card_erase
  have hsplit : U.card + V.card = S.card := card_filter_add_card_filter_not _
  have hS (x : ℕ) (hx : x ∈ S) : x ∈ F ∧ 1 ≤ x ∧ x < t := by
    obtain ⟨hne, hx⟩ := mem_erase.mp hx
    have hb := mem_Icc.mp (hF hx)
    exact ⟨hx, hb.1, by omega⟩
  by_cases hU : 2 * Nat.log 2 t + 2 < U.card
  · have hsub : U ⊆ Icc 1 t := (filter_subset _ _).trans (erase_subset _ _ |>.trans hF)
    obtain ⟨a, ha, b, hb, c, hc, hab, hbc, htri⟩ := u45_triangle_exists t U hsub hU
    have ha' := hS a (mem_filter.mp ha).1
    have hb' := hS b (mem_filter.mp hb).1
    have hc' := hS c (mem_filter.mp hc).1
    have hct := (mem_filter.mp hc).2
    exact ⟨a, ha'.1, b, hb'.1, c, hc'.1, hab, hbc, htri, by omega⟩
  · have hV : 2 * Nat.log 2 t + 2 < V.card := by omega
    let R := V.image (fun x => t - x)
    have hRc : R.card = V.card := by
      apply card_image_of_injOn
      intro a ha b hb he
      have ha' := hS a (mem_filter.mp ha).1
      have hb' := hS b (mem_filter.mp hb).1
      dsimp at he
      omega
    have hR : R ⊆ Icc 1 t := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      have hy' := hS y (mem_filter.mp hy).1
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    obtain ⟨a', ha', b', hb', c', hc', hab, hbc, htri⟩ :=
      u45_triangle_exists t R hR (by omega)
    obtain ⟨c, hc, hec⟩ := mem_image.mp ha'
    obtain ⟨b, hb, heb⟩ := mem_image.mp hb'
    obtain ⟨a, ha, hea⟩ := mem_image.mp hc'
    have ha' := hS a (mem_filter.mp ha).1
    have hb' := hS b (mem_filter.mp hb).1
    have hc' := hS c (mem_filter.mp hc).1
    have hat := (mem_filter.mp ha).2
    exact ⟨a, ha'.1, b, hb'.1, c, hc'.1, by omega, by omega, by omega, by omega⟩

lemma u45_three_witnesses (t : ℕ) (F A : Finset ℕ) (hF : F ⊆ Icc 1 t)
    (hc : 4 * Nat.log 2 t + 5 < F.card) (hA : ∀ e ∈ F, 2 * e ∈ A) :
    ∃ x : Fin 3 → ℕ, Function.Injective x ∧ (∀ i, 0 < x i) ∧
      (∀ i, x i ≤ t) ∧ (∀ i, x i % 2 = x 0 % 2) ∧
      (∀ i j, i ≠ j → x i + x j ∈ A) := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hbc, htri, hbal⟩ := u45_balanced t F hF hc
  have hap := (mem_Icc.mp (hF ha)).1
  have h1 : 0 < a + b - c := by omega
  have h2 : a + b - c < a + c - b := by omega
  have h3 : a + c - b < b + c - a := by omega
  have h4 : b + c - a ≤ t := by omega
  have haA := hA a ha
  have hbA := hA b hb
  have hcA := hA c hc
  have hs01 : (a + b - c) + (a + c - b) ∈ A := by
    convert haA using 1; omega
  have hs02 : (a + b - c) + (b + c - a) ∈ A := by
    convert hbA using 1; omega
  have hs12 : (a + c - b) + (b + c - a) ∈ A := by
    convert hcA using 1; omega
  refine ⟨![a + b - c, a + c - b, b + c - a], ?_, ?_, ?_, ?_, ?_⟩
  · intro i j he
    fin_cases i <;> fin_cases j <;> simp at he ⊢
    all_goals omega
  · intro i
    fin_cases i <;> simp
    all_goals omega
  · intro i
    fin_cases i <;> simp
    all_goals omega
  · intro i
    fin_cases i <;> simp
    all_goals omega
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Nat.add_comm]

lemma u45_threshold5 (Q : ℕ) (hQ : Q = 2 ^ 260) (N : ℕ) :
    OMA.S_erdos_866.IsThreshold 5 N (4 * Q + 8 * Nat.log 2 N + 11) := by
  classical
  intro A hA hc
  by_contra hn
  let E := (Icc 1 N).filter (fun e => 2 * e ∈ A)
  have hE (e : ℕ) (he : e ∈ E) : 1 ≤ e ∧ e ≤ N ∧ 2 * e ∈ A := by
    obtain ⟨he, heA⟩ := mem_filter.mp he
    exact ⟨(mem_Icc.mp he).1, (mem_Icc.mp he).2, heA⟩
  have hpar := u45_parity N A hA
  change A.card + (((range N).image (fun i => 2 * i + 1)) \ A).card = N + E.card at hpar
  have hlarge : 4 * Q < E.card := by omega
  have hloglarge : 8 * Nat.log 2 N + 10 < E.card := by omega
  have hm : (((range N).image (fun i => 2 * i + 1)) \ A).card ≤ E.card := by omega
  have hdouble : E.image (fun e => 2 * e) ⊆ A := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    exact (hE e he).2.2
  have hfree : ¬ OMA.S_erdos_866.HasPairwiseSums 5 (E.image (fun e => 2 * e)) :=
    fun hh => hn (u45_mono hdouble hh)
  have hQ1 : 1 ≤ Q := by
    have hh : 0 < Q := by rw [hQ]; positivity
    omega
  obtain ⟨L, hLE, hmargin, hF⟩ := u45_top Q E hQ1
    (fun e he => (hE e he).1) hlarge (u45_sparse Q hQ E hfree)
  let T := L - 16 * E.card
  let F := E ∩ Icc 1 T
  have hLb := hE L hLE
  have hTN : T ≤ N := by dsimp [T]; omega
  have hlog : Nat.log 2 T ≤ Nat.log 2 N := Nat.log_mono_right hTN
  have hFc : 4 * Nat.log 2 T + 5 < F.card := by
    change E.card < 2 * F.card at hF
    omega
  obtain ⟨x, hi, hp, hb, hxp, hs⟩ := u45_three_witnesses T F A inter_subset_right hFc
    (fun e he => (hE e (mem_inter.mp he).1).2.2)
  exact hn (u45_complete N L E.card 3 (x 0 % 2) A hLb.2.1 hLb.2.2
    (by omega) hm hmargin (by omega) (Nat.mod_lt _ (by omega)) x hi hp hb hxp hs)

lemma u45_log_upper (Q : ℕ) (hQ : Q = 2 ^ 260) :
    Asymptotics.IsBigO Filter.atTop
      (fun N : ℕ => (OMA.S_erdos_866.g 5 N : ℝ)) (fun N : ℕ => Real.log N) := by
  apply Asymptotics.IsBigO.of_bound ((4 * (Q : ℝ) + 19) / Real.log 2)
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlog0 : 0 ≤ Real.log N := by linarith
  have hJ : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast (Nat.pow_log_le_self 2 (show N ≠ 0 by omega))
  have hg : OMA.S_erdos_866.g 5 N ≤ 4 * Q + 8 * Nat.log 2 N + 11 :=
    Nat.sInf_le (u45_threshold5 Q hQ N)
  have hgR : (OMA.S_erdos_866.g 5 N : ℝ) ≤ 4 * (Q : ℝ) + 8 * (Nat.log 2 N : ℝ) + 11 := by
    exact_mod_cast hg
  have hconst := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 4 * (Q : ℝ) + 11 by positivity)
  have hscaled := mul_le_mul_of_nonneg_right hgR hl2.le
  have hbound : (OMA.S_erdos_866.g 5 N : ℝ) ≤ ((4 * (Q : ℝ) + 19) / Real.log 2) * Real.log N := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hl2).mpr
    nlinarith
  simpa only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (OMA.S_erdos_866.g 5 N : ℝ) by positivity),
    abs_of_nonneg hlog0] using hbound

theorem stepProof : OMA.R_erdos_866_R1.H2 := by
  exact u45_log_upper (2 ^ 260) rfl

end OMA.E866S2

/-! ## Step H3 -/

namespace OMA.E866S3
open Finset

lemma u6_mono {k : ℕ} {A B : Finset ℕ} (h : A ⊆ B)
    (hc : OMA.S_erdos_866.HasPairwiseSums k A) :
    OMA.S_erdos_866.HasPairwiseSums k B := by
  obtain ⟨b, hi, hp, hs⟩ := hc
  exact ⟨b, hi, hp, fun i j hij => h (hs i j hij)⟩

lemma u6_difference (Q u B : ℕ) (S T : Finset ℕ)
    (hS : S ⊆ Icc (u + 1) (u + Q))
    (hsize : 4 * T.card + 4 ≤ S.card) (hB : 0 < B)
    (hpow : 4 * Q * B ≤ S.card ^ 2) :
    ∃ d, 0 < d ∧ d ∉ T ∧ B ≤ (S.filter (fun x => x + d ∈ S)).card := by
  classical
  let P := (S ×ˢ S).filter (fun p => p.1 < p.2)
  let V := P.filter (fun p => p.2 - p.1 ∈ T)
  let W := P.filter (fun p => p.2 - p.1 ∉ T)
  have hsplit : V.card + W.card = P.card :=
    card_filter_add_card_filter_not (fun p : ℕ × ℕ => p.2 - p.1 ∈ T)
  have hv : V.card ≤ T.card * S.card := by
    apply (card_le_card_of_injOn (fun p : ℕ × ℕ => (p.2 - p.1, p.1)) ?_ ?_).trans_eq
      (card_product T S)
    · intro p hp
      simp only [V, P, mem_coe, mem_filter, mem_product] at hp ⊢
      exact ⟨hp.2, hp.1.1.1⟩
    · intro p hp q hq he
      simp only [V, P, mem_coe, mem_filter, mem_product] at hp hq
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      apply Prod.ext <;> dsimp at * <;> omega
  have hp : S.card * (S.card - 1) ≤ 2 * P.card + 1 := by
    have he : P.card = S.card * (S.card - 1) / 2 := by
      dsimp [P]
      rw [card_product_filter_lt, Nat.choose_two_right]
    omega
  have hs : 0 < S.card := by omega
  have hcalc : Q * B ≤ W.card := by
    have hsub : S.card - 1 + 1 = S.card := Nat.sub_add_cancel hs
    nlinarith
  have hQ : 0 < Q := by
    obtain ⟨x, hx⟩ := card_pos.mp hs
    have := mem_Icc.mp (hS hx)
    omega
  have hw : W.Nonempty := card_pos.mp (by nlinarith)
  let U := (Icc 1 Q) \ T
  have maps : ∀ p ∈ W, p.2 - p.1 ∈ U := by
    intro p hp
    simp only [W, P, mem_filter, mem_product] at hp
    have h1 := mem_Icc.mp (hS hp.1.1.1)
    have h2 := mem_Icc.mp (hS hp.1.1.2)
    simp only [U, mem_sdiff, mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hp.2⟩
  have hu : U.Nonempty := by
    obtain ⟨p, hp⟩ := hw
    exact ⟨_, maps p hp⟩
  have huc : U.card ≤ Q := by
    have := card_le_card (sdiff_subset : U ⊆ Icc 1 Q)
    simpa using this
  obtain ⟨d, hd, hc⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to maps hu
    ((Nat.mul_le_mul_right B huc).trans hcalc)
  have hd' := mem_sdiff.mp hd
  refine ⟨d, (mem_Icc.mp hd'.1).1, hd'.2, hc.trans ?_⟩
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => p.1)
  · intro p hp
    simp only [mem_coe, mem_filter, W, P, mem_product] at hp ⊢
    refine ⟨hp.1.1.1.1, ?_⟩
    have he : p.1 + d = p.2 := by omega
    rw [he]
    exact hp.1.1.1.2
  · intro p hp q hq he
    simp only [mem_coe, mem_filter, W, P, mem_product] at hp hq
    apply Prod.ext <;> dsimp at * <;> omega

lemma u6_extend (Q u B : ℕ) (D S T : Finset ℕ)
    (hS : S ⊆ Icc (u + 1) (u + Q))
    (hsize : 4 * T.card + 4 ≤ S.card) (hB : 0 < B)
    (hpow : 4 * Q * B ≤ S.card ^ 2)
    (hinv : ∀ x ∈ S, x ∈ D ∧ (∀ d ∈ T, x + d ∈ D) ∧
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → x + a + b ∈ D)) :
    ∃ S' T' : Finset ℕ, S' ⊆ Icc (u + 1) (u + Q) ∧
      T'.card = T.card + 1 ∧ B ≤ S'.card ∧
      (∀ x ∈ S', x ∈ D ∧ (∀ d ∈ T', x + d ∈ D) ∧
        (∀ a ∈ T', ∀ b ∈ T', a ≠ b → x + a + b ∈ D)) := by
  classical
  obtain ⟨d, hd, hdt, hc⟩ := u6_difference Q u B S T hS hsize hB hpow
  refine ⟨S.filter (fun x => x + d ∈ S), insert d T,
    (filter_subset _ _).trans hS, card_insert_of_notMem hdt, hc, ?_⟩
  intro x hx
  obtain ⟨hx, hxd⟩ := mem_filter.mp hx
  obtain ⟨hxD, hsingle, hpair⟩ := hinv x hx
  obtain ⟨hxdD, hsingle', hpair'⟩ := hinv (x + d) hxd
  refine ⟨hxD, ?_, ?_⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hxdD
    · exact hsingle a ha
  · intro a ha b hb hab
    by_cases had : a = d
    · subst a
      have hbT : b ∈ T := (mem_insert.mp hb).resolve_left (Ne.symm hab)
      exact hsingle' b hbT
    · have haT : a ∈ T := (mem_insert.mp ha).resolve_left had
      by_cases hbd : b = d
      · subst b
        simpa only [Nat.add_right_comm] using hsingle' a haT
      · exact hpair a haT b ((mem_insert.mp hb).resolve_left hbd) hab

lemma u6_cube (H u : ℕ) (hH : H = 2 ^ 451) (D : Finset ℕ)
    (hD : D ⊆ Icc (u + 1) (u + H)) (hc : 2 ^ 446 ≤ D.card) :
    OMA.S_erdos_866.HasPairwiseSums 6 (D.image (fun x => 2 * x)) := by
  classical
  have h0 : ∀ x ∈ D, x ∈ D ∧ (∀ d ∈ (∅ : Finset ℕ), x + d ∈ D) ∧
      (∀ a ∈ (∅ : Finset ℕ), ∀ b ∈ (∅ : Finset ℕ), a ≠ b → x + a + b ∈ D) := by
    simp
  obtain ⟨S1, T1, hs1, ht1, hc1, h1⟩ :=
    u6_extend H u (2 ^ 439) D D (∅) hD
      (by simp only [card_empty]
          have hb : 4 ≤ (2 : ℕ) ^ 446 := by
            have hh : (2 : ℕ) ^ 5 ≤ 2 ^ 446 := Nat.pow_le_pow_right (by omega) (by omega)
            norm_num only [show (2 : ℕ) ^ 5 = 32 from rfl] at hh
            omega
          omega)
      (by positivity)
      (by have hb : 4 * H * 2 ^ 439 = ((2 : ℕ) ^ 446) ^ 2 := by
            rw [hH]
            change 2 ^ 2 * 2 ^ 451 * 2 ^ _ = (2 ^ _) ^ 2
            rw [← pow_add, ← pow_add, ← pow_mul]
          rw [hb]
          exact Nat.pow_le_pow_left hc 2) h0
  simp only [card_empty] at ht1
  obtain ⟨S2, T2, hs2, ht2, hc2, h2⟩ :=
    u6_extend H u (2 ^ 425) D S1 T1 hs1
      (by rw [ht1]
          have hb : 8 ≤ (2 : ℕ) ^ 439 := by
            have hh : (2 : ℕ) ^ 5 ≤ 2 ^ 439 := Nat.pow_le_pow_right (by omega) (by omega)
            norm_num only [show (2 : ℕ) ^ 5 = 32 from rfl] at hh
            omega
          omega)
      (by positivity)
      (by have hb : 4 * H * 2 ^ 425 = ((2 : ℕ) ^ 439) ^ 2 := by
            rw [hH]
            change 2 ^ 2 * 2 ^ 451 * 2 ^ _ = (2 ^ _) ^ 2
            rw [← pow_add, ← pow_add, ← pow_mul]
          rw [hb]
          exact Nat.pow_le_pow_left hc1 2) h1
  obtain ⟨S3, T3, hs3, ht3, hc3, h3⟩ :=
    u6_extend H u (2 ^ 397) D S2 T2 hs2
      (by rw [ht2, ht1]
          have hb : 12 ≤ (2 : ℕ) ^ 425 := by
            have hh : (2 : ℕ) ^ 5 ≤ 2 ^ 425 := Nat.pow_le_pow_right (by omega) (by omega)
            norm_num only [show (2 : ℕ) ^ 5 = 32 from rfl] at hh
            omega
          omega)
      (by positivity)
      (by have hb : 4 * H * 2 ^ 397 = ((2 : ℕ) ^ 425) ^ 2 := by
            rw [hH]
            change 2 ^ 2 * 2 ^ 451 * 2 ^ _ = (2 ^ _) ^ 2
            rw [← pow_add, ← pow_add, ← pow_mul]
          rw [hb]
          exact Nat.pow_le_pow_left hc2 2) h2
  obtain ⟨S4, T4, hs4, ht4, hc4, h4⟩ :=
    u6_extend H u (2 ^ 341) D S3 T3 hs3
      (by rw [ht3, ht2, ht1]
          have hb : 16 ≤ (2 : ℕ) ^ 397 := by
            have hh : (2 : ℕ) ^ 5 ≤ 2 ^ 397 := Nat.pow_le_pow_right (by omega) (by omega)
            norm_num only [show (2 : ℕ) ^ 5 = 32 from rfl] at hh
            omega
          omega)
      (by positivity)
      (by have hb : 4 * H * 2 ^ 341 = ((2 : ℕ) ^ 397) ^ 2 := by
            rw [hH]
            change 2 ^ 2 * 2 ^ 451 * 2 ^ _ = (2 ^ _) ^ 2
            rw [← pow_add, ← pow_add, ← pow_mul]
          rw [hb]
          exact Nat.pow_le_pow_left hc3 2) h3
  obtain ⟨S5, T5, hs5, ht5, hc5, h5⟩ :=
    u6_extend H u (2 ^ 229) D S4 T4 hs4
      (by rw [ht4, ht3, ht2, ht1]
          have hb : 20 ≤ (2 : ℕ) ^ 341 := by
            have hh : (2 : ℕ) ^ 5 ≤ 2 ^ 341 := Nat.pow_le_pow_right (by omega) (by omega)
            norm_num only [show (2 : ℕ) ^ 5 = 32 from rfl] at hh
            omega
          omega)
      (by positivity)
      (by have hb : 4 * H * 2 ^ 229 = ((2 : ℕ) ^ 341) ^ 2 := by
            rw [hH]
            change 2 ^ 2 * 2 ^ 451 * 2 ^ _ = (2 ^ _) ^ 2
            rw [← pow_add, ← pow_add, ← pow_mul]
          rw [hb]
          exact Nat.pow_le_pow_left hc4 2) h4
  obtain ⟨S6, T6, hs6, ht6, hc6, h6⟩ :=
    u6_extend H u (2 ^ 5) D S5 T5 hs5
      (by rw [ht5, ht4, ht3, ht2, ht1]
          have hb : 24 ≤ (2 : ℕ) ^ 229 := by
            have hh : (2 : ℕ) ^ 5 ≤ 2 ^ 229 := Nat.pow_le_pow_right (by omega) (by omega)
            norm_num only [show (2 : ℕ) ^ 5 = 32 from rfl] at hh
            omega
          omega)
      (by positivity)
      (by have hb : 4 * H * 2 ^ 5 = ((2 : ℕ) ^ 229) ^ 2 := by
            rw [hH]
            change 2 ^ 2 * 2 ^ 451 * 2 ^ _ = (2 ^ _) ^ 2
            rw [← pow_add, ← pow_add, ← pow_mul]
          rw [hb]
          exact Nat.pow_le_pow_left hc5 2) h5
  have ht : T6.card = 6 := by omega
  obtain ⟨c, hcS⟩ := card_pos.mp (show 0 < S6.card by
    have : 0 < (2 : ℕ) ^ 5 := by positivity
    omega)
  have hcpos := (mem_Icc.mp (hs6 hcS)).1
  let d := T6.orderEmbOfFin ht
  have hd (i : Fin 6) : d i ∈ T6 := T6.orderEmbOfFin_mem ht i
  refine ⟨fun i => c + 2 * d i, ?_, ?_, ?_⟩
  · intro i j he
    apply d.injective
    dsimp at he
    omega
  · intro i
    dsimp
    omega
  · intro i j hij
    have hne : d i ≠ d j := fun he => (ne_of_lt hij) (d.injective he)
    have hm := (h6 c hcS).2.2 (d i) (hd i) (d j) (hd j) hne
    apply mem_image.mpr
    refine ⟨c + d i + d j, hm, ?_⟩
    dsimp
    ring

lemma u6_sparse (H : ℕ) (hH : H = 2 ^ 451) (E : Finset ℕ)
    (hn : ¬ OMA.S_erdos_866.HasPairwiseSums 6 (E.image (fun x => 2 * x))) :
    ∀ t u : ℕ, 32 * (E ∩ Icc (u + 1) (u + t)).card ≤ t + 32 * H := by
  classical
  have hHpos : 0 < H := by rw [hH]; positivity
  have hHB : 32 * (2 : ℕ) ^ 446 = H := by
    rw [hH]
    change 2 ^ 5 * 2 ^ 446 = (2 : ℕ) ^ 451
    rw [← pow_add]
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro u
    by_cases ht : t < H
    · have hc := card_le_card (inter_subset_right : E ∩ Icc (u + 1) (u + t) ⊆ Icc (u + 1) (u + t))
      have he : (Icc (u + 1) (u + t)).card = t := by rw [Nat.card_Icc]; omega
      rw [he] at hc
      omega
    · have hb : 32 * (E ∩ Icc (u + 1) (u + H)).card ≤ H := by
        have hc : (E ∩ Icc (u + 1) (u + H)).card < 2 ^ 446 := by
          by_contra hh
          apply hn
          apply u6_mono (image_subset_image inter_subset_left)
          exact u6_cube H u hH _ inter_subset_right (by omega)
        omega
      have hi := ih (t - H) (by omega) (u + H)
      have he : E ∩ Icc (u + 1) (u + t) =
          (E ∩ Icc (u + 1) (u + H)) ∪
          (E ∩ Icc (u + H + 1) (u + H + (t - H))) := by
        ext x
        simp only [mem_inter, mem_union, mem_Icc]
        by_cases hx : x ∈ E <;> simp only [hx, true_and, false_and, false_or]
        have hqt : H ≤ t := Nat.le_of_not_gt ht
        have heqt : H + (t - H) = t := Nat.add_sub_of_le hqt
        omega
      rw [he]
      have hc := card_union_le (E ∩ Icc (u + 1) (u + H))
        (E ∩ Icc (u + H + 1) (u + H + (t - H)))
      omega

lemma u6_parity (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 (2 * N)) :
    A.card + (((range N).image (fun i => 2 * i + 1)) \ A).card =
      N + ((Icc 1 N).filter (fun e => 2 * e ∈ A)).card := by
  classical
  let O := (range N).image (fun i => 2 * i + 1)
  let E := (Icc 1 N).filter (fun e => 2 * e ∈ A)
  have he : A = (O ∩ A) ∪ E.image (fun e => 2 * e) := by
    ext x
    constructor
    · intro hx
      have hb := mem_Icc.mp (hA hx)
      by_cases hodd : x % 2 = 1
      · exact mem_union_left _ (mem_inter.mpr ⟨
          (OMA.R_erdos_866_R1.odd_image N x).mpr ⟨hb.1, hb.2, hodd⟩, hx⟩)
      · apply mem_union_right
        apply mem_image.mpr
        refine ⟨x / 2, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
        · convert hx using 1; omega
        · omega
    · intro hx
      rcases mem_union.mp hx with hx | hx
      · exact (mem_inter.mp hx).2
      · obtain ⟨e, he, rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp he).2
  have hdis : Disjoint (O ∩ A) (E.image (fun e => 2 * e)) := by
    apply disjoint_left.mpr
    intro x hx hx'
    have ho := (OMA.R_erdos_866_R1.odd_image N x).mp (mem_inter.mp hx).1
    obtain ⟨e, he, hxe⟩ := mem_image.mp hx'
    omega
  have hec : (E.image (fun e => 2 * e)).card = E.card :=
    card_image_of_injective _ (by intro a b h; dsimp at h; omega)
  have hc : A.card = (O ∩ A).card + E.card := by
    conv_lhs => rw [he]
    rw [card_union_of_disjoint hdis, hec]
  have ho : O.card = N := OMA.R_erdos_866_R1.odd_card N
  have hs := card_sdiff_add_card_inter O A
  change A.card + (O \ A).card = N + E.card
  omega


lemma u6_append (r : ℕ) (A : Finset ℕ) (x : Fin r → ℕ)
    (hi : Function.Injective x) (hp : ∀ i, 0 < x i)
    (hs : ∀ i j, i ≠ j → x i + x j ∈ A)
    (y z : ℕ) (hy : 0 < y) (hz : 0 < z) (hyz : y ≠ z)
    (hcross : ∀ i, x i ≠ y ∧ x i ≠ z ∧ x i + y ∈ A ∧ x i + z ∈ A)
    (hsum : y + z ∈ A) : OMA.S_erdos_866.HasPairwiseSums (r + 2) A := by
  refine ⟨Fin.append x ![y, z], ?_, ?_, ?_⟩
  · intro i j he
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left] at he
        exact congrArg (Fin.castAdd 2) (hi he)
      | right j =>
        fin_cases j <;> simp at he
        · exact ((hcross i).1 he).elim
        · exact ((hcross i).2.1 he).elim
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        fin_cases i <;> simp at he
        · exact ((hcross j).1 he.symm).elim
        · exact ((hcross j).2.1 he.symm).elim
      | right j =>
        fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    induction i using Fin.addCases with
    | left i => simpa using hp i
    | right i => fin_cases i <;> simpa
  · intro i j hij
    have hne := ne_of_lt hij
    clear hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left]
        exact hs i j (fun he => hne (congrArg (Fin.castAdd 2) he))
      | right j =>
        fin_cases j
        · simpa using (hcross i).2.2.1
        · simpa using (hcross i).2.2.2
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        fin_cases i
        · simpa [Nat.add_comm] using (hcross j).2.2.1
        · simpa [Nat.add_comm] using (hcross j).2.2.2
      | right j =>
        fin_cases i <;> fin_cases j <;> simp_all [Nat.add_comm]

lemma u6_complete (L m p : ℕ) (A : Finset ℕ)
    (hcenter : 2 * L ∈ A) 
    (hm : (((range L).image (fun i => 2 * i + 1)) \ A).card ≤ m)
    (hmargin : 16 * m + 2 < L) (hpp : p < 2)
    (x : Fin 4 → ℕ) (hi : Function.Injective x)
    (hp : ∀ i, 0 < x i) (hb : ∀ i, x i ≤ L - (16 * m + 2))
    (hpar : ∀ i, x i % 2 = p) (hs : ∀ i j, i ≠ j → x i + x j ∈ A) :
    OMA.S_erdos_866.HasPairwiseSums 6 A := by
  classical
  let M := ((range L).image (fun i => 2 * i + 1)) \ A
  let e := if (L + 1) % 2 = p then 2 else 1
  have he : 1 ≤ e ∧ e ≤ 2 ∧ (L + e) % 2 ≠ p := by
    dsimp [e]
    split_ifs <;> omega
  let P := (range ((8 * m + 1))).image (fun j => 2 * j + e)
  have hPc : P.card = (8 * m + 1) := by
    rw [card_image_of_injective _ (by intro a b heq; dsimp at heq; omega), card_range]
  have hP (d : ℕ) (hd : d ∈ P) : 1 ≤ d ∧ d ≤ (16 * m + 2) ∧ (L + d) % 2 ≠ p := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hd
    have hj' := mem_range.mp hj
    omega
  let f : (Fin 4 × Fin 2) → ℕ → ℕ := fun v d =>
    if v.2 = 0 then x v.1 + (L - d) else x v.1 + (L + d)
  have hfb (v : Fin 4 × Fin 2) (d : ℕ) (hd : d ∈ P) :
      1 ≤ f v d ∧ f v d ≤ 2 * L ∧ f v d % 2 = 1 := by
    have hd' := hP d hd
    have hxp := hp v.1
    have hxb := hb v.1
    have hxp' := hpar v.1
    dsimp [f]
    split_ifs <;> omega
  have hfi (v : Fin 4 × Fin 2) : Set.InjOn (f v) ↑P := by
    intro d hd d' hd' heq
    have hd1 := hP d hd
    have hd2 := hP d' hd'
    dsimp [f] at heq
    split_ifs at heq <;> omega
  let Bad := (univ : Finset (Fin 4 × Fin 2)).biUnion
    (fun v => P.filter (fun d => f v d ∉ A))
  have hbad : Bad.card ≤ 8 * m := by
    calc
      Bad.card ≤ ∑ v : Fin 4 × Fin 2, (P.filter (fun d => f v d ∉ A)).card := card_biUnion_le
      _ ≤ ∑ _v : Fin 4 × Fin 2, M.card := by
        apply sum_le_sum
        intro v hv
        apply card_le_card_of_injOn (f v)
        · intro d hd
          obtain ⟨hd, hdn⟩ := mem_filter.mp hd
          exact mem_sdiff.mpr ⟨(OMA.R_erdos_866_R1.odd_image L _).mpr (hfb v d hd), hdn⟩
        · exact (hfi v).mono (filter_subset _ _)
      _ = 8 * M.card := by
        simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
      _ ≤ 8 * m := Nat.mul_le_mul_left _ hm
  obtain ⟨d, hdP, hdB⟩ : ∃ d ∈ P, d ∉ Bad := by
    by_contra hn
    push Not at hn
    have hc := card_le_card hn
    omega
  have hd := hP d hdP
  have hgood (i : Fin 4) : x i + (L - d) ∈ A ∧ x i + (L + d) ∈ A := by
    constructor
    · by_contra hn
      apply hdB
      exact mem_biUnion.mpr ⟨(i, 0), mem_univ _, mem_filter.mpr ⟨hdP, by simpa [f] using hn⟩⟩
    · by_contra hn
      apply hdB
      exact mem_biUnion.mpr ⟨(i, 1), mem_univ _, mem_filter.mpr ⟨hdP, by simpa [f] using hn⟩⟩
  apply u6_append 4 A x hi hp hs (L - d) (L + d) (by omega) (by omega) (by omega)
  · intro i
    have hpi := hpar i
    exact ⟨by omega, by omega, (hgood i).1, (hgood i).2⟩
  · convert hcenter using 1; omega

lemma u6_four (a b M : ℕ) (A : Finset ℕ) (p q r : ℕ × ℕ)
    (hleft : b + 1 ≤ 2 * a) (hright : 2 * b ≤ M + a)
    (hp : a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b ∧ 2 * p.1 ∈ A ∧ 2 * p.2 ∈ A)
    (hq : a ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ b ∧ 2 * q.1 ∈ A ∧ 2 * q.2 ∈ A)
    (hr : a ≤ r.1 ∧ r.1 < r.2 ∧ r.2 ≤ b ∧ 2 * r.1 ∈ A ∧ 2 * r.2 ∈ A)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hsq : p.1 + p.2 = q.1 + q.2) (hsr : p.1 + p.2 = r.1 + r.2) :
    ∃ w : Fin 4 → ℕ, Function.Injective w ∧ (∀ i, 0 < w i ∧ w i ≤ M) ∧
      (∀ i, w i % 2 = w 0 % 2) ∧ ∀ i j, i ≠ j → w i + w j ∈ A := by
  have hxq : p.1 ≠ q.1 := by
    intro he
    exact hpq (Prod.ext he (by omega))
  have hxr : p.1 ≠ r.1 := by
    intro he
    exact hpr (Prod.ext he (by omega))
  have hqr' : q.1 ≠ r.1 := by
    intro he
    exact hqr (Prod.ext he (by omega))
  let v : Fin 4 → ℤ := ![(p.1 : ℤ) + q.1 - r.1,
    (p.1 : ℤ) + r.1 - q.1, (q.1 : ℤ) + r.1 - p.1,
    (p.2 : ℤ) + q.2 - r.1]
  have hv : ∀ i, 0 < v i ∧ v i ≤ M := by
    intro i
    fin_cases i <;> simp [v] <;> omega
  let w : Fin 4 → ℕ := fun i => (v i).toNat
  have hw : ∀ i, (w i : ℤ) = v i := fun i => Int.toNat_of_nonneg (by have := hv i; omega)
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro i j he
    have hi := hw i
    have hj := hw j
    have he' : v i = v j := by omega
    fin_cases i <;> fin_cases j <;>
      simp [v] at he' ⊢ <;> first | rfl | omega
  · intro i
    have := hv i
    have := hw i
    omega
  · intro i
    have hi := hw i
    have h0 := hw 0
    fin_cases i <;> simp [v] at hi h0 ⊢ <;> omega
  · intro i j hij
    have hi := hw i
    have hj := hw j
    fin_cases i <;> fin_cases j <;>
      simp [v] at hi hj ⊢
    all_goals first
      | exact (hij rfl).elim
      | (convert hp.2.2.2.1 using 1; omega)
      | (convert hp.2.2.2.2 using 1; omega)
      | (convert hq.2.2.2.1 using 1; omega)
      | (convert hq.2.2.2.2 using 1; omega)
      | (convert hr.2.2.2.1 using 1; omega)
      | (convert hr.2.2.2.2 using 1; omega)

lemma u6_block (L m a b h : ℕ) (A F : Finset ℕ)
    (hcenter : 2 * L ∈ A)
    (hm : (((range L).image (fun i => 2 * i + 1)) \ A).card ≤ m)
    (hn : ¬ OMA.S_erdos_866.HasPairwiseSums 6 A)
    (hF : F ⊆ Icc a b) (hFA : ∀ x ∈ F, 2 * x ∈ A)
    (hlen : b + 1 = a + h) (hleft : b + 1 ≤ 2 * a)
    (hright : 2 * b ≤ L - (16 * m + 2) + a) :
    (F.card : ℝ) ≤ 3 * Real.sqrt h := by
  classical
  let P := (F ×ˢ F).filter (fun p => p.1 < p.2)
  have hfiber (S : ℕ) : (P.filter (fun p => p.1 + p.2 = S)).card ≤ 2 := by
    by_contra hc
    obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := two_lt_card.mp (by omega :
      2 < (P.filter (fun p => p.1 + p.2 = S)).card)
    simp only [P, mem_filter, mem_product] at hp hq hr
    have hh (v : ℕ × ℕ) (hv : (v.1 ∈ F ∧ v.2 ∈ F) ∧ v.1 < v.2) :
        a ≤ v.1 ∧ v.1 < v.2 ∧ v.2 ≤ b ∧ 2 * v.1 ∈ A ∧ 2 * v.2 ∈ A :=
      ⟨(mem_Icc.mp (hF hv.1.1)).1, hv.2, (mem_Icc.mp (hF hv.1.2)).2,
        hFA _ hv.1.1, hFA _ hv.1.2⟩
    obtain ⟨w, hi, hb, hpar, hs⟩ := u6_four a b (L - (16 * m + 2)) A p q r
      hleft hright (hh p hp.1) (hh q hq.1) (hh r hr.1) hpq hpr hqr
      (by omega) (by omega)
    have hmargin : 16 * m + 2 < L := by have := hb 0; omega
    exact hn (u6_complete L m (w 0 % 2) A hcenter hm hmargin
      (Nat.mod_lt _ (by omega)) w hi (fun i => (hb i).1) (fun i => (hb i).2) hpar hs)
  have hc : P.card ≤ 4 * h := by
    have he := card_le_mul_card_image_of_maps_to
      (f := fun p : ℕ × ℕ => p.1 + p.2) (s := P)
      (t := Icc (2 * a) (2 * b)) (fun p hp => ?_) 2 (fun S _ => hfiber S)
    · have hi : (Icc (2 * a) (2 * b)).card ≤ 2 * h := by
        rw [Nat.card_Icc]
        omega
      exact he.trans (by omega)
    · simp only [P, mem_filter, mem_product] at hp
      have hx := mem_Icc.mp (hF hp.1.1)
      have hy := mem_Icc.mp (hF hp.1.2)
      exact mem_Icc.mpr ⟨by omega, by omega⟩
  have ht : F.card ≤ h := by
    have hh := card_le_card hF
    rw [Nat.card_Icc] at hh
    omega
  have hpairs : F.card * F.card ≤ 2 * P.card + F.card := by
    have he : P.card = F.card * (F.card - 1) / 2 := by
      dsimp [P]
      rw [card_product_filter_lt, Nat.choose_two_right]
    have hp := Nat.mod_lt (F.card * (F.card - 1)) (by omega : 0 < 2)
    by_cases hz : F.card = 0
    · simp [hz]
    · have hs : F.card - 1 + 1 = F.card := by omega
      have hev : 2 ∣ F.card * (F.card - 1) := (Nat.even_mul_pred_self _).two_dvd
      have he2 := Nat.div_mul_cancel hev
      nlinarith
  have hsq : F.card ^ 2 ≤ 9 * h := by nlinarith
  have hsqR : (F.card : ℝ) ^ 2 ≤ 9 * (h : ℝ) := by exact_mod_cast hsq
  have hsqrt := Real.sq_sqrt (show (0 : ℝ) ≤ h by positivity)
  have hsqrt0 := Real.sqrt_nonneg (h : ℝ)
  nlinarith
lemma u6_dyadic_cover (M J z : ℕ) (hJ : M < 2 ^ (J + 1))
    (hz : 2 ≤ z ∧ z < M) :
    ∃ j ≤ J, ∃ q ∈ ({1, M / 2 ^ j - 3, M / 2 ^ j - 2} : Finset ℕ),
      1 ≤ q ∧ (q + 2) * 2 ^ j ≤ M ∧
        z ∈ Icc (q * 2 ^ j + 1) ((q + 1) * 2 ^ j) := by
  classical
  let D := (range (J + 1)).filter (fun j =>
    1 ≤ (z - 1) / 2 ^ j ∧ ((z - 1) / 2 ^ j + 2) * 2 ^ j ≤ M)
  have h0 : 0 ∈ D := by
    simp only [D, mem_filter, mem_range, pow_zero, Nat.div_one, mul_one]
    omega
  let j := D.max' ⟨0, h0⟩
  have hjD : j ∈ D := D.max'_mem ⟨0, h0⟩
  have hj := mem_filter.mp hjD
  have hjJ : j ≤ J := by have := mem_range.mp hj.1; omega
  let q := (z - 1) / 2 ^ j
  have hq : 1 ≤ q ∧ (q + 2) * 2 ^ j ≤ M := hj.2
  have hpow : 0 < (2 : ℕ) ^ j := by positivity
  have hparent : ¬ (1 ≤ q / 2 ∧ (q / 2 + 2) * 2 ^ (j + 1) ≤ M) := by
    rintro ⟨hp1, hp2⟩
    have hjlt : j < J := by
      by_contra hn
      have he : j = J := by omega
      have hh : 2 ^ (j + 1) ≤ (q / 2 + 2) * 2 ^ (j + 1) := by
        simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ (j + 1)) (show 1 ≤ q / 2 + 2 by omega)
      rw [he] at hp2 hh
      omega
    have heq : (z - 1) / 2 ^ (j + 1) = q / 2 := by
      dsimp [q]
      rw [Nat.div_div_eq_div_mul, pow_succ]
    have hnext : j + 1 ∈ D := by
      apply mem_filter.mpr
      exact ⟨mem_range.mpr (by omega), by rw [heq]; exact ⟨hp1, hp2⟩⟩
    have hh := D.le_max' (j + 1) hnext
    change j + 1 ≤ j at hh
    omega
  have hqset : q ∈ ({1, M / 2 ^ j - 3, M / 2 ^ j - 2} : Finset ℕ) := by
    have he : q + 2 ≤ M / 2 ^ j := (Nat.le_div_iff_mul_le hpow).mpr hq.2
    have hfail : ¬ (1 ≤ q / 2 ∧ 2 * (q / 2 + 2) ≤ M / 2 ^ j) := by
      rintro ⟨ha, hb⟩
      apply hparent
      refine ⟨ha, ?_⟩
      have hh := (Nat.le_div_iff_mul_le hpow).mp hb
      rw [pow_succ]
      nlinarith
    simp only [mem_insert, mem_singleton]
    omega
  refine ⟨j, hjJ, q, hqset, hq.1, hq.2, ?_⟩
  have hlo : q * 2 ^ j ≤ z - 1 := Nat.div_mul_le_self _ _
  have hhi : z - 1 < (q + 1) * 2 ^ j :=
    (Nat.div_lt_iff_lt_mul hpow).mp (show (z - 1) / 2 ^ j < q + 1 by omega)
  exact mem_Icc.mpr ⟨by omega, by omega⟩

lemma u6_sqrt_sum (J : ℕ) :
    (∑ j ∈ range (J + 1), Real.sqrt (↑((2 : ℕ) ^ j) : ℝ)) ≤
      4 * Real.sqrt (↑((2 : ℕ) ^ J) : ℝ) := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [sum_range_succ]
    have he : Real.sqrt (↑((2 : ℕ) ^ (J + 1)) : ℝ) =
        Real.sqrt (↑((2 : ℕ) ^ J) : ℝ) * Real.sqrt 2 := by
      rw [pow_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
      norm_num
    have hr : (4 : ℝ) ≤ 3 * Real.sqrt 2 := by
      have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hpos := Real.sqrt_nonneg (2 : ℝ)
      nlinarith
    have hm := mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg (↑((2 : ℕ) ^ J) : ℝ))
    rw [he]
    nlinarith

lemma u6_middle (L m M : ℕ) (A E : Finset ℕ)
    (hcenter : 2 * L ∈ A)
    (hm : (((range L).image (fun i => 2 * i + 1)) \ A).card ≤ m)
    (hn : ¬ OMA.S_erdos_866.HasPairwiseSums 6 A)
    (hEA : ∀ e ∈ E, 2 * e ∈ A)
    (hM : 2 ≤ M) (hML : M ≤ L - (16 * m + 2)) :
    ((E ∩ Icc 2 (M - 1)).card : ℝ) ≤ 36 * Real.sqrt M := by
  classical
  let J := Nat.log 2 M
  have hJ : M < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by omega) M
  have hpowJ : 2 ^ J ≤ M := Nat.pow_log_le_self 2 (by omega)
  let B : ℕ → Finset ℕ := fun j =>
    ({1, M / 2 ^ j - 3, M / 2 ^ j - 2} : Finset ℕ).filter
      (fun q => 1 ≤ q ∧ (q + 2) * 2 ^ j ≤ M)
  let F : ℕ → ℕ → Finset ℕ := fun j q => E ∩ Icc (q * 2 ^ j + 1) ((q + 1) * 2 ^ j)
  have hBc (j : ℕ) : (B j).card ≤ 3 := by
    have hh := card_le_card (filter_subset (fun q => 1 ≤ q ∧ (q + 2) * 2 ^ j ≤ M)
      ({1, M / 2 ^ j - 3, M / 2 ^ j - 2} : Finset ℕ))
    have hh' := card_insert_le 1 ({M / 2 ^ j - 3, M / 2 ^ j - 2} : Finset ℕ)
    have hh'' : ({M / 2 ^ j - 3, M / 2 ^ j - 2} : Finset ℕ).card ≤ 2 := card_le_two
    change (B j).card ≤ _ at hh
    omega
  have hF (j q : ℕ) (hq : q ∈ B j) : ((F j q).card : ℝ) ≤ 3 * Real.sqrt (↑((2 : ℕ) ^ j) : ℝ) := by
    have hqe := (mem_filter.mp hq).2
    have hp : 1 ≤ (2 : ℕ) ^ j := Nat.one_le_two_pow
    apply u6_block L m (q * 2 ^ j + 1) ((q + 1) * 2 ^ j) (2 ^ j)
      A (F j q) hcenter hm hn inter_subset_right
      (fun x hx => hEA x (mem_inter.mp hx).1)
    · ring
    · nlinarith
    · nlinarith
  have hcover : E ∩ Icc 2 (M - 1) ⊆
      (range (J + 1)).biUnion (fun j => (B j).biUnion (F j)) := by
    intro z hz
    obtain ⟨hzE, hzI⟩ := mem_inter.mp hz
    obtain ⟨j, hj, q, hq, hq1, hq2, hzq⟩ := u6_dyadic_cover M J z hJ
      (by have := mem_Icc.mp hzI; omega)
    apply mem_biUnion.mpr
    refine ⟨j, mem_range.mpr (by omega), mem_biUnion.mpr ⟨q, ?_, ?_⟩⟩
    · exact mem_filter.mpr ⟨hq, hq1, hq2⟩
    · exact mem_inter.mpr ⟨hzE, hzq⟩
  have hcard : (E ∩ Icc 2 (M - 1)).card ≤ ∑ j ∈ range (J + 1), ∑ q ∈ B j, (F j q).card := by
    calc
      _ ≤ ((range (J + 1)).biUnion (fun j => (B j).biUnion (F j))).card := card_le_card hcover
      _ ≤ ∑ j ∈ range (J + 1), ((B j).biUnion (F j)).card := card_biUnion_le
      _ ≤ _ := sum_le_sum (fun j _ => card_biUnion_le)
  calc
    ((E ∩ Icc 2 (M - 1)).card : ℝ) ≤ ∑ j ∈ range (J + 1), ∑ q ∈ B j, ((F j q).card : ℝ) := by
      exact_mod_cast hcard
    _ ≤ ∑ j ∈ range (J + 1), 9 * Real.sqrt (↑((2 : ℕ) ^ j) : ℝ) := by
      apply sum_le_sum
      intro j hj
      calc
        _ ≤ ∑ _q ∈ B j, 3 * Real.sqrt (↑((2 : ℕ) ^ j) : ℝ) := sum_le_sum (fun q hq => hF j q hq)
        _ = ((B j).card : ℝ) * (3 * Real.sqrt (↑((2 : ℕ) ^ j) : ℝ)) := by simp
        _ ≤ 9 * Real.sqrt (↑((2 : ℕ) ^ j) : ℝ) := by
          have hc : ((B j).card : ℝ) ≤ 3 := by exact_mod_cast hBc j
          have := mul_le_mul_of_nonneg_right hc (show 0 ≤ 3 * Real.sqrt (↑((2 : ℕ) ^ j) : ℝ) by positivity)
          nlinarith
    _ = 9 * ∑ j ∈ range (J + 1), Real.sqrt (↑((2 : ℕ) ^ j) : ℝ) := by rw [mul_sum]
    _ ≤ 36 * Real.sqrt (↑((2 : ℕ) ^ J) : ℝ) := by have := u6_sqrt_sum J; linarith
    _ ≤ 36 * Real.sqrt M := by
      have hh := Real.sqrt_le_sqrt (show (↑((2 : ℕ) ^ J) : ℝ) ≤ M by exact_mod_cast hpowJ)
      linarith
lemma u6_endpoint (H L : ℕ) (hH : H = 2 ^ 451) (A : Finset ℕ)
    (hA : A ⊆ Icc 1 (2 * L)) (hcenter : 2 * L ∈ A)
    (hn : ¬ OMA.S_erdos_866.HasPairwiseSums 6 A) :
    (A.card : ℝ) ≤ L + 36 * Real.sqrt L + H + 2 := by
  classical
  let E := (Icc 1 L).filter (fun e => 2 * e ∈ A)
  let m := (((range L).image (fun i => 2 * i + 1)) \ A).card
  have hE (e : ℕ) (he : e ∈ E) : 1 ≤ e ∧ e ≤ L ∧ 2 * e ∈ A := by
    obtain ⟨he, heA⟩ := mem_filter.mp he
    exact ⟨(mem_Icc.mp he).1, (mem_Icc.mp he).2, heA⟩
  have hfree : ¬ OMA.S_erdos_866.HasPairwiseSums 6 (E.image (fun e => 2 * e)) := by
    intro hh
    apply hn (u6_mono ?_ hh)
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    exact (hE e he).2.2
  have hsparse := u6_sparse H hH E hfree
  have hpar : A.card + m = L + E.card := u6_parity L A hA
  have hparR : (A.card : ℝ) + m = L + E.card := by exact_mod_cast hpar
  have hmR : (0 : ℝ) ≤ m := by positivity
  have hsqrt := Real.sqrt_nonneg (L : ℝ)
  by_cases hsmall : L ≤ 16 * m + 3
  · have he : E ∩ Icc 1 L = E := inter_eq_left.mpr (filter_subset _ _)
    have hs := hsparse L 0
    simp only [zero_add, he] at hs
    have hsR : (32 : ℝ) * E.card ≤ L + 32 * H := by exact_mod_cast hs
    have hhR : (L : ℝ) ≤ 16 * m + 3 := by exact_mod_cast hsmall
    linarith
  · let M := L - (16 * m + 2)
    have hM : 2 ≤ M := by dsimp [M]; omega
    have hML : M ≤ L := Nat.sub_le _ _
    have hmid := u6_middle L m M A E hcenter (le_refl _) hn
      (fun e he => (hE e he).2.2) hM (le_refl _)
    have hmidL : ((E ∩ Icc 2 (M - 1)).card : ℝ) ≤ 36 * Real.sqrt L := by
      have hh := Real.sqrt_le_sqrt (show (M : ℝ) ≤ L by exact_mod_cast hML)
      linarith
    have htail : 32 * (E ∩ Icc M L).card ≤ 16 * m + 3 + 32 * H := by
      have hh := hsparse (16 * m + 3) (M - 1)
      have h1 : M - 1 + 1 = M := by omega
      have h2 : M - 1 + (16 * m + 3) = L := by dsimp [M]; omega
      rwa [h1, h2] at hh
    have hcover : E ⊆ ({1} ∪ (E ∩ Icc 2 (M - 1))) ∪ (E ∩ Icc M L) := by
      intro e he
      have hb := hE e he
      simp only [mem_union, mem_singleton, mem_inter, mem_Icc]
      by_cases h1 : e = 1
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : e < M
        · exact Or.inl (Or.inr ⟨he, by omega, by omega⟩)
        · exact Or.inr ⟨he, by omega, hb.2.1⟩
    have hc : E.card ≤ 1 + (E ∩ Icc 2 (M - 1)).card + (E ∩ Icc M L).card := by
      have h0 := card_le_card hcover
      have h1 := card_union_le ({1} ∪ (E ∩ Icc 2 (M - 1))) (E ∩ Icc M L)
      have h2 := card_union_le ({1} : Finset ℕ) (E ∩ Icc 2 (M - 1))
      simp only [card_singleton] at h2
      omega
    have hcR : (E.card : ℝ) ≤ 1 + (E ∩ Icc 2 (M - 1)).card + (E ∩ Icc M L).card := by
      exact_mod_cast hc
    have htR : (32 : ℝ) * (E ∩ Icc M L).card ≤ 16 * m + 3 + 32 * H := by
      exact_mod_cast htail
    linarith

lemma u6_all_sets (H N : ℕ) (hH : H = 2 ^ 451) (A : Finset ℕ)
    (hA : A ⊆ Icc 1 (2 * N))
    (hn : ¬ OMA.S_erdos_866.HasPairwiseSums 6 A) :
    (A.card : ℝ) ≤ N + 36 * Real.sqrt N + H + 2 := by
  classical
  let E := (Icc 1 N).filter (fun e => 2 * e ∈ A)
  have hE (e : ℕ) (he : e ∈ E) : 1 ≤ e ∧ e ≤ N ∧ 2 * e ∈ A := by
    obtain ⟨he, heA⟩ := mem_filter.mp he
    exact ⟨(mem_Icc.mp he).1, (mem_Icc.mp he).2, heA⟩
  by_cases hne : E.Nonempty
  · let L := E.max' hne
    have hLE : L ∈ E := E.max'_mem hne
    have hL := hE L hLE
    let A0 := A ∩ Icc 1 (2 * L)
    have hA0 : A0 ⊆ Icc 1 (2 * L) := inter_subset_right
    have hcenter : 2 * L ∈ A0 := mem_inter.mpr ⟨hL.2.2, mem_Icc.mpr ⟨by omega, le_refl _⟩⟩
    have hfree : ¬ OMA.S_erdos_866.HasPairwiseSums 6 A0 :=
      fun hh => hn (u6_mono inter_subset_left hh)
    have he := u6_endpoint H L hH A0 hA0 hcenter hfree
    have htail (x : ℕ) (hx : x ∈ A \ A0) : 2 * L < x ∧ x ≤ 2 * N ∧ x % 2 = 1 := by
      obtain ⟨hxA, hx0⟩ := mem_sdiff.mp hx
      have hxB := mem_Icc.mp (hA hxA)
      have hxL : 2 * L < x := by
        by_contra hh
        exact hx0 (mem_inter.mpr ⟨hxA, mem_Icc.mpr ⟨hxB.1, by omega⟩⟩)
      refine ⟨hxL, hxB.2, ?_⟩
      by_contra hh
      have hev : 2 * (x / 2) = x := by omega
      have hxE : x / 2 ∈ E := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by rwa [hev]⟩
      have hmax : x / 2 ≤ L := E.le_max' _ hxE
      omega
    have htc : (A \ A0).card ≤ N - L := by
      have hh := card_le_card_of_injOn (s := A \ A0) (t := Ico L N) (fun x : ℕ => x / 2) ?_ ?_
      · simpa only [Nat.card_Ico] using hh
      · intro x hx
        have hb := htail x hx
        change x / 2 ∈ Ico L N
        exact mem_Ico.mpr ⟨by omega, by omega⟩
      · intro x hx y hy heq
        have hb := htail x hx
        have hb' := htail y hy
        dsimp at heq
        omega
    have hsplit : (A \ A0).card + A0.card = A.card := card_sdiff_add_card_eq_card inter_subset_left
    have hc : A.card + L ≤ A0.card + N := by omega
    have hcR : (A.card : ℝ) + L ≤ A0.card + N := by exact_mod_cast hc
    have hsqrt := Real.sqrt_le_sqrt (show (L : ℝ) ≤ N by exact_mod_cast hL.2.1)
    linarith
  · have he : E = ∅ := not_nonempty_iff_eq_empty.mp hne
    have hp := u6_parity N A hA
    change A.card + _ = N + E.card at hp
    rw [he, card_empty, add_zero] at hp
    have hc : (A.card : ℝ) ≤ N := by exact_mod_cast (show A.card ≤ N by omega)
    have hsqrt := Real.sqrt_nonneg (N : ℝ)
    have hHr : (0 : ℝ) ≤ H := by positivity
    linarith

lemma u6_bound (H N : ℕ) (hH : H = 2 ^ 451) (hN : 1 ≤ N) :
    (OMA.S_erdos_866.g 6 N : ℝ) ≤ (H + 39 : ℝ) * Real.sqrt N := by
  let G := ⌊36 * Real.sqrt (N : ℝ)⌋₊ + H + 3
  have hthreshold : OMA.S_erdos_866.IsThreshold 6 N G := by
    intro A hA hc
    by_contra hn
    have hb := u6_all_sets H N hH A hA hn
    have hcR : (N : ℝ) + G ≤ A.card := by exact_mod_cast hc
    have hf := Nat.lt_floor_add_one (36 * Real.sqrt (N : ℝ))
    have hG : (G : ℝ) = (⌊36 * Real.sqrt (N : ℝ)⌋₊ : ℝ) + H + 3 := by
      dsimp [G]
      push_cast
      rfl
    rw [hG] at hcR
    linarith
  have hg : OMA.S_erdos_866.g 6 N ≤ G := Nat.sInf_le hthreshold
  have hgR : (OMA.S_erdos_866.g 6 N : ℝ) ≤ G := by exact_mod_cast hg
  have hf := Nat.floor_le (show 0 ≤ 36 * Real.sqrt (N : ℝ) by positivity)
  have hG : (G : ℝ) = (⌊36 * Real.sqrt (N : ℝ)⌋₊ : ℝ) + H + 3 := by
    dsimp [G]
    push_cast
    rfl
  rw [hG] at hgR
  have hsqrt : 1 ≤ Real.sqrt (N : ℝ) := by
    have hh := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ N by exact_mod_cast hN)
    simpa using hh
  have hmul := mul_le_mul_of_nonneg_left hsqrt (show (0 : ℝ) ≤ H + 3 by positivity)
  nlinarith

theorem stepProof : OMA.R_erdos_866_R1.H3 := by
  apply Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ 451 + 39)
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hh := u6_bound (2 ^ 451) N rfl hN
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (show (0 : ℝ) ≤ OMA.S_erdos_866.g 6 N by positivity),
    Nat.cast_pow, Nat.cast_ofNat] using hh

end OMA.E866S3

/-! ## Step H4 -/

namespace OMA.E866S4
open Finset

lemma cube_pairs (X : Finset ℕ) :
    X.card * X.card ≤ 2 * ((X ×ˢ X).filter (fun p => p.1 < p.2)).card + X.card := by
  let P := (X ×ˢ X).filter (fun p => p.1 < p.2)
  have hs : X.offDiag ⊆ P ∪ P.image Prod.swap := by
    intro p hp
    obtain ⟨hx, hy, hn⟩ := Finset.mem_offDiag.mp hp
    rcases lt_or_gt_of_ne hn with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, h⟩)
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, h⟩, by simp⟩
  have hc := Finset.card_le_card hs
  have hu := Finset.card_union_le P (P.image Prod.swap)
  have hi := Finset.card_image_le (s := P) (f := Prod.swap)
  rw [Finset.offDiag_card] at hc
  dsimp [P] at *
  omega

lemma cube_fiber (X : Finset ℕ) (d : ℕ) :
    (((X ×ˢ X).filter (fun p => p.1 < p.2)).filter (fun p => p.2 - p.1 = d)).card ≤
      (X.filter (fun x => x + d ∈ X)).card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨hp.1.1.1, by convert hp.1.1.2 using 1; omega⟩
  · intro p hp q hq he
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
    apply Prod.ext he
    omega

lemma cube_difference (X F : Finset ℕ) (N : ℕ)
    (hX : X ⊆ Finset.Icc 1 N) (hm : 4 * (F.card + 1) < X.card) :
    ∃ d, 0 < d ∧ d ∉ F ∧
      X.card ^ 2 ≤ 4 * N * (X.filter (fun x => x + d ∈ X)).card := by
  classical
  have hmN : X.card ≤ N := by
    simpa using Finset.card_le_card hX
  have hne : (Finset.Icc 1 N \ F).Nonempty := by
    by_contra h
    have he : Finset.Icc 1 N \ F = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hs : Finset.Icc 1 N ⊆ F := Finset.sdiff_eq_empty_iff_subset.mp he
    have hc := Finset.card_le_card hs
    simp only [Nat.card_Icc] at hc
    omega
  obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image
    (Finset.Icc 1 N \ F) (fun d => (X.filter (fun x => x + d ∈ X)).card) hne
  have hdm := Finset.mem_sdiff.mp hd
  refine ⟨d, (Finset.mem_Icc.mp hdm.1).1, hdm.2, ?_⟩
  let P := (X ×ˢ X).filter (fun p => p.1 < p.2)
  let t := (X.filter (fun x => x + d ∈ X)).card
  have hc : P.card = ∑ e ∈ Finset.Icc 1 N, (P.filter (fun p => p.2 - p.1 = e)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro p hp
    simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
    have hx := Finset.mem_Icc.mp (hX hp.1.1)
    have hy := Finset.mem_Icc.mp (hX hp.1.2)
    simp only [Finset.mem_coe, Finset.mem_Icc]
    omega
  have hb : P.card ≤ N * t + F.card * X.card := by
    rw [hc]
    calc
      _ ≤ ∑ e ∈ Finset.Icc 1 N, (t + if e ∈ F then X.card else 0) := by
        apply Finset.sum_le_sum
        intro e he
        have hf := cube_fiber X e
        by_cases heF : e ∈ F
        · have hh := Finset.card_filter_le X (fun x => x + e ∈ X)
          simp only [if_pos heF]
          exact hf.trans (by omega)
        · have hh := hmax e (Finset.mem_sdiff.mpr ⟨he, heF⟩)
          simp only [if_neg heF, add_zero]
          exact hf.trans hh
      _ = N * t + ∑ e ∈ Finset.Icc 1 N, if e ∈ F then X.card else 0 := by
        rw [Finset.sum_add_distrib]
        simp
      _ ≤ N * t + F.card * X.card := by
        apply Nat.add_le_add_left
        calc
          _ = ((Finset.Icc 1 N).filter (fun e => e ∈ F)).card * X.card := by
            rw [← Finset.sum_filter]
            simp
          _ ≤ F.card * X.card := Nat.mul_le_mul_right _ (Finset.card_le_card (by
            intro e he
            exact (Finset.mem_filter.mp he).2))
  have hp := cube_pairs X
  change X.card * X.card ≤ 2 * P.card + X.card at hp
  change X.card ^ 2 ≤ 4 * N * t
  have hm' : 2 * (2 * F.card + 1) ≤ X.card := by omega
  nlinarith

lemma cube_exponent_nonneg (n : ℕ) : 0 ≤ 1 - 1 / (2 : ℝ) ^ n := by
  have hp : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hz : (0 : ℝ) < 2 ^ n := by positivity
  have hh : 1 / (2 : ℝ) ^ n ≤ 1 := (div_le_one hz).mpr hp
  linarith

lemma cube_power_identity (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (x ^ (1 - 1 / (2 : ℝ) ^ (n + 1))) ^ 2 = x * x ^ (1 - 1 / (2 : ℝ) ^ n) := by
  have he : (1 - 1 / (2 : ℝ) ^ (n + 1)) * 2 = 1 + (1 - 1 / (2 : ℝ) ^ n) := by
    rw [pow_succ]
    field_simp
    ring
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num only [Nat.cast_ofNat]
  rw [he, Real.rpow_add' hx (by have := cube_exponent_nonneg n; linarith), Real.rpow_one]

lemma cube_density (k n N : ℕ) (X F : Finset ℕ)
    (hN : 1 ≤ N) (hX : X ⊆ Finset.Icc 1 N) (hF : F.card + n ≤ k)
    (hm : (4 * (k + 1) : ℝ) * (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ n) < X.card) :
    ∃ c : ℕ, ∃ B : Finset ℕ, 0 < c ∧ B.card = n ∧
      (∀ d ∈ B, 0 < d ∧ d ∉ F) ∧
      ∀ S ⊆ B, c + ∑ d ∈ S, d ∈ X := by
  classical
  induction n generalizing X F with
  | zero =>
    have hpos : 0 < X.card := by
      have hposR : (0 : ℝ) < X.card := lt_of_le_of_lt (by positivity) hm
      exact_mod_cast hposR
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
    refine ⟨c, ∅, (Finset.mem_Icc.mp (hX hc)).1, rfl, ?_, ?_⟩
    · simp
    · intro S hS
      have : S = ∅ := Finset.subset_empty.mp hS
      simpa [this] using hc
  | succ n ih =>
    have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hpow : (1 : ℝ) ≤ (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ (n + 1)) :=
      Real.one_le_rpow hNR (cube_exponent_nonneg _)
    have hm' : 4 * (F.card + 1) < X.card := by
      have hk : (4 * (F.card + 1) : ℝ) ≤ 4 * (k + 1) := by exact_mod_cast (by omega : 4 * (F.card + 1) ≤ 4 * (k + 1))
      have hmul : (4 * (k + 1) : ℝ) ≤ (4 * (k + 1) : ℝ) * (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ (n + 1)) :=
        le_mul_of_one_le_right (by positivity) hpow
      exact_mod_cast lt_of_le_of_lt (hk.trans hmul) hm
    obtain ⟨d, hdpos, hdF, hd⟩ := cube_difference X F N hX hm'
    let Y := X.filter (fun x => x + d ∈ X)
    have hY : Y ⊆ Finset.Icc 1 N := (Finset.filter_subset _ X).trans hX
    have hmY : (4 * (k + 1) : ℝ) * (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ n) < Y.card := by
      have hdR : (X.card : ℝ) ^ 2 ≤ 4 * N * (Y.card : ℝ) := by exact_mod_cast hd
      have hid := cube_power_identity (N : ℝ) (by positivity) n
      have hp0 : (0 : ℝ) ≤ (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ n) := by positivity
      have hq0 : (0 : ℝ) ≤ (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ (n + 1)) := by positivity
      by_contra hh
      have hh' : (Y.card : ℝ) ≤ (4 * (k + 1) : ℝ) * (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ n) := le_of_not_gt hh
      have hsq : ((4 * (k + 1) : ℝ) * (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ (n + 1))) ^ 2 < (X.card : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hm (by positivity) (by norm_num)
      have hbound := mul_le_mul_of_nonneg_left hh' (show (0 : ℝ) ≤ 4 * N by positivity)
      have hk4 : (4 : ℝ) ≤ 4 * (k + 1) := by have := Nat.cast_nonneg (α := ℝ) k; linarith
      have hconst : (4 : ℝ) * (4 * (k + 1)) ≤ (4 * (k + 1)) ^ 2 := by nlinarith
      have hhconst := mul_le_mul_of_nonneg_right hconst
        (show (0 : ℝ) ≤ (N : ℝ) * (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ n) by positivity)
      rw [mul_pow, hid] at hsq
      nlinarith
    have hFn : (insert d F).card + n ≤ k := by rw [Finset.card_insert_of_notMem hdF]; omega
    obtain ⟨c, B, hc, hB, hBF, hcube⟩ := ih Y (insert d F) hY hFn hmY
    have hdB : d ∉ B := by
      intro h
      exact (hBF d h).2 (Finset.mem_insert_self _ _)
    refine ⟨c, insert d B, hc, by rw [Finset.card_insert_of_notMem hdB, hB], ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact ⟨hdpos, hdF⟩
      · exact ⟨(hBF e he).1, fun h => (hBF e he).2 (Finset.mem_insert_of_mem h)⟩
    · intro S hS
      by_cases hdS : d ∈ S
      · have hSB : S.erase d ⊆ B := by
          intro e he
          obtain ⟨hne, he⟩ := Finset.mem_erase.mp he
          exact (Finset.mem_insert.mp (hS he)).resolve_left hne
        have hh := (Finset.mem_filter.mp (hcube (S.erase d) hSB)).2
        have he := Finset.sum_erase_add S (fun e : ℕ => e) hdS
        convert hh using 1
        omega
      · have hSB : S ⊆ B := by
          intro e he
          rcases Finset.mem_insert.mp (hS he) with rfl | hh
          · exact False.elim (hdS he)
          · exact hh
        exact (Finset.mem_filter.mp (hcube S hSB)).1


open Filter Finset

lemma cube_to_sums (k : ℕ) (A D : Finset ℕ) (c : ℕ) (B : Finset ℕ)
    (hc : 0 < c) (hB : B.card = k)
    (hD : ∀ x ∈ D, 2 * x ∈ A)
    (hcube : ∀ S ⊆ B, c + ∑ d ∈ S, d ∈ D) :
    OMA.S_erdos_866.HasPairwiseSums k A := by
  classical
  let e : Fin k → ℕ := fun i => (B.orderIsoOfFin hB i).val
  have heB (i : Fin k) : e i ∈ B := (B.orderIsoOfFin hB i).property
  have he : Function.Injective e := by
    intro i j hij
    exact (B.orderIsoOfFin hB).injective (Subtype.ext hij)
  refine ⟨fun i => c + 2 * e i, ?_, ?_, ?_⟩
  · intro i j hij
    apply he
    dsimp at hij
    omega
  · intro i
    dsimp
    omega
  · intro i j hij
    have hne : e i ≠ e j := fun hh => (ne_of_lt hij) (he hh)
    have hp := hcube {e i, e j} (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact heB i
      · exact heB j)
    rw [Finset.sum_pair hne] at hp
    have hh := hD _ hp
    convert hh using 1; ring

lemma cube_even_part (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 (2 * N)) :
    ∃ D : Finset ℕ, D ⊆ Finset.Icc 1 N ∧ A.card ≤ N + D.card ∧
      ∀ x ∈ D, 2 * x ∈ A := by
  let E := A.filter (fun x => x % 2 = 0)
  let O := A.filter (fun x => ¬ x % 2 = 0)
  let D := E.image (fun x => x / 2)
  have hED : D.card = E.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    dsimp at hxy
    omega
  have hO : O.card ≤ N := by
    rw [← OMA.R_erdos_866_R1.odd_card N]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hxA, hx⟩ := Finset.mem_filter.mp hx
    have hb := Finset.mem_Icc.mp (hA hxA)
    rw [OMA.R_erdos_866_R1.odd_image]
    omega
  refine ⟨D, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨haA, he⟩ := Finset.mem_filter.mp ha
    have hb := Finset.mem_Icc.mp (hA haA)
    simp only [Finset.mem_Icc]
    omega
  · have hh := Finset.card_filter_add_card_filter_not (s := A) (fun x => x % 2 = 0)
    change E.card + O.card = A.card at hh
    omega
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨haA, he⟩ := Finset.mem_filter.mp ha
    convert haA using 1
    omega

lemma cube_threshold (k N : ℕ) (hN : 1 ≤ N) :
    OMA.S_erdos_866.IsThreshold k N
      (⌈(4 * (k + 1) : ℝ) * (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k)⌉₊ + 1) := by
  intro A hA hcard
  obtain ⟨D, hD, hcardD, hDA⟩ := cube_even_part N A hA
  have hceil := Nat.le_ceil ((4 * (k + 1) : ℝ) * (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k))
  have hsize : ⌈(4 * (k + 1) : ℝ) * (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k)⌉₊ < D.card := by omega
  have hsizeR : ((⌈(4 * (k + 1) : ℝ) * (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k)⌉₊ : ℕ) : ℝ) < D.card := by exact_mod_cast hsize
  obtain ⟨c, B, hc, hB, _, hcube⟩ := cube_density k k N D ∅ hN hD (by simp) (hceil.trans_lt hsizeR)
  exact cube_to_sums k A D c B hc hB hDA hcube

lemma H4_cube : ∀ k : ℕ, 3 ≤ k →
    Asymptotics.IsBigO atTop (fun N : ℕ => (OMA.S_erdos_866.g k N : ℝ))
      (fun N : ℕ => (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k)) := by
  intro k _
  apply Asymptotics.IsBigO.of_bound (4 * (k + 1) + 2 : ℝ)
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hg : OMA.S_erdos_866.g k N ≤
      ⌈(4 * (k + 1) : ℝ) * (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k)⌉₊ + 1 :=
    Nat.sInf_le (cube_threshold k N hN)
  have hgR : (OMA.S_erdos_866.g k N : ℝ) ≤
      (⌈(4 * (k + 1) : ℝ) * (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k)⌉₊ : ℝ) + 1 := by exact_mod_cast hg
  have hc := Nat.ceil_lt_add_one
    (show (0 : ℝ) ≤ (4 * (k + 1) : ℝ) * (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k) by positivity)
  have hp : (1 : ℝ) ≤ (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k) :=
    Real.one_le_rpow (by exact_mod_cast hN) (cube_exponent_nonneg k)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  nlinarith


open Finset

lemma sphere_encode_inj (n d r : ℕ) {x y : Fin n → ℕ}
    (hx : x ∈ Behrend.sphere n d r) (hy : y ∈ Behrend.sphere n d r)
    (he : Behrend.map (2 * d + 1) x = Behrend.map (2 * d + 1) y) : x = y := by
  apply Behrend.map_injOn _ _ he
  · intro i
    have := Behrend.mem_box.mp (Behrend.sphere_subset_box hx) i
    omega
  · intro i
    have := Behrend.mem_box.mp (Behrend.sphere_subset_box hy) i
    omega

lemma sphere_encode_add (n d r : ℕ) {w x y z : Fin n → ℕ}
    (hw : w ∈ Behrend.sphere n d r) (hx : x ∈ Behrend.sphere n d r)
    (hy : y ∈ Behrend.sphere n d r) (hz : z ∈ Behrend.sphere n d r)
    (he : Behrend.map (2 * d + 1) w + Behrend.map (2 * d + 1) x =
      Behrend.map (2 * d + 1) y + Behrend.map (2 * d + 1) z) : w + x = y + z := by
  apply Behrend.map_injOn _ _ (by simpa only [map_add] using he)
  · intro i
    have h1 := Behrend.mem_box.mp (Behrend.sphere_subset_box hw) i
    have h2 := Behrend.mem_box.mp (Behrend.sphere_subset_box hx) i
    change w i + x i < 2 * d + 1
    omega
  · intro i
    have h1 := Behrend.mem_box.mp (Behrend.sphere_subset_box hy) i
    have h2 := Behrend.mem_box.mp (Behrend.sphere_subset_box hz) i
    change y i + z i < 2 * d + 1
    omega

lemma sphere_rectangle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A B C D u v : E) (R : ℝ)
    (hA : ‖A‖ = R) (hB : ‖B‖ = R) (hC : ‖C‖ = R) (hD : ‖D‖ = R)
    (hu : A - B = u) (hu' : C - D = u) (hv : A - C = v) :
    inner ℝ u v = 0 := by
  have hB' : B = A - u := by rw [← hu]; abel
  have hC' : C = A - v := by rw [← hv]; abel
  have hD' : D = A - u - v := by rw [← hu', hC']; abel
  have h1 := norm_sub_sq_real A u
  have h2 := norm_sub_sq_real A v
  have h3 := norm_sub_sq_real (A - u) v
  rw [inner_sub_left] at h3
  rw [← hB', hB, hA] at h1
  rw [← hC', hC, hA] at h2
  rw [← hD', ← hB', hD, hB] at h3
  nlinarith

lemma sphere_no_configuration (n d r : ℕ) (b : Fin (2 * n + 3) → ℕ)
    (hb : Function.Injective b)
    (hs : ∀ i j, i ≠ j → ∃ x ∈ Behrend.sphere n d r,
      b i + b j = 2 * (Behrend.map (2 * d + 1) x + 1)) : False := by
  classical
  have hex (i j : Fin (2 * n + 3)) : ∃ x : Fin n → ℕ,
      i ≠ j → x ∈ Behrend.sphere n d r ∧
        b i + b j = 2 * (Behrend.map (2 * d + 1) x + 1) := by
    by_cases hij : i = j
    · exact ⟨0, fun h => False.elim (h hij)⟩
    · obtain ⟨x, hx, he⟩ := hs i j hij
      exact ⟨x, fun _ => ⟨hx, he⟩⟩
  choose x hx using hex
  let V : Fin (2 * n + 3) → Fin (2 * n + 3) → EuclideanSpace ℝ (Fin n) :=
    fun i j => WithLp.toLp 2 (fun t => (x i j t : ℝ))
  have hnorm (i j : Fin (2 * n + 3)) (hij : i ≠ j) : ‖V i j‖ = Real.sqrt r :=
    Behrend.norm_of_mem_sphere (hx i j hij).1
  have hsym (i j : Fin (2 * n + 3)) (hij : i ≠ j) : V i j = V j i := by
    have hh : x i j = x j i := sphere_encode_inj n d r (hx i j hij).1 (hx j i hij.symm).1 (by
      have h1 := (hx i j hij).2
      have h2 := (hx j i hij.symm).2
      omega)
    simp only [V, hh]
  have hrect (i j l t : Fin (2 * n + 3))
      (hij : i ≠ j) (hlt : l ≠ t) (hit : i ≠ t) (hlj : l ≠ j) :
      V i j + V l t = V i t + V l j := by
    have hh : x i j + x l t = x i t + x l j := sphere_encode_add n d r
      (hx i j hij).1 (hx l t hlt).1 (hx i t hit).1 (hx l j hlj).1 (by
        have h1 := (hx i j hij).2
        have h2 := (hx l t hlt).2
        have h3 := (hx i t hit).2
        have h4 := (hx l j hlj).2
        omega)
    ext a
    have ha := congrFun hh a
    change (x i j a : ℝ) + x l t a = (x i t a : ℝ) + x l j a
    exact_mod_cast ha
  let a : Fin (n + 1) → Fin (2 * n + 3) := fun i => ⟨i.val + 1, by omega⟩
  let c : Fin (n + 1) → Fin (2 * n + 3) := fun i => ⟨n + 2 + i.val, by omega⟩
  have ha0 (i) : a i ≠ 0 := by
    intro h
    have hh := congrArg Fin.val h
    change i.val + 1 = 0 at hh
    omega
  have hc0 (i) : c i ≠ 0 := by
    intro h
    have hh := congrArg Fin.val h
    change n + 2 + i.val = 0 at hh
    omega
  have hac (i j) : a i ≠ c j := by
    intro h
    have hh := congrArg Fin.val h
    change i.val + 1 = n + 2 + j.val at hh
    omega
  have hai : Function.Injective a := by
    intro i j h
    apply Fin.ext
    have hh := congrArg Fin.val h
    dsimp [a] at hh
    omega
  have hci : Function.Injective c := by
    intro i j h
    apply Fin.ext
    have hh := congrArg Fin.val h
    dsimp [c] at hh
    omega
  let v : Fin (n + 1) → EuclideanSpace ℝ (Fin n) := fun i => V (a i) 0 - V (c i) 0
  have hv (i) : v i ≠ 0 := by
    intro hi
    have he : V (a i) 0 = V (c i) 0 := sub_eq_zero.mp hi
    have hxe : x (a i) 0 = x (c i) 0 := by
      funext t
      have ht := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z.ofLp t) he
      change (x (a i) 0 t : ℝ) = (x (c i) 0 t : ℝ) at ht
      exact_mod_cast ht
    have h1 := (hx (a i) 0 (ha0 i)).2
    have h2 := (hx (c i) 0 (hc0 i)).2
    rw [hxe] at h1
    exact hac i i (hb (by omega))
  have ho : Pairwise (fun i j => inner ℝ (v i) (v j) = 0) := by
    intro i j hij
    have haa : a i ≠ a j := fun h => hij (hai h)
    have hcc : c i ≠ c j := fun h => hij (hci h)
    apply sphere_rectangle (V (a i) (a j)) (V (c i) (a j))
      (V (a i) (c j)) (V (c i) (c j)) (v i) (v j) (Real.sqrt r)
      (hnorm _ _ haa) (hnorm _ _ (hac j i).symm)
      (hnorm _ _ (hac i j)) (hnorm _ _ hcc)
    · have hh := hrect (a i) (a j) (c i) 0 haa (hc0 i) (ha0 i) (hac j i).symm
      dsimp [v]
      exact sub_eq_sub_iff_add_eq_add.mpr hh
    · have hh := hrect (a i) (c j) (c i) 0 (hac i j) (hc0 i) (ha0 i) hcc
      dsimp [v]
      exact sub_eq_sub_iff_add_eq_add.mpr hh
    · have hh := hrect (a j) (a i) (c j) 0 haa.symm (hc0 j) (ha0 j) (hac i j).symm
      rw [hsym (a j) (a i) haa.symm, hsym (c j) (a i) (hac i j).symm] at hh
      dsimp [v]
      exact sub_eq_sub_iff_add_eq_add.mpr hh
  have hind := linearIndependent_of_ne_zero_of_inner_eq_zero hv ho
  have hdim := hind.fintype_card_le_finrank
  rw [finrank_euclideanSpace] at hdim
  simp only [Fintype.card_fin] at hdim
  omega


open Finset

lemma sphere_free (n d r N k : ℕ) (hk : 4 * n + 6 ≤ k) :
    ¬ OMA.S_erdos_866.HasPairwiseSums k
      (((Finset.range N).image (fun i => 2 * i + 1)) ∪
        (Behrend.sphere n d r).image (fun x => 2 * (Behrend.map (2 * d + 1) x + 1))) := by
  classical
  rintro ⟨b, hb, _, hs⟩
  have hpair (i j : Fin k) (hij : i ≠ j) : b i + b j ∈
      ((Finset.range N).image (fun i => 2 * i + 1)) ∪
        (Behrend.sphere n d r).image (fun x => 2 * (Behrend.map (2 * d + 1) x + 1)) := by
    rcases lt_or_gt_of_ne hij with hh | hh
    · exact hs i j hh
    · simpa only [Nat.add_comm] using hs j i hh
  obtain ⟨p, _, hp⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := Finset.univ) (t := Finset.range 2) (f := fun i : Fin k => b i % 2)
    (b := (2 * n + 3 : ℕ)) (by intro i hi; simp [Nat.mod_lt _ (by omega : 0 < 2)])
    (by simp) (by simpa using (show 2 * (2 * n + 3) ≤ k by omega))
  obtain ⟨I, hI, hIc⟩ := Finset.exists_subset_card_eq hp
  let e : Fin (2 * n + 3) → Fin k := fun i => (I.orderIsoOfFin hIc i).val
  have heI (i) : e i ∈ I := (I.orderIsoOfFin hIc i).property
  have hei : Function.Injective e := by
    intro i j hh
    exact (I.orderIsoOfFin hIc).injective (Subtype.ext hh)
  have hpar (i) : b (e i) % 2 = p := (Finset.mem_filter.mp (hI (heI i))).2
  apply sphere_no_configuration n d r (fun i => b (e i)) (hb.comp hei)
  intro i j hij
  have heij : e i ≠ e j := fun h => hij (hei h)
  have hm := hpair (e i) (e j) heij
  rcases Finset.mem_union.mp hm with ho | he
  · obtain ⟨t, _, ht⟩ := Finset.mem_image.mp ho
    have hpi := hpar i
    have hpj := hpar j
    omega
  · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp he
    exact ⟨x, hx, he.symm⟩

lemma sphere_value_lt (n d r : ℕ) (x : Fin n → ℕ) (hx : x ∈ Behrend.sphere n d r) :
    Behrend.map (2 * d + 1) x < (2 * d + 1) ^ n := by
  calc
    _ = ∑ i, x i * (2 * d + 1) ^ i.val := Behrend.map_apply _ _
    _ ≤ ∑ i : Fin n, d * (2 * d + 1) ^ i.val := by
      apply Finset.sum_le_sum
      intro i hi
      apply Nat.mul_le_mul_right
      exact (Behrend.mem_box.mp (Behrend.sphere_subset_box hx) i).le
    _ < (2 * d + 1) ^ n := Behrend.sum_lt

lemma sphere_g_lower (n d r N k : ℕ) (hk : 4 * n + 6 ≤ k)
    (hN : (2 * d + 1) ^ n ≤ N) :
    (Behrend.sphere n d r).card < OMA.S_erdos_866.g k N := by
  classical
  let O := (Finset.range N).image (fun i => 2 * i + 1)
  let E := (Behrend.sphere n d r).image (fun x => 2 * (Behrend.map (2 * d + 1) x + 1))
  have hE : E.card = (Behrend.sphere n d r).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    apply sphere_encode_inj n d r hx hy
    dsimp at he
    omega
  have hd : Disjoint O E := by
    apply Finset.disjoint_left.mpr
    intro a ho he
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp ho
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp he
    omega
  apply OMA.R_erdos_866_R1.lt_g_of_witness k N (Behrend.sphere n d r).card (O ∪ E)
  · intro a ha
    rcases Finset.mem_union.mp ha with ho | he
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ho
      simp only [Finset.mem_range] at ht
      simp only [Finset.mem_Icc]
      omega
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
      have hh := sphere_value_lt n d r x hx
      simp only [Finset.mem_Icc]
      omega
  · rw [Finset.card_union_of_disjoint hd, hE, OMA.R_erdos_866_R1.odd_card]
  · exact sphere_free n d r N k hk

lemma sphere_g_lower_real (n d N k : ℕ) (hk : 4 * n + 6 ≤ k)
    (hN : (2 * d + 1) ^ n ≤ N) :
    (d ^ n : ℝ) / (n * d ^ 2 : ℝ) < (OMA.S_erdos_866.g k N : ℝ) := by
  obtain ⟨r, hr⟩ := Behrend.exists_large_sphere n d
  have hg := sphere_g_lower n d r N k hk hN
  have hgR : ((Behrend.sphere n d r).card : ℝ) < (OMA.S_erdos_866.g k N : ℝ) := by exact_mod_cast hg
  have hr' : (d ^ n : ℝ) / (n * d ^ 2 : ℝ) ≤ ((Behrend.sphere n d r).card : ℝ) := by exact_mod_cast hr
  exact hr'.trans_lt hgR


open Filter

lemma sphere_uniform_lower (n N k : ℕ) (hn : 3 ≤ n) (hk : 4 * n + 6 ≤ k)
    (hroot : (6 : ℝ) ≤ (N : ℝ) ^ (1 / (n : ℝ))) :
    (N : ℝ) ^ (1 - 2 / (n : ℝ)) ≤
      ((n : ℝ) * 6 ^ (n - 2)) * (OMA.S_erdos_866.g k N : ℝ) := by
  let q : ℝ := (N : ℝ) ^ (1 / (n : ℝ))
  let d : ℕ := ⌊q / 3⌋₊
  have hq0 : 0 ≤ q := by positivity
  have hq6 : 6 ≤ q := hroot
  have hdle : (d : ℝ) ≤ q / 3 := Nat.floor_le (by positivity)
  have hdlt : q / 3 < (d : ℝ) + 1 := Nat.lt_floor_add_one _
  have hd1R : (1 : ℝ) ≤ d := by linarith
  have hd1 : 1 ≤ d := by exact_mod_cast hd1R
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hbase : (2 * d + 1 : ℝ) ≤ q := by linarith
  have hqle : q ≤ 6 * (d : ℝ) := by linarith
  have hqn : q ^ n = (N : ℝ) := by
    simpa only [q, one_div] using
      (Real.rpow_inv_natCast_pow (show (0 : ℝ) ≤ N by positivity) (by omega : n ≠ 0))
  have hbound : (2 * d + 1) ^ n ≤ N := by
    have hh := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 * d + 1 by positivity) hbase n
    rw [hqn] at hh
    exact_mod_cast hh
  have hg := sphere_g_lower_real n d N k hk hbound
  have hp : (d : ℝ) ^ n = (d : ℝ) ^ (n - 2) * (d : ℝ) ^ 2 := by
    rw [← pow_add]
    congr 1
    omega
  have hquot : (d : ℝ) ^ n / ((n : ℝ) * (d : ℝ) ^ 2) = (d : ℝ) ^ (n - 2) / n := by
    rw [hp]
    field_simp
  rw [hquot] at hg
  have hgood : (d : ℝ) ^ (n - 2) < (n : ℝ) * (OMA.S_erdos_866.g k N : ℝ) := by
    have hh := (div_lt_iff₀ hnpos).mp hg
    simpa only [mul_comm] using hh
  have hqp : q ^ (n - 2) = (N : ℝ) ^ (1 - 2 / (n : ℝ)) := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (show (0 : ℝ) ≤ N by positivity)]
    congr 1
    rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
    field_simp
  have hpower := pow_le_pow_left₀ hq0 hqle (n - 2)
  rw [hqp, mul_pow] at hpower
  have hscale := mul_le_mul_of_nonneg_left hgood.le (show (0 : ℝ) ≤ 6 ^ (n - 2) by positivity)
  calc
    _ ≤ 6 ^ (n - 2) * (d : ℝ) ^ (n - 2) := hpower
    _ ≤ 6 ^ (n - 2) * ((n : ℝ) * (OMA.S_erdos_866.g k N : ℝ)) := hscale
    _ = _ := by ring

lemma H4_large : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 - ε) < (OMA.S_erdos_866.g k N : ℝ) := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε + 3)
  have hn3R : (3 : ℝ) < n := by
    have : (0 : ℝ) < 2 / ε := by positivity
    linarith
  have hn3 : 3 ≤ n := by exact_mod_cast hn3R.le
  have hnpos : (0 : ℝ) < n := by linarith
  have hδ : 0 < ε - 2 / (n : ℝ) := by
    have hh : 2 / ε < (n : ℝ) := by linarith
    have hh' := (div_lt_iff₀ hε).mp hh
    have : 2 / (n : ℝ) < ε := (div_lt_iff₀ hnpos).mpr (by nlinarith)
    linarith
  refine ⟨4 * n + 6, ?_⟩
  intro k hk
  have hrootlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / (n : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 1 / (n : ℝ))).comp tendsto_natCast_atTop_atTop
  have hgaplim : Tendsto (fun N : ℕ => (N : ℝ) ^ (ε - 2 / (n : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 1, hrootlim.eventually_gt_atTop 6,
    hgaplim.eventually_gt_atTop ((n : ℝ) * 6 ^ (n - 2))] with N hN hroot hgap
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlower := sphere_uniform_lower n N k hn3 hk hroot.le
  have hprod : (N : ℝ) ^ (ε - 2 / (n : ℝ)) * (N : ℝ) ^ (1 - ε) =
      (N : ℝ) ^ (1 - 2 / (n : ℝ)) := by
    rw [← Real.rpow_add hNR]
    congr 1
    ring
  have hh := mul_lt_mul_of_pos_right hgap (Real.rpow_pos_of_pos hNR (1 - ε))
  rw [hprod] at hh
  have hC : (0 : ℝ) < (n : ℝ) * 6 ^ (n - 2) := by positivity
  exact (mul_lt_mul_iff_right₀ hC).mp (hh.trans_le hlower)

theorem stepProof : OMA.R_erdos_866_R1.H4 := by
  exact ⟨H4_cube, H4_large⟩

end OMA.E866S4

/-- Erdős Problem 866: the six known estimates for `g_k(N)`, assembled from the reduction and its four steps. -/
theorem OMA.solution : type_of% @OMA.S_erdos_866.main :=
  OMA.R_erdos_866_R1.main OMA.E866S1.stepProof OMA.E866S2.stepProof OMA.E866S3.stepProof OMA.E866S4.stepProof
