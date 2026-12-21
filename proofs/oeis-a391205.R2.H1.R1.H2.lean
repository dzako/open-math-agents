import OMAReductions.R_oeis_a391205_R2_H1_R1

open OMA.R_oeis_a391205_R2 Finset

private abbrev Index := Σ _ : ℕ, ℕ

private def terms (k : ℕ) : Finset Index :=
  (range (k + 1)).sigma fun i => range (k - i + 1)

private theorem mem_terms {k : ℕ} {u : Index} : u ∈ terms k ↔ u.1 + u.2 ≤ k := by
  unfold terms
  rw [mem_sigma, mem_range, mem_range]
  omega

private def coeff (a b c k : ℕ) (u : Index) : ℕ :=
  k.choose u.1 * (k - u.1).choose u.2 * a ^ u.1 * b ^ u.2 * c ^ (k - u.1 - u.2)

private def place (p g : ℕ) (u : Index) : ℕ := u.1 * (p + g) + u.2 * p

private theorem tri_power (a b c p g k : ℕ) :
    (a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k =
      ∑ u ∈ terms k, coeff a b c k u * 10 ^ place p g u := by
  unfold terms
  rw [sum_sigma, add_assoc, add_pow]
  apply sum_congr rfl
  intro i _
  rw [add_pow, mul_sum, sum_mul]
  apply sum_congr rfl
  intro j _
  simp only [coeff, place, Nat.cast_id, mul_pow, ← pow_mul, pow_add]
  ring

/-- A coefficient separated from its neighbors occupies its own decimal block. -/
private theorem isolated {ι : Type} [DecidableEq ι] (s : Finset ι) (f ex : ι → ℕ)
    {u : ι} (hu : u ∈ s) {w : ℕ} (budget : (∑ t ∈ s, f t) < 10 ^ w)
    (far : ∀ t ∈ s, t ≠ u → ex t + w ≤ ex u ∨ ex u + w ≤ ex t)
    (hit : 7 ∈ Nat.digits 10 (f u)) :
    7 ∈ Nat.digits 10 (∑ t ∈ s, f t * 10 ^ ex t) := by
  let low := (s.erase u).filter fun t => ex t < ex u
  let high := (s.erase u).filter fun t => ¬ ex t < ex u
  let l := ∑ t ∈ low, f t * 10 ^ ex t
  let h := ∑ t ∈ high, f t * 10 ^ (ex t - (ex u + w))
  have coeff_lt : f u < 10 ^ w := (single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hu).trans_lt budget
  have hfarLow (t : ι) (ht : t ∈ low) : ex t + w ≤ ex u := by
    obtain ⟨he, hlt⟩ := mem_filter.mp ht
    obtain ⟨hne, ht'⟩ := mem_erase.mp he
    exact (far t ht' hne).resolve_right (by omega)
  have hfarHigh (t : ι) (ht : t ∈ high) : ex u + w ≤ ex t := by
    obtain ⟨he, hlt⟩ := mem_filter.mp ht
    obtain ⟨hne, ht'⟩ := mem_erase.mp he
    have alt := far t ht' hne
    by_cases hw : w = 0
    · omega
    · exact alt.resolve_left (by omega)
  have low_lt : l < 10 ^ ex u := by
    by_cases hw : w ≤ ex u
    · have hsum : (∑ t ∈ low, f t) < 10 ^ w := by
        exact (sum_le_sum_of_subset_of_nonneg
          (fun t ht => mem_of_mem_erase (mem_filter.mp ht).1) (fun _ _ _ => Nat.zero_le _)).trans_lt budget
      calc
        l ≤ ∑ t ∈ low, f t * 10 ^ (ex u - w) := sum_le_sum fun t ht =>
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by have := hfarLow t ht; omega))
        _ = (∑ t ∈ low, f t) * 10 ^ (ex u - w) := by rw [sum_mul]
        _ < 10 ^ w * 10 ^ (ex u - w) :=
          Nat.mul_lt_mul_of_pos_right hsum (by positivity)
        _ = 10 ^ ex u := by rw [← pow_add]; congr 1; omega
    · have he : low = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        have := hfarLow t ht
        omega
      simp [l, he]
  have high_eq : (∑ t ∈ high, f t * 10 ^ ex t) = 10 ^ (ex u + w) * h := by
    unfold h
    rw [mul_sum]
    apply sum_congr rfl
    intro t ht
    have eq : ex u + w + (ex t - (ex u + w)) = ex t := by have := hfarHigh t ht; omega
    conv_lhs => rw [← eq, pow_add]
    ring
  have eq : (∑ t ∈ s, f t * 10 ^ ex t) = l + 10 ^ ex u * (f u + 10 ^ w * h) := by
    rw [← sum_erase_add _ _ hu, ← sum_filter_add_sum_filter_not (s := s.erase u)
      (p := fun t => ex t < ex u)]
    change l + (∑ t ∈ high, f t * 10 ^ ex t) + f u * 10 ^ ex u = _
    rw [high_eq, pow_add]
    ring
  rw [eq, append_block low_lt, append_block coeff_lt]
  exact Or.inr (Or.inl hit)

private theorem zero_gap {p g i j w : ℕ} (hp : w ≤ p) (h : i ≠ 0 ∨ j ≠ 0) :
    w ≤ i * (p + g) + j * p := by
  rcases h with hi | hj
  · have := Nat.le_mul_of_pos_left (p + g) (Nat.pos_of_ne_zero hi)
    omega
  · have := Nat.le_mul_of_pos_left p (Nat.pos_of_ne_zero hj)
    omega

private theorem first_gap {p g i j w : ℕ} (hp : w ≤ p) (hg : w ≤ g)
    (h : i ≠ 0 ∨ j ≠ 1) :
    i * (p + g) + j * p + w ≤ p ∨ p + w ≤ i * (p + g) + j * p := by
  by_cases hi : i = 0
  · subst i
    have hj : j ≠ 1 := h.resolve_left (by simp)
    by_cases hz : j = 0
    · subst j
      simp [hp]
    · have hj2 : 2 ≤ j := by omega
      have hmul := Nat.mul_le_mul_right p hj2
      omega
  · have hmul := Nat.le_mul_of_pos_left (p + g) (Nat.pos_of_ne_zero hi)
    omega

private theorem place_and_drop {k p g : ℕ} {u : Index} (hu : u ∈ terms k) :
    place p g u + ((k - u.1 - u.2) * (g + p) + u.2 * g) = k * (p + g) := by
  have h := mem_terms.mp hu
  unfold place
  calc
    _ = (u.1 + u.2 + (k - u.1 - u.2)) * (p + g) := by ring
    _ = _ := by congr 1; omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem end_certificate : ∀ a b c : Fin 9,
    (a.val = 0 ∧ c.val = 0 ∧ (b.val = 1 ∨ b.val = 3)) ∨
      ∃ k : Fin 14,
        let n := k.val + 1
        (a.val + b.val + c.val + 3) ^ n < 10 ^ 16 ∧
        (7 ∈ Nat.digits 10 ((c.val + 1) ^ n) ∨
        7 ∈ Nat.digits 10 (n * (b.val + 1) * (c.val + 1) ^ (n - 1)) ∨
        7 ∈ Nat.digits 10 ((a.val + 1) ^ n) ∨
        7 ∈ Nat.digits 10 (n * (b.val + 1) * (a.val + 1) ^ (n - 1))) := by decide +kernel

private theorem end_hits {a b c p g k : ℕ} (hp : 16 ≤ p) (hg : 16 ≤ g) (hk0 : 0 < k)
    (budget : (a + b + c) ^ k < 10 ^ 16)
    (hit : 7 ∈ Nat.digits 10 (c ^ k) ∨
      7 ∈ Nat.digits 10 (k * b * c ^ (k - 1)) ∨
      7 ∈ Nat.digits 10 (a ^ k) ∨
      7 ∈ Nat.digits 10 (k * b * a ^ (k - 1))) :
    7 ∈ Nat.digits 10 ((a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k) := by
  rw [tri_power]
  have form : (a + b + c) ^ k = ∑ u ∈ terms k, coeff a b c k u := by
    simpa [place] using tri_power a b c 0 0 k
  rw [form] at budget
  rcases hit with h | h | h | h
  · apply isolated (terms k) _ _ (u := ⟨0, 0⟩) (w := 16) (mem_terms.mpr (by simp)) budget
    · intro u hu hne
      obtain ⟨i, j⟩ := u
      right
      change 0 * (p + g) + 0 * p + 16 ≤ i * (p + g) + j * p
      have h' : i ≠ 0 ∨ j ≠ 0 := by
        by_contra! h'
        exact hne (by simp [h'.1, h'.2])
      simpa using zero_gap (g := g) (w := 16) (by omega : 16 ≤ p) h'
    · simpa [coeff] using h
  · have hb₀ : (⟨0, 1⟩ : Index) ∈ terms k := mem_terms.mpr (by change 0 + 1 ≤ k; omega)
    apply isolated (terms k) _ _ (u := ⟨0, 1⟩) (w := 16) hb₀ budget
    · intro u hu hne
      obtain ⟨i, j⟩ := u
      have h' : i ≠ 0 ∨ j ≠ 1 := by
        by_contra! h'
        exact hne (by simp [h'.1, h'.2])
      simpa [place] using first_gap (w := 16) (by omega : 16 ≤ p) (by omega : 16 ≤ g) h'
    · simpa [coeff, Nat.choose_one_right, mul_comm, mul_left_comm] using h
  · apply isolated (terms k) _ _ (u := ⟨k, 0⟩) (w := 16) (mem_terms.mpr (by simp)) budget
    · intro u hu hne
      have hsum := place_and_drop (p := p) (g := g) hu
      have hu' := mem_terms.mp hu
      have h' : k - u.1 - u.2 ≠ 0 ∨ u.2 ≠ 0 := by
        by_contra! h'
        have hi : u.1 = k := by omega
        exact hne (Sigma.ext hi (heq_of_eq h'.2))
      have far := zero_gap (p := g) (g := p) (w := 16) (by omega) h'
      left
      rw [show place p g ⟨k, 0⟩ = k * (p + g) by simp [place]]
      omega
    · simpa [coeff] using h
  · have hu₀ : (⟨k - 1, 1⟩ : Index) ∈ terms k := mem_terms.mpr (by change k - 1 + 1 ≤ k; omega)
    apply isolated (terms k) _ _ (u := ⟨k - 1, 1⟩) (w := 16) hu₀ budget
    · intro u hu hne
      have hsum := place_and_drop (p := p) (g := g) hu
      have hu' := mem_terms.mp hu
      have hedge := place_and_drop (p := p) (g := g) hu₀
      change place p g ⟨k-1, 1⟩ + ((k - (k - 1) - 1) * (g + p) + 1 * g) =
        k * (p + g) at hedge
      rw [show k - (k - 1) - 1 = 0 by omega, zero_mul, one_mul, zero_add] at hedge
      have h' : k - u.1 - u.2 ≠ 0 ∨ u.2 ≠ 1 := by
        by_contra! h'
        have hi : u.1 = k - 1 := by omega
        exact hne (Sigma.ext hi (heq_of_eq h'.2))
      have far := first_gap (p := g) (g := p) (w := 16) (by omega) (by omega) h'
      omega
    · have eq : k - (k - 1) = 1 := by omega
      have c₀ : k.choose (k - 1) = k := by
        exact (Nat.choose_symm (by omega : 1 ≤ k)).trans (Nat.choose_one_right k)
      simpa [coeff, eq, c₀, mul_assoc, mul_comm, mul_left_comm] using h

private theorem digit_window {low value high e j : ℕ} (hlo : low < 10 ^ e)
    (hit : value / 10 ^ j % 10 = 7) :
    7 ∈ Nat.digits 10 (low + 10 ^ e * (value + 10 ^ (j + 1) * high)) := by
  apply (append_block hlo).mpr
  right
  apply seven_at (j := j)
  rw [pow_succ, mul_assoc, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
  exact hit

private def shiftCoeff (A B k i : ℕ) : ℕ := k.choose i * A ^ i * B ^ (k - i)

private def shiftLow (A B k d i : ℕ) : ℕ :=
  ∑ t ∈ range i, shiftCoeff A B k t * 10 ^ (d * t)

private theorem shift_hit {A B k i d j d₀ : ℕ} (hi : i ≤ k) (hd : d₀ ≤ d)
    (hup : i = k ∨ j + 1 ≤ d₀) (hlo : shiftLow A B k d₀ i < 10 ^ (d₀ * i))
    (hit : shiftCoeff A B k i / 10 ^ j % 10 = 7) :
    7 ∈ Nat.digits 10 ((A * 10 ^ d + B) ^ k) := by
  let e := d - d₀
  have de : d = d₀ + e := by dsimp [e]; omega
  have low_lt : shiftLow A B k d i < 10 ^ (d * i) := by
    have scale : shiftLow A B k d i ≤ shiftLow A B k d₀ i * 10 ^ (e * i) := by
      rw [shiftLow, shiftLow, sum_mul]
      apply sum_le_sum
      intro t ht
      have hte := Nat.mul_le_mul_left e (Nat.le_of_lt (mem_range.mp ht))
      rw [show d * t = d₀ * t + e * t by rw [de, add_mul], pow_add, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) hte))
    apply scale.trans_lt
    rw [show d * i = d₀ * i + e * i by rw [de, add_mul], pow_add]
    exact Nat.mul_lt_mul_of_pos_right hlo (by positivity)
  let upper := (range (k + 1)).filter (fun t => i < t)
  have up : 10 ^ (d * i + (j + 1)) ∣
      ∑ t ∈ upper, shiftCoeff A B k t * 10 ^ (d * t) := by
    apply dvd_sum
    intro t ht
    have htk : t ≤ k := by have := mem_range.mp (mem_filter.mp ht).1; omega
    have hti := (mem_filter.mp ht).2
    have hj : j + 1 ≤ d := (hup.resolve_left (by omega)).trans hd
    have hm := Nat.mul_le_mul_left d (show i + 1 ≤ t by omega)
    rw [mul_add, mul_one] at hm
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  obtain ⟨H, eH⟩ := up
  have exp : (A * 10 ^ d + B) ^ k =
      ∑ t ∈ range (k + 1), shiftCoeff A B k t * 10 ^ (d * t) := by
    rw [add_pow]
    apply sum_congr rfl
    intro t ht
    rw [mul_pow, pow_mul]
    simp only [shiftCoeff, Nat.cast_id]
    ring
  have lo : ((range (k+1)).erase i).filter (fun t => ¬ i < t) = range i := by
    ext t
    simp only [mem_filter, mem_erase, mem_range, not_lt]
    omega
  have up' : ((range (k+1)).erase i).filter (fun t => i < t) = upper := by
    ext t
    simp only [upper, mem_filter, mem_erase, mem_range]
    omega
  rw [exp, ← sum_erase_add _ _ (mem_range.mpr (by omega : i < k + 1)),
    ← sum_filter_add_sum_filter_not (p := fun t => i < t), up', lo, eH, pow_add]
  change 7 ∈ Nat.digits 10
    (10 ^ (d * i) * 10 ^ (j + 1) * H + shiftLow A B k d i +
      shiftCoeff A B k i * 10 ^ (d * i))
  rw [show 10 ^ (d * i) * 10 ^ (j + 1) * H + shiftLow A B k d i +
      shiftCoeff A B k i * 10 ^ (d * i) =
      shiftLow A B k d i + 10 ^ (d * i) * (shiftCoeff A B k i + 10 ^ (j + 1) * H) by ring]
  exact digit_window low_lt hit

private def clusterIndex (q : ℕ) (u : Index) : ℕ := u.1 * q + u.2

private def offset (k r s : ℕ) (u : Index) : ℕ :=
  u.1 * s + (k - u.1) * r

private def cluster (b q k r s t m : ℕ) : ℕ :=
  ∑ u ∈ (terms k).filter (fun u => clusterIndex q u = t),
    coeff 1 b 1 k u * 10 ^ (offset k r s u - m)

private def ValidCluster (b q r s k t m j : ℕ) : Prop :=
  k ≤ 7 ∧ cluster b q k r s t m / 10 ^ j % 10 = 7 ∧
    (∀ u ∈ terms k,
      (clusterIndex q u < t → 16 * clusterIndex q u + offset k r s u + 6 ≤ 16 * t + m) ∧
      (clusterIndex q u = t → m ≤ offset k r s u) ∧
      (t < clusterIndex q u → 16 * t + m + (j + 1) ≤ 16 * clusterIndex q u + offset k r s u))

private instance (b q r s k t m j : ℕ) : Decidable (ValidCluster b q r s k t m j) := by
  unfold ValidCluster
  infer_instance

private theorem cluster_hit {b q r s k t m j p g : ℕ} (hp : 16 ≤ p) (hb : b ≤ 4)
    (rel : p + g + r = q * p + s) (valid : ValidCluster b q r s k t m j) :
    7 ∈ Nat.digits 10 ((10 ^ (p + g) + b * 10 ^ p + 1) ^ k) := by
  obtain ⟨hk, hit, bounds⟩ := valid
  let e := p * t + m
  let loc (u : Index) := p * clusterIndex q u + offset k r s u
  let small := (terms k).filter (fun u => clusterIndex q u < t)
  let large := (terms k).filter (fun u => t < clusterIndex q u)
  let L := ∑ u ∈ small, coeff 1 b 1 k u * 10 ^ loc u
  have low_pos (u : Index) (hu : u ∈ small) : loc u + 6 ≤ e := by
    obtain ⟨hu, lt⟩ := mem_filter.mp hu
    have h := (bounds u hu).1 lt
    have h' := Nat.mul_le_mul_left (p - 16) lt.le
    have splitP : p = 16 + (p - 16) := by omega
    dsimp [loc, e]
    conv_lhs => rw [splitP, add_mul]
    conv_rhs => rw [splitP, add_mul]
    omega
  have high_pos (u : Index) (hu : u ∈ large) : e + (j + 1) ≤ loc u := by
    obtain ⟨hu, lt⟩ := mem_filter.mp hu
    have h := (bounds u hu).2.2 lt
    have h' := Nat.mul_le_mul_left (p - 16) lt.le
    have splitP : p = 16 + (p - 16) := by omega
    dsimp [loc, e]
    conv_lhs => rw [splitP, add_mul]
    conv_rhs => rw [splitP, add_mul]
    omega
  have budget : (∑ u ∈ terms k, coeff 1 b 1 k u) < 10 ^ 6 := by
    have form : (1 + b + 1) ^ k = ∑ u ∈ terms k, coeff 1 b 1 k u := by
      simpa [place] using tri_power 1 b 1 0 0 k
    rw [← form]
    exact ((Nat.pow_le_pow_left (by omega : 1 + b + 1 ≤ 6) k).trans
      (Nat.pow_le_pow_right (by decide : 0 < 6) hk)).trans_lt (by decide)
  have Llt : L < 10 ^ e := by
    by_cases he : 6 ≤ e
    · have hsmall : (∑ u ∈ small, coeff 1 b 1 k u) < 10 ^ 6 :=
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans_lt budget
      calc
        L ≤ ∑ u ∈ small, coeff 1 b 1 k u * 10 ^ (e - 6) := sum_le_sum fun u hu =>
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by have := low_pos u hu; omega))
        _ = (∑ u ∈ small, coeff 1 b 1 k u) * 10 ^ (e - 6) := by rw [sum_mul]
        _ < 10 ^ 6 * 10 ^ (e - 6) := Nat.mul_lt_mul_of_pos_right hsmall (by positivity)
        _ = 10 ^ e := by rw [← pow_add]; congr 1; omega
    · have empty : small = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu => by
        have := low_pos u hu
        omega
      simp [L, empty]
  have multiple : 10 ^ (e + (j + 1)) ∣ ∑ u ∈ large, coeff 1 b 1 k u * 10 ^ loc u := by
    apply dvd_sum
    intro u hu
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (high_pos u hu)) _
  obtain ⟨H, eH⟩ := multiple
  have mid : (∑ u ∈ (terms k).filter (fun u => clusterIndex q u = t), coeff 1 b 1 k u * 10 ^ loc u) =
      10 ^ e * cluster b q k r s t m := by
    unfold cluster
    rw [mul_sum]
    apply sum_congr rfl
    intro u hu
    obtain ⟨hu, eq⟩ := mem_filter.mp hu
    have hm := (bounds u hu).2.1 eq
    rw [show loc u = e + (offset k r s u - m) by
      dsimp [loc, e]; rw [eq]; omega, pow_add]
    ring
  have split : (terms k).filter (fun u => ¬ clusterIndex q u < t) =
      ((terms k).filter (fun u => ¬ clusterIndex q u < t)).filter (fun u => clusterIndex q u = t) ∪ large := by
    ext u
    simp only [large, mem_union, mem_filter]
    constructor
    · rintro ⟨hu, hn⟩
      rcases eq_or_lt_of_le (Nat.le_of_not_gt hn) with eq | lt
      · exact Or.inl ⟨⟨hu, hn⟩, eq.symm⟩
      · exact Or.inr ⟨hu, lt⟩
    · rintro (⟨⟨hu, hn⟩, _⟩ | ⟨hu, lt⟩)
      · exact ⟨hu, hn⟩
      · exact ⟨hu, Nat.not_lt_of_ge lt.le⟩
  have eqFilter : ((terms k).filter (fun u => ¬ clusterIndex q u < t)).filter (fun u => clusterIndex q u = t) =
      (terms k).filter (fun u => clusterIndex q u = t) := by
    ext u
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hu, _⟩, he⟩
      exact ⟨hu, he⟩
    · rintro ⟨hu, he⟩
      exact ⟨⟨hu, by rw [he]; exact Nat.lt_irrefl t⟩, he⟩
  have disj : Disjoint ((terms k).filter (fun u => clusterIndex q u = t)) large := by
    rw [Finset.disjoint_left]
    intro u h₁ h₂
    have := (mem_filter.mp h₁).2
    have := (mem_filter.mp h₂).2
    omega
  have identity : 10 ^ (k * r) * (10 ^ (p + g) + b * 10 ^ p + 1) ^ k =
      ∑ u ∈ terms k, coeff 1 b 1 k u * 10 ^ loc u := by
    rw [← one_mul (10 ^ (p + g)), tri_power, mul_sum]
    apply sum_congr rfl
    intro u hu
    have hu' := mem_terms.mp hu
    have ks : u.1 + (k - u.1) = k := by omega
    have same : k * r + place p g u = loc u := by
      unfold loc place clusterIndex offset
      calc
        _ = u.1 * (p + g + r) + u.2 * p + (k - u.1) * r := by
          conv_lhs => rw [← ks]
          ring
        _ = _ := by rw [rel]; ring
    rw [← same, pow_add]
    ring
  have result : 7 ∈ Nat.digits 10 (10 ^ (k * r) * (10 ^ (p + g) + b * 10 ^ p + 1) ^ k) := by
    rw [identity, ← sum_filter_add_sum_filter_not (p := fun u => clusterIndex q u < t),
      split, eqFilter, sum_union disj, mid, eH, pow_add 10 e (j + 1)]
    change 7 ∈ Nat.digits 10 (L + (10 ^ e * cluster b q k r s t m + 10 ^ e * 10 ^ (j + 1) * H))
    rw [show L + (10 ^ e * cluster b q k r s t m + 10 ^ e * 10 ^ (j + 1) * H) =
      L + 10 ^ e * (cluster b q k r s t m + 10 ^ (j + 1) * H) by ring]
    exact digit_window Llt hit
  have h := (append_block (x := 0) (d := k * r) (u := (10 ^ (p + g) + b * 10 ^ p + 1) ^ k)
      (by positivity)).mp (by simpa only [zero_add] using result)
  simpa using h

/-- Power, slope, starting offset, and digit position of each nearby witness. -/
private def nearbyTable : Array (ℕ × ℕ × ℕ × ℕ) :=
  #[
    (4, 4, 0, 1), (4, 4, 0, 1), (4, 3, 0, 1), (7, 2, 6, 0), (7, 2, 0, 2), (7, 2, 12, 0), (7, 2, 0, 3), (7, 2, 18, 0), (7, 2, 0, 4),
    (7, 2, 24, 0), (7, 2, 0, 5), (7, 2, 30, 0), (7, 12, 30, 6), (7, 2, 36, 0), (7, 12, 35, 7), (7, 2, 42, 0), (7, 12, 40, 8), (7, 2, 48, 0),
    (7, 12, 45, 9), (7, 2, 54, 0), (7, 12, 50, 10), (7, 2, 60, 0), (5, 6, 0, 1), (5, 6, 0, 1), (7, 18, 6, 0), (7, 3, 6, 0), (7, 18, 12, 0),
    (7, 3, 12, 0), (7, 18, 18, 0), (7, 3, 18, 0), (7, 18, 24, 0), (7, 3, 24, 0), (7, 18, 30, 0), (7, 3, 30, 0), (7, 18, 36, 0), (7, 3, 36, 0),
    (7, 18, 42, 0), (7, 3, 42, 0), (7, 18, 48, 0), (7, 3, 48, 0), (7, 18, 54, 0), (7, 3, 54, 0), (7, 18, 60, 0), (7, 3, 60, 0), (7, 24, 0, 0),
    (7, 24, 0, 0), (7, 24, 6, 0), (7, 24, 1, 0), (7, 24, 12, 0), (7, 24, 2, 0), (7, 24, 18, 0), (7, 24, 3, 0), (7, 24, 24, 0), (7, 24, 4, 0),
    (7, 24, 30, 0), (7, 24, 5, 0), (7, 24, 36, 0), (7, 24, 6, 0), (7, 24, 42, 0), (7, 24, 7, 0), (7, 24, 48, 0), (7, 24, 8, 0), (7, 24, 54, 0),
    (7, 24, 9, 0), (7, 24, 60, 0), (7, 24, 10, 0), (7, 30, 0, 0), (7, 30, 0, 0), (7, 30, 6, 0), (7, 30, 1, 0), (7, 30, 12, 0), (7, 30, 2, 0),
    (7, 30, 18, 0), (7, 30, 3, 0), (7, 30, 24, 0), (7, 30, 4, 0), (7, 30, 30, 0), (7, 30, 5, 0), (7, 30, 36, 0), (7, 30, 6, 0), (7, 30, 42, 0),
    (7, 30, 7, 0), (7, 30, 48, 0), (7, 30, 8, 0), (7, 30, 54, 0), (7, 30, 9, 0), (7, 30, 60, 0), (7, 30, 10, 0), (7, 36, 0, 0), (7, 36, 0, 0),
    (7, 36, 6, 0), (7, 36, 1, 0), (7, 36, 12, 0), (7, 36, 2, 0), (7, 36, 18, 0), (7, 36, 3, 0), (7, 36, 24, 0), (7, 36, 4, 0), (7, 36, 30, 0),
    (7, 36, 5, 0), (7, 36, 36, 0), (7, 36, 6, 0), (7, 36, 42, 0), (7, 36, 7, 0), (7, 36, 48, 0), (7, 36, 8, 0), (7, 36, 54, 0), (7, 36, 9, 0),
    (7, 36, 60, 0), (7, 36, 10, 0), (7, 42, 0, 0), (7, 42, 0, 0), (7, 42, 6, 0), (7, 42, 1, 0), (7, 42, 12, 0), (7, 42, 2, 0), (7, 42, 18, 0),
    (7, 42, 3, 0), (7, 42, 24, 0), (7, 42, 4, 0), (7, 42, 30, 0), (7, 42, 5, 0), (7, 42, 36, 0), (7, 42, 6, 0), (7, 42, 42, 0), (7, 42, 7, 0),
    (7, 42, 48, 0), (7, 42, 8, 0), (7, 42, 54, 0), (7, 42, 9, 0), (7, 42, 60, 0), (7, 42, 10, 0), (5, 3, 0, 2), (5, 3, 0, 2), (3, 2, 0, 1),
    (7, 2, 6, 0), (4, 4, 0, 4), (7, 2, 12, 0), (7, 2, 0, 3), (7, 2, 18, 0), (7, 2, 0, 4), (7, 2, 24, 0), (7, 2, 0, 5), (7, 2, 30, 0),
    (7, 12, 30, 6), (7, 2, 36, 0), (7, 12, 35, 7), (7, 2, 42, 0), (7, 12, 40, 8), (7, 2, 48, 0), (7, 12, 45, 9), (7, 2, 54, 0), (7, 12, 50, 10),
    (7, 2, 60, 0), (3, 3, 0, 0), (3, 3, 0, 0), (7, 18, 6, 0), (5, 5, 4, 2), (7, 18, 12, 0), (7, 3, 12, 0), (7, 18, 18, 0), (7, 3, 18, 0),
    (7, 18, 24, 0), (7, 3, 24, 0), (7, 18, 30, 0), (7, 3, 30, 0), (7, 18, 36, 0), (7, 3, 36, 0), (7, 18, 42, 0), (7, 3, 42, 0), (7, 18, 48, 0),
    (7, 3, 48, 0), (7, 18, 54, 0), (7, 3, 54, 0), (7, 18, 60, 0), (7, 3, 60, 0), (7, 24, 0, 0), (7, 24, 0, 0), (7, 24, 6, 0), (7, 24, 1, 0),
    (7, 24, 12, 0), (7, 24, 2, 0), (7, 24, 18, 0), (7, 24, 3, 0), (7, 24, 24, 0), (7, 24, 4, 0), (7, 24, 30, 0), (7, 24, 5, 0), (7, 24, 36, 0),
    (7, 24, 6, 0), (7, 24, 42, 0), (7, 24, 7, 0), (7, 24, 48, 0), (7, 24, 8, 0), (7, 24, 54, 0), (7, 24, 9, 0), (7, 24, 60, 0), (7, 24, 10, 0),
    (7, 30, 0, 0), (7, 30, 0, 0), (7, 30, 6, 0), (7, 30, 1, 0), (7, 30, 12, 0), (7, 30, 2, 0), (7, 30, 18, 0), (7, 30, 3, 0), (7, 30, 24, 0),
    (7, 30, 4, 0), (7, 30, 30, 0), (7, 30, 5, 0), (7, 30, 36, 0), (7, 30, 6, 0), (7, 30, 42, 0), (7, 30, 7, 0), (7, 30, 48, 0), (7, 30, 8, 0),
    (7, 30, 54, 0), (7, 30, 9, 0), (7, 30, 60, 0), (7, 30, 10, 0), (7, 36, 0, 0), (7, 36, 0, 0), (7, 36, 6, 0), (7, 36, 1, 0), (7, 36, 12, 0),
    (7, 36, 2, 0), (7, 36, 18, 0), (7, 36, 3, 0), (7, 36, 24, 0), (7, 36, 4, 0), (7, 36, 30, 0), (7, 36, 5, 0), (7, 36, 36, 0), (7, 36, 6, 0),
    (7, 36, 42, 0), (7, 36, 7, 0), (7, 36, 48, 0), (7, 36, 8, 0), (7, 36, 54, 0), (7, 36, 9, 0), (7, 36, 60, 0), (7, 36, 10, 0), (7, 42, 0, 0),
    (7, 42, 0, 0), (7, 42, 6, 0), (7, 42, 1, 0), (7, 42, 12, 0), (7, 42, 2, 0), (7, 42, 18, 0), (7, 42, 3, 0), (7, 42, 24, 0), (7, 42, 4, 0),
    (7, 42, 30, 0), (7, 42, 5, 0), (7, 42, 36, 0), (7, 42, 6, 0), (7, 42, 42, 0), (7, 42, 7, 0), (7, 42, 48, 0), (7, 42, 8, 0), (7, 42, 54, 0),
    (7, 42, 9, 0), (7, 42, 60, 0), (7, 42, 10, 0)
  ]

private def nearby (b : Fin 2) (q : Fin 6) (d : Fin 11) (side : Bool) : ℕ × ℕ × ℕ × ℕ :=
  nearbyTable[((b.val * 6 + q.val) * 11 + d.val) * 2 + side.toNat]?.getD (0, 0, 0, 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem nearby_certificate : ∀ (b : Fin 2) (q : Fin 6) (d : Fin 11) (side : Bool),
    let (k, t, m, j) := nearby b q d side
    let r := if side then d.val else 0
    let s := if side then 0 else d.val
    ValidCluster (2 + 2 * b.val) (q.val + 2) r s k t m j := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem near_hits {b p g q r s : ℕ} (hb : b = 2 ∨ b = 4) (hp : 16 ≤ p)
    (hq : 2 ≤ q ∧ q ≤ 7) (hr : r ≤ 10) (hs : s ≤ 10) (hzero : r = 0 ∨ s = 0)
    (relation : p + g + r = q * p + s) :
    ∃ k ≤ 14, 7 ∈ Nat.digits 10 ((10 ^ (p + g) + b * 10 ^ p + 1) ^ k) := by
  let bi : Fin 2 := ⟨(b - 2) / 2, by omega⟩
  let qi : Fin 6 := ⟨q - 2, by omega⟩
  let di : Fin 11 := ⟨r + s, by omega⟩
  let side := decide (r ≠ 0)
  have be : 2 + 2 * bi.val = b := by dsimp [bi]; omega
  have qe : qi.val + 2 = q := by dsimp [qi]; omega
  have re : (if side then di.val else 0) = r := by
    dsimp [side, di]
    split <;> simp_all <;> omega
  have se : (if side then 0 else di.val) = s := by
    dsimp [side, di]
    split <;> simp_all <;> omega
  have h := nearby_certificate bi qi di side
  rcases hw : nearby bi qi di side with ⟨k, t, m, j⟩
  rw [hw] at h
  have hv : ValidCluster b q r s k t m j := by simpa only [be, qe, re, se] using h
  exact ⟨k, by have := hv.1; omega, cluster_hit hp (by omega) relation hv⟩


private theorem middle_hits {b p g : ℕ} (hb : b = 2 ∨ b = 4) (hp : 16 ≤ p) (hg : 16 ≤ g) :
    ∃ k ≤ 14, 7 ∈ Nat.digits 10 ((10 ^ (p + g) + b * 10 ^ p + 1) ^ k) := by
  by_cases separated : ∀ j ≤ 7, j * p + 11 ≤ p + g ∨ p + g + 11 ≤ j * p
  · refine ⟨7, by decide, ?_⟩
    rw [← one_mul (10 ^ (p + g)), tri_power]
    apply isolated (terms 7) _ _ (u := ⟨1, 0⟩) (w := 11) (mem_terms.mpr (by decide))
    · have eq := tri_power 1 b 1 0 0 7
      simp [place] at eq
      rw [← eq]
      exact (Nat.pow_le_pow_left (by omega : 1 + b + 1 ≤ 6) 7).trans_lt (by decide)
    · intro u hu hne
      have hu' := mem_terms.mp hu
      obtain ⟨i, j⟩ := u
      change i + j ≤ 7 at hu'
      simp only [place, one_mul, zero_mul, add_zero]
      by_cases hi : i = 0
      · subst i
        simpa using separated j (by omega)
      · right
        by_cases he : i = 1
        · subst i
          have hj : 0 < j := by
            by_contra! h
            have hj₀ : j = 0 := by omega
            exact hne (Sigma.ext rfl (heq_of_eq hj₀))
          have := Nat.le_mul_of_pos_left p hj
          omega
        · have := Nat.mul_le_mul_right (p + g) (show 2 ≤ i by omega)
          omega
    · norm_num [coeff, Nat.choose_one_right]
  · push Not at separated
    obtain ⟨q, hq, less, more⟩ := separated
    have qmin : 2 ≤ q := by
      by_contra! h
      have hq' := Nat.mul_le_mul_right p (show q ≤ 1 by omega)
      omega
    let r := q * p - (p + g)
    let s := p + g - q * p
    have hzero : r = 0 ∨ s = 0 := by dsimp [r, s]; omega
    exact near_hits hb hp ⟨qmin, hq⟩ (by dsimp [r]; omega) (by dsimp [s]; omega)
      hzero (by dsimp [s, r]; omega)

private theorem large_hits (a b c p g : ℕ) (ha : a ∈ Finset.Icc 1 9)
    (hb : b ∈ Finset.Icc 1 9) (hc : c ∈ Finset.Icc 1 9)
    (hp : 16 ≤ p) (hg : 16 ≤ g) :
    ∃ k ≤ 14, 7 ∈ Nat.digits 10 ((a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k) := by
  simp only [mem_Icc] at ha hb hc
  let a' : Fin 9 := ⟨a - 1, by omega⟩
  let b' : Fin 9 := ⟨b - 1, by omega⟩
  let c' : Fin 9 := ⟨c - 1, by omega⟩
  rcases end_certificate a' b' c' with special | ends
  · have ea : a = 1 := by dsimp [a'] at special; omega
    have ec : c = 1 := by dsimp [c'] at special; omega
    have eb : b = 2 ∨ b = 4 := by dsimp [b'] at special; omega
    simpa [ea, ec] using middle_hits eb hp hg
  · obtain ⟨k, budget, hit⟩ := ends
    have ea : a'.val + 1 = a := by dsimp [a']; omega
    have eb : b'.val + 1 = b := by dsimp [b']; omega
    have ec : c'.val + 1 = c := by dsimp [c']; omega
    exact ⟨k.val + 1, by have := k.isLt; omega,
      end_hits hp hg (by omega) (by simpa only [← ea, ← eb, ← ec,
        show a'.val + 1 + (b'.val + 1) + (c'.val + 1) = a'.val + b'.val + c'.val + 3 by omega] using budget)
        (by simpa only [ea, eb, ec] using hit)⟩


/-- Each packed entry records a power, a term, a digit, and a sufficient gap. -/
private def trailingTable : ℕ → Array ℕ
  | 1 => #[
      33666, 65923, 386, 65923, 33154, 33410, 130, 33282, 66435, 13188, 99204, 386, 33026, 37252, 33026, 130, 65795, 4484, 65923, 33282, 386, 41605, 33154, 33410,
      130, 33154, 33666, 66051, 65795, 386, 39429, 35205, 33410, 130, 33666, 98692, 99076, 65795, 386, 98692, 33154, 33410, 130, 66179, 33154, 65795, 131589, 386,
      66307, 131461, 33410, 130, 33282, 65795, 32898, 32898, 32898, 32898, 32898, 32898, 130, 32898, 32898, 66051, 33282, 386, 65923, 98564, 33410, 130, 33154, 98564,
      33154, 131461, 386, 131589, 33154, 33410, 130, 33666, 131461, 33666, 65923, 386, 65923, 33154, 33410, 130, 33282, 35075, 39429, 99204, 386, 33026, 67973, 33026,
      130, 65795, 98820, 65923, 33282, 386, 74373, 33154, 33410, 130, 33154, 33666, 66051, 65795, 386, 35076, 164614, 33410, 130, 33666, 98692, 99076, 65795, 386,
      98692, 33154, 33410, 130, 66179, 33154, 65795, 70021, 386, 66307, 131461, 33410, 130, 33282, 65795, 32898, 32898, 32898, 32898, 32898, 32898, 130, 32898, 32898,
      66051, 33282, 386, 65923, 98564, 33410, 130, 33154, 98564, 33154, 131461, 386, 35076, 33154, 33410, 130, 33666, 131461, 33666, 35075, 386, 65923, 33154, 33410,
      130, 33282, 6531, 6531, 6531, 386, 33026, 6531, 33026, 130, 65795, 35075, 65923, 33282, 386, 6531, 33154, 33410, 130, 33154, 33666, 66051, 65795, 386,
      6532, 35076, 33410, 130, 33666, 98692, 6532, 65795, 386, 98692, 33154, 33410, 130, 66179, 33154, 65795, 35076, 386, 66307, 6532, 33410, 130, 33282, 65795,
      32898, 32898, 32898, 32898, 32898, 32898, 130, 32898, 32898, 66051, 33282, 386, 65923, 98564, 33410, 130, 33154, 98564, 33154, 6532, 386, 6532, 33154, 33410,
      130, 33666, 6532, 33666, 65923, 386, 65923, 33154, 33410, 130, 33282, 66435, 39429, 35075, 386, 33026, 100741, 33026, 130, 65795, 98820, 65923, 33282, 386,
      35076, 33154, 33410, 130, 33154, 33666, 66051, 65795, 386, 164358, 164614, 33410, 130, 33666, 98692, 99076, 65795, 386, 98692, 33154, 33410, 130, 66179, 33154,
      65795, 37253, 386, 66307, 131461, 33410, 130, 33282, 65795, 32898, 32898, 32898, 32898, 32898, 32898, 130, 32898, 32898, 66051, 33282, 386, 65923, 98564, 33410,
      130, 33154, 98564, 33154, 67844, 386, 67844, 33154, 33410, 130, 33666, 67844, 33666, 65923, 386, 65923, 33154, 33410, 130, 33282, 66435, 37252, 99204, 386,
      33026, 37252, 33026, 130, 65795, 98820, 65923, 33282, 386, 100741, 33154, 33410, 130, 33154, 33666, 66051, 65795, 386, 164358, 35205, 33410, 130, 33666, 98692,
      99076, 65795, 386, 98692, 33154, 33410, 130, 66179, 33154, 65795, 131589, 386, 66307, 131461, 33410, 130, 33282, 65795, 32898, 32898, 32898, 32898, 32898, 32898,
      130, 32898, 32898, 66051, 33282, 386, 65923, 98564, 33410, 130, 33154, 98564, 33154, 131461, 386, 131589, 33154, 33410, 130, 33666, 131461, 33666, 65923, 386,
      65923, 33154, 33410, 130, 33282, 66435, 100740, 37252, 386, 33026, 70021, 33026, 130, 65795, 98820, 35075, 33282, 386, 37253, 33154, 33410, 130, 33154, 33666,
      66051, 65795, 386, 70021, 43654, 33410, 130, 33666, 98692, 99076, 65795, 386, 98692, 33154, 33410, 130, 66179, 33154, 65795, 67844, 386, 66307, 67844, 33410,
      130, 33282, 65795, 32898, 32898, 32898, 32898, 32898, 32898, 130, 32898, 32898, 66051, 33282, 386, 65923, 98564, 33410, 130, 33154, 98564, 33154, 131461, 386,
      131589, 33154, 33410, 130, 33666, 131461, 2178, 2178, 2178, 2178, 2178, 2178, 130, 2178, 2178, 2178, 2178, 2178, 2178, 2178, 2178, 130, 2178, 2178,
      2178, 2178, 2178, 2178, 2178, 2178, 130, 2178, 2178, 2178, 2178, 2178, 2178, 2178, 2178, 130, 2178, 2178, 2178, 2178, 2178, 2178, 2178, 2178,
      130, 2178, 2178, 2178, 2178, 2178, 2178, 2178, 2178, 130, 2178, 2178, 32898, 32898, 32898, 32898, 32898, 32898, 130, 32898, 32898, 2178, 2178, 2178,
      2178, 2178, 2178, 130, 2178, 2178, 2178, 2178, 2178, 2178, 2178, 2178, 130, 2178, 2178, 33666, 65923, 386, 65923, 33154, 33410, 130, 33282, 66435,
      76422, 99204, 386, 33026, 164486, 33026, 130, 65795, 98820, 65923, 33282, 386, 67973, 33154, 33410, 130, 33154, 33666, 66051, 65795, 386, 67844, 67844, 33410,
      130, 33666, 67844, 99076, 65795, 386, 98692, 33154, 33410, 130, 66179, 33154, 65795, 131589, 386, 66307, 131461, 33410, 130, 33282, 65795, 32898, 32898, 32898,
      32898, 32898, 32898, 130, 32898, 32898, 66051, 33282, 386, 65923, 98564, 33410, 130, 33154, 98564, 33154, 35076, 386, 131589, 33154, 33410, 130, 33666, 131461,
      33666, 65923, 386, 65923, 33154, 33410, 130, 33282, 66435, 35075, 72068, 386, 33026, 72068, 33026, 130, 65795, 72068, 65923, 33282, 386, 72068, 33154, 33410,
      130, 33154, 33666, 66051, 65795, 386, 67844, 35205, 33410, 130, 33666, 98692, 99076, 65795, 386, 35076, 33154, 33410, 130, 66179, 33154, 65795, 72069, 386,
      66307, 35076, 33410, 130, 33282, 65795, 32898, 32898, 32898, 32898, 32898, 32898, 130, 32898, 32898, 66051, 33282, 386, 65923, 98564, 33410, 130, 33154, 98564,
      33154, 131461, 386, 72069, 33154, 33410, 130, 33666, 67844
    ]
  | 2 => #[
      66435, 164742, 387, 66563, 98692, 33411, 131, 65923, 4485, 13190, 66435, 387, 66435, 164614, 33411, 131, 66179, 66051, 131461, 99076, 387, 98820, 131461, 33411,
      131, 66179, 4486, 13191, 131845, 387, 132101, 197383, 33411, 131, 66179, 66435, 164230, 166281, 387, 131845, 98692, 33411, 131, 66179, 66563, 196999, 98692, 387,
      66563, 131717, 33411, 131, 65923, 99076, 65667, 65667, 65667, 65667, 65667, 65667, 131, 65667, 65667, 13192, 164614, 387, 164230, 131973, 33411, 131, 66179, 131461,
      65923, 131461, 387, 98564, 98692, 33411, 131, 66179, 4487, 66435, 164742, 387, 66563, 98692, 33411, 131, 65923, 74374, 43914, 66435, 387, 66435, 164614, 33411,
      131, 66179, 66051, 131461, 99076, 387, 98820, 131461, 33411, 131, 66179, 70022, 142088, 131845, 387, 132101, 197383, 33411, 131, 66179, 66435, 164230, 328459, 387,
      131845, 98692, 33411, 131, 66179, 66563, 196999, 98692, 387, 66563, 131717, 33411, 131, 65923, 99076, 65667, 65667, 65667, 65667, 65667, 65667, 131, 65667, 65667,
      76553, 164614, 387, 164230, 131973, 33411, 131, 66179, 131461, 65923, 131461, 387, 98564, 98692, 33411, 131, 66179, 74376, 66435, 6532, 387, 66563, 98692, 33411,
      131, 65923, 6532, 6532, 66435, 387, 66435, 6532, 33411, 131, 66179, 66051, 6532, 6532, 387, 6532, 6532, 33411, 131, 66179, 6532, 6533, 6533, 387,
      6533, 6533, 33411, 131, 66179, 66435, 6533, 6533, 387, 6533, 98692, 33411, 131, 66179, 66563, 6533, 98692, 387, 66563, 6533, 33411, 131, 65923, 99076,
      65667, 65667, 65667, 65667, 65667, 65667, 131, 65667, 65667, 6533, 6533, 387, 6533, 6533, 33411, 131, 66179, 131461, 65923, 131461, 387, 98564, 98692, 33411,
      131, 66179, 6533, 66435, 164742, 387, 66563, 98692, 33411, 131, 65923, 35077, 107144, 66435, 387, 66435, 164614, 33411, 131, 66179, 66051, 131461, 99076, 387,
      98820, 131461, 33411, 131, 66179, 35077, 76553, 131845, 387, 132101, 197383, 33411, 131, 66179, 66435, 164230, 328459, 387, 131845, 98692, 33411, 131, 66179, 66563,
      196999, 98692, 387, 66563, 131717, 33411, 131, 65923, 99076, 65667, 65667, 65667, 65667, 65667, 65667, 131, 65667, 65667, 199049, 164614, 387, 164230, 131973, 33411,
      131, 66179, 131461, 65923, 131461, 387, 98564, 98692, 33411, 131, 66179, 35078, 66435, 102790, 387, 66563, 98692, 33411, 131, 65923, 37254, 37254, 66435, 387,
      66435, 37254, 33411, 131, 66179, 66051, 131461, 99076, 387, 98820, 131461, 33411, 131, 66179, 37255, 37255, 131845, 387, 132101, 37255, 33411, 131, 66179, 66435,
      164230, 102791, 387, 131845, 98692, 33411, 131, 66179, 66563, 196999, 98692, 387, 66563, 131717, 33411, 131, 65923, 99076, 65667, 65667, 65667, 65667, 65667, 65667,
      131, 65667, 65667, 37255, 164614, 387, 164230, 131973, 33411, 131, 66179, 131461, 65923, 131461, 387, 98564, 98692, 33411, 131, 66179, 37256, 66435, 43654, 387,
      66563, 98692, 33411, 131, 65923, 37254, 70022, 66435, 387, 66435, 164614, 33411, 131, 66179, 66051, 131461, 99076, 387, 98820, 131461, 33411, 131, 66179, 67845,
      43655, 131845, 387, 132101, 70023, 33411, 131, 66179, 66435, 164230, 43655, 387, 131845, 98692, 33411, 131, 66179, 66563, 100614, 98692, 387, 66563, 131717, 33411,
      131, 65923, 99076, 65667, 65667, 65667, 65667, 65667, 65667, 131, 65667, 65667, 43655, 164614, 387, 164230, 131973, 33411, 131, 66179, 131461, 65923, 131461, 387,
      98564, 98692, 33411, 131, 66179, 43655, 2179, 2179, 2179, 2179, 2179, 2179, 131, 2179, 2179, 2179, 2179, 2179, 2179, 2179, 2179, 131, 2179, 2179,
      2179, 2179, 2179, 2179, 2179, 2179, 131, 2179, 2179, 2179, 2179, 2179, 2179, 2179, 2179, 131, 2179, 2179, 2179, 2179, 2179, 2179, 2179, 2179,
      131, 2179, 2179, 2179, 2179, 2179, 2179, 2179, 2179, 131, 2179, 2179, 65667, 65667, 65667, 65667, 65667, 65667, 131, 65667, 65667, 2179, 2179, 2179,
      2179, 2179, 2179, 131, 2179, 2179, 2179, 2179, 2179, 2179, 2179, 2179, 131, 2179, 2179, 66435, 164742, 387, 66563, 98692, 33411, 131, 65923, 67845,
      76423, 66435, 387, 66435, 164614, 33411, 131, 66179, 66051, 131461, 99076, 387, 98820, 131461, 33411, 131, 66179, 76423, 135559, 131845, 387, 132101, 70023, 33411,
      131, 66179, 66435, 164230, 76424, 387, 131845, 98692, 33411, 131, 66179, 66563, 196999, 98692, 387, 66563, 131717, 33411, 131, 65923, 99076, 65667, 65667, 65667,
      65667, 65667, 65667, 131, 65667, 65667, 70024, 164614, 387, 164230, 131973, 33411, 131, 66179, 131461, 65923, 131461, 387, 98564, 98692, 33411, 131, 66179, 135560,
      66435, 72069, 387, 66563, 98692, 33411, 131, 65923, 72069, 72069, 66435, 387, 66435, 72069, 33411, 131, 66179, 66051, 131461, 99076, 387, 98820, 131461, 33411,
      131, 66179, 72069, 72069, 72069, 387, 72069, 72069, 33411, 131, 66179, 66435, 164230, 72070, 387, 131845, 98692, 33411, 131, 66179, 66563, 72070, 98692, 387,
      66563, 131717, 33411, 131, 65923, 99076, 65667, 65667, 65667, 65667, 65667, 65667, 131, 65667, 65667, 72070, 72070, 387, 35078, 131973, 33411, 131, 66179, 131461,
      65923, 131461, 387, 98564, 98692, 33411, 131, 66179, 72070
    ]
  | 3 => #[
      99204, 230280, 388, 99332, 131461, 33412, 132, 66180, 65924, 13192, 230408, 388, 230152, 197383, 33412, 132, 66180, 65924, 196999, 131845, 388, 164358, 131717, 33412,
      132, 66180, 65924, 13193, 164614, 388, 164742, 131973, 98820, 132, 66180, 65924, 229768, 231820, 388, 131973, 131461, 33412, 132, 66180, 65924, 263049, 131461, 388,
      99332, 164486, 33412, 132, 66180, 65924, 98436, 98436, 98436, 98436, 98436, 98436, 132, 98436, 98436, 263177, 295434, 388, 230024, 131973, 33412, 132, 66180, 65924,
      98692, 164486, 388, 131333, 131461, 98820, 132, 66180, 65924, 99204, 230280, 388, 99332, 131461, 33412, 132, 66180, 65924, 43917, 230408, 388, 230152, 197383, 33412,
      132, 66180, 65924, 196999, 131845, 388, 164358, 131717, 33412, 132, 66180, 65924, 174858, 164614, 388, 164742, 131973, 98820, 132, 66180, 65924, 229768, 426894, 388,
      131973, 131461, 33412, 132, 66180, 65924, 135561, 131461, 388, 99332, 164486, 33412, 132, 66180, 65924, 98436, 98436, 98436, 98436, 98436, 98436, 132, 98436, 98436,
      263177, 295434, 388, 230024, 131973, 33412, 132, 66180, 65924, 98692, 164486, 388, 131333, 131461, 98820, 132, 66180, 65924, 99204, 6533, 388, 99332, 131461, 33412,
      132, 66180, 65924, 6533, 6533, 388, 6533, 6533, 33412, 132, 66180, 65924, 6533, 6533, 388, 6533, 6533, 33412, 132, 66180, 65924, 6534, 6534, 388,
      6534, 131973, 98820, 132, 66180, 65924, 6534, 6534, 388, 131973, 131461, 33412, 132, 66180, 65924, 6534, 131461, 388, 99332, 6534, 33412, 132, 66180, 65924,
      98436, 98436, 98436, 98436, 98436, 98436, 132, 98436, 98436, 6534, 6534, 388, 6534, 131973, 33412, 132, 66180, 65924, 98692, 6534, 388, 131333, 131461, 98820,
      132, 66180, 65924, 99204, 230280, 388, 99332, 131461, 33412, 132, 66180, 65924, 45963, 230408, 388, 230152, 197383, 33412, 132, 66180, 65924, 196999, 131845, 388,
      164358, 131717, 33412, 132, 66180, 65924, 45964, 164614, 388, 164742, 131973, 98820, 132, 66180, 65924, 229768, 174859, 388, 131973, 131461, 33412, 132, 66180, 65924,
      263049, 131461, 388, 99332, 164486, 33412, 132, 66180, 65924, 98436, 98436, 98436, 98436, 98436, 98436, 132, 98436, 98436, 263177, 295434, 388, 230024, 131973, 33412,
      132, 66180, 65924, 98692, 164486, 388, 131333, 131461, 98820, 132, 66180, 65924, 99204, 135560, 388, 99332, 131461, 33412, 132, 66180, 65924, 37256, 230408, 388,
      230152, 197383, 33412, 132, 66180, 65924, 196999, 131845, 388, 164358, 131717, 33412, 132, 66180, 65924, 37257, 164614, 388, 164742, 131973, 98820, 132, 66180, 65924,
      229768, 135561, 388, 131973, 131461, 33412, 132, 66180, 65924, 37257, 131461, 388, 99332, 164486, 33412, 132, 66180, 65924, 98436, 98436, 98436, 98436, 98436, 98436,
      132, 98436, 98436, 37257, 146313, 388, 230024, 131973, 33412, 132, 66180, 65924, 98692, 164486, 388, 131333, 131461, 98820, 132, 66180, 65924, 99204, 43655, 388,
      99332, 131461, 33412, 132, 66180, 65924, 43656, 43656, 388, 43656, 197383, 33412, 132, 66180, 65924, 196999, 131845, 388, 164358, 131717, 33412, 132, 66180, 65924,
      43656, 164614, 388, 164742, 131973, 98820, 132, 66180, 65924, 229768, 43656, 388, 131973, 131461, 33412, 132, 66180, 65924, 133384, 131461, 388, 99332, 164486, 33412,
      132, 66180, 65924, 98436, 98436, 98436, 98436, 98436, 98436, 132, 98436, 98436, 43656, 43656, 388, 230024, 131973, 33412, 132, 66180, 65924, 98692, 164486, 388,
      131333, 131461, 98820, 132, 66180, 65924, 2180, 2180, 2180, 2180, 2180, 2180, 132, 2180, 2180, 2180, 2180, 2180, 2180, 2180, 2180, 132, 2180, 2180,
      2180, 2180, 2180, 2180, 2180, 2180, 132, 2180, 2180, 2180, 2180, 2180, 2180, 2180, 2180, 132, 2180, 2180, 2180, 2180, 2180, 2180, 2180, 2180,
      132, 2180, 2180, 2180, 2180, 2180, 2180, 2180, 2180, 132, 2180, 2180, 98436, 98436, 98436, 98436, 98436, 98436, 132, 98436, 98436, 2180, 2180, 2180,
      2180, 2180, 2180, 132, 2180, 2180, 2180, 2180, 2180, 2180, 2180, 2180, 132, 2180, 2180, 99204, 76424, 388, 99332, 131461, 33412, 132, 66180, 65924,
      76424, 76424, 388, 70024, 197383, 33412, 132, 66180, 65924, 196999, 131845, 388, 164358, 131717, 33412, 132, 66180, 65924, 76424, 164614, 388, 164742, 131973, 98820,
      132, 66180, 65924, 229768, 76425, 388, 131973, 131461, 33412, 132, 66180, 65924, 76425, 131461, 388, 99332, 164486, 33412, 132, 66180, 65924, 98436, 98436, 98436,
      98436, 98436, 98436, 132, 98436, 98436, 76425, 76425, 388, 230024, 131973, 33412, 132, 66180, 65924, 98692, 164486, 388, 131333, 131461, 98820, 132, 66180, 65924,
      99204, 72070, 388, 99332, 131461, 33412, 132, 66180, 65924, 72070, 72070, 388, 72070, 72070, 33412, 132, 66180, 65924, 72070, 131845, 388, 72070, 131717, 33412,
      132, 66180, 65924, 72070, 72070, 388, 72070, 131973, 98820, 132, 66180, 65924, 72071, 72071, 388, 131973, 131461, 33412, 132, 66180, 65924, 72071, 131461, 388,
      99332, 164486, 33412, 132, 66180, 65924, 98436, 98436, 98436, 98436, 98436, 98436, 132, 98436, 98436, 72071, 72071, 388, 72071, 131973, 33412, 132, 66180, 65924,
      98692, 164486, 388, 131333, 131461, 98820, 132, 66180, 65924
    ]
  | 4 => #[
      131973, 295818, 389, 164742, 164230, 33413, 133, 66181, 65925, 13194, 361484, 389, 230280, 131973, 33413, 133, 66181, 65925, 262537, 164614, 389, 131973, 164486, 33413,
      133, 66181, 65925, 13195, 197383, 389, 164614, 131973, 33413, 133, 66181, 65925, 295306, 297359, 389, 197383, 164230, 33413, 133, 66181, 65925, 328587, 164230, 389,
      230024, 131973, 33413, 133, 66181, 65925, 131205, 131205, 131205, 131205, 131205, 131205, 133, 131205, 131205, 328715, 459663, 389, 131973, 131973, 33413, 133, 66181, 65925,
      131461, 197255, 389, 164102, 164230, 33413, 133, 66181, 65925, 131973, 295818, 389, 164742, 164230, 33413, 133, 66181, 65925, 43920, 361484, 389, 230280, 131973, 33413,
      133, 66181, 65925, 262537, 164614, 389, 131973, 164486, 33413, 133, 66181, 65925, 207628, 197383, 389, 164614, 131973, 33413, 133, 66181, 65925, 295306, 525201, 389,
      197383, 164230, 33413, 133, 66181, 65925, 168331, 164230, 389, 230024, 131973, 33413, 133, 66181, 65925, 131205, 131205, 131205, 131205, 131205, 131205, 133, 131205, 131205,
      328715, 459663, 389, 131973, 131973, 33413, 133, 66181, 65925, 131461, 197255, 389, 164102, 164230, 33413, 133, 66181, 65925, 131973, 6534, 389, 6534, 164230, 33413,
      133, 66181, 65925, 6534, 6534, 389, 6534, 131973, 33413, 133, 66181, 65925, 6534, 6534, 389, 131973, 6534, 33413, 133, 66181, 65925, 6535, 6535, 389,
      164614, 131973, 33413, 133, 66181, 65925, 6535, 6535, 389, 6535, 164230, 33413, 133, 66181, 65925, 6535, 164230, 389, 6535, 131973, 33413, 133, 66181, 65925,
      131205, 131205, 131205, 131205, 131205, 131205, 133, 131205, 131205, 6535, 6535, 389, 131973, 131973, 33413, 133, 66181, 65925, 131461, 6535, 389, 164102, 164230, 33413,
      133, 66181, 65925, 131973, 295818, 389, 164742, 164230, 33413, 133, 66181, 65925, 45965, 361484, 389, 230280, 131973, 33413, 133, 66181, 65925, 262537, 164614, 389,
      131973, 164486, 33413, 133, 66181, 65925, 174861, 197383, 389, 164614, 131973, 33413, 133, 66181, 65925, 295306, 207629, 389, 197383, 164230, 33413, 133, 66181, 65925,
      328587, 164230, 389, 230024, 131973, 33413, 133, 66181, 65925, 131205, 131205, 131205, 131205, 131205, 131205, 133, 131205, 131205, 328715, 330127, 389, 131973, 131973, 33413,
      133, 66181, 65925, 131461, 197255, 389, 164102, 164230, 33413, 133, 66181, 65925, 131973, 168330, 389, 164742, 164230, 33413, 133, 66181, 65925, 37258, 146314, 389,
      230280, 131973, 33413, 133, 66181, 65925, 262537, 164614, 389, 131973, 164486, 33413, 133, 66181, 65925, 146314, 197383, 389, 164614, 131973, 33413, 133, 66181, 65925,
      295306, 146314, 389, 197383, 164230, 33413, 133, 66181, 65925, 146314, 164230, 389, 230024, 131973, 33413, 133, 66181, 65925, 131205, 131205, 131205, 131205, 131205, 131205,
      133, 131205, 131205, 146314, 146314, 389, 131973, 131973, 33413, 133, 66181, 65925, 131461, 197255, 389, 164102, 164230, 33413, 133, 66181, 65925, 131973, 43656, 389,
      164742, 164230, 33413, 133, 66181, 65925, 43657, 43657, 389, 230280, 131973, 33413, 133, 66181, 65925, 262537, 164614, 389, 131973, 164486, 33413, 133, 66181, 65925,
      43657, 197383, 389, 164614, 131973, 33413, 133, 66181, 65925, 43657, 43657, 389, 197383, 164230, 33413, 133, 66181, 65925, 43657, 164230, 389, 230024, 131973, 33413,
      133, 66181, 65925, 131205, 131205, 131205, 131205, 131205, 131205, 133, 131205, 131205, 43657, 43657, 389, 131973, 131973, 33413, 133, 66181, 65925, 131461, 197255, 389,
      164102, 164230, 33413, 133, 66181, 65925, 2181, 2181, 2181, 2181, 2181, 2181, 133, 2181, 2181, 2181, 2181, 2181, 2181, 2181, 2181, 133, 2181, 2181,
      2181, 2181, 2181, 2181, 2181, 2181, 133, 2181, 2181, 2181, 2181, 2181, 2181, 2181, 2181, 133, 2181, 2181, 2181, 2181, 2181, 2181, 2181, 2181,
      133, 2181, 2181, 2181, 2181, 2181, 2181, 2181, 2181, 133, 2181, 2181, 131205, 131205, 131205, 131205, 131205, 131205, 133, 131205, 131205, 2181, 2181, 2181,
      2181, 2181, 2181, 133, 2181, 2181, 2181, 2181, 2181, 2181, 2181, 2181, 133, 2181, 2181, 131973, 76425, 389, 164742, 164230, 33413, 133, 66181, 65925,
      76425, 76425, 389, 230280, 131973, 33413, 133, 66181, 65925, 262537, 164614, 389, 131973, 164486, 33413, 133, 66181, 65925, 76425, 197383, 389, 164614, 131973, 33413,
      133, 66181, 65925, 295306, 76426, 389, 197383, 164230, 33413, 133, 66181, 65925, 76426, 164230, 389, 230024, 131973, 33413, 133, 66181, 65925, 131205, 131205, 131205,
      131205, 131205, 131205, 133, 131205, 131205, 76426, 76426, 389, 131973, 131973, 33413, 133, 66181, 65925, 131461, 197255, 389, 164102, 164230, 33413, 133, 66181, 65925,
      131973, 72071, 389, 164742, 164230, 33413, 133, 66181, 65925, 72071, 72071, 389, 72071, 131973, 33413, 133, 66181, 65925, 72071, 164614, 389, 131973, 164486, 33413,
      133, 66181, 65925, 72071, 72071, 389, 164614, 131973, 33413, 133, 66181, 65925, 72072, 72072, 389, 197383, 164230, 33413, 133, 66181, 65925, 72072, 164230, 389,
      72072, 131973, 33413, 133, 66181, 65925, 131205, 131205, 131205, 131205, 131205, 131205, 133, 131205, 131205, 72072, 72072, 389, 131973, 131973, 33413, 133, 66181, 65925,
      131461, 197255, 389, 164102, 164230, 33413, 133, 66181, 65925
    ]
  | 5 => #[
      164742, 361356, 390, 197511, 131974, 33414, 134, 66182, 65926, 13196, 427022, 390, 263049, 131974, 33414, 134, 66182, 65926, 328075, 197383, 390, 229896, 131974, 33414,
      134, 66182, 65926, 13197, 230152, 390, 197383, 131974, 33414, 134, 66182, 65926, 360844, 362898, 390, 230152, 131974, 33414, 134, 66182, 65926, 394125, 196999, 390,
      262793, 131974, 33414, 134, 66182, 65926, 163974, 163974, 163974, 163974, 163974, 163974, 134, 163974, 163974, 394253, 557970, 390, 197511, 131974, 33414, 134, 66182, 65926,
      164230, 230024, 390, 196871, 131974, 33414, 134, 66182, 65926, 164742, 361356, 390, 197511, 131974, 33414, 134, 66182, 65926, 43923, 427022, 390, 263049, 131974, 33414,
      134, 66182, 65926, 328075, 197383, 390, 229896, 131974, 33414, 134, 66182, 65926, 240398, 230152, 390, 197383, 131974, 33414, 134, 66182, 65926, 360844, 623508, 390,
      230152, 131974, 33414, 134, 66182, 65926, 201101, 196999, 390, 262793, 131974, 33414, 134, 66182, 65926, 163974, 163974, 163974, 163974, 163974, 163974, 134, 163974, 163974,
      394253, 557970, 390, 197511, 131974, 33414, 134, 66182, 65926, 164230, 230024, 390, 196871, 131974, 33414, 134, 66182, 65926, 164742, 6535, 390, 6535, 131974, 33414,
      134, 66182, 65926, 6535, 6535, 390, 6535, 131974, 33414, 134, 66182, 65926, 6535, 6535, 390, 6535, 131974, 33414, 134, 66182, 65926, 6536, 6536, 390,
      197383, 131974, 33414, 134, 66182, 65926, 6536, 6536, 390, 6536, 131974, 33414, 134, 66182, 65926, 6536, 196999, 390, 6536, 131974, 33414, 134, 66182, 65926,
      163974, 163974, 163974, 163974, 163974, 163974, 134, 163974, 163974, 6536, 6536, 390, 197511, 131974, 33414, 134, 66182, 65926, 164230, 6536, 390, 196871, 131974, 33414,
      134, 66182, 65926, 164742, 361356, 390, 197511, 131974, 33414, 134, 66182, 65926, 45967, 427022, 390, 263049, 131974, 33414, 134, 66182, 65926, 328075, 197383, 390,
      229896, 131974, 33414, 134, 66182, 65926, 207631, 230152, 390, 197383, 131974, 33414, 134, 66182, 65926, 360844, 240399, 390, 230152, 131974, 33414, 134, 66182, 65926,
      394125, 196999, 390, 262793, 131974, 33414, 134, 66182, 65926, 163974, 163974, 163974, 163974, 163974, 163974, 134, 163974, 163974, 394253, 111505, 390, 197511, 131974, 33414,
      134, 66182, 65926, 164230, 230024, 390, 196871, 131974, 33414, 134, 66182, 65926, 164742, 146315, 390, 197511, 131974, 33414, 134, 66182, 65926, 146315, 146315, 390,
      263049, 131974, 33414, 134, 66182, 65926, 328075, 197383, 390, 229896, 131974, 33414, 134, 66182, 65926, 146315, 230152, 390, 197383, 131974, 33414, 134, 66182, 65926,
      146315, 146315, 390, 230152, 131974, 33414, 134, 66182, 65926, 146315, 196999, 390, 262793, 131974, 33414, 134, 66182, 65926, 163974, 163974, 163974, 163974, 163974, 163974,
      134, 163974, 163974, 146315, 146315, 390, 197511, 131974, 33414, 134, 66182, 65926, 164230, 230024, 390, 196871, 131974, 33414, 134, 66182, 65926, 164742, 43657, 390,
      197511, 131974, 33414, 134, 66182, 65926, 43658, 43658, 390, 263049, 131974, 33414, 134, 66182, 65926, 43658, 197383, 390, 229896, 131974, 33414, 134, 66182, 65926,
      43658, 230152, 390, 197383, 131974, 33414, 134, 66182, 65926, 43658, 43658, 390, 230152, 131974, 33414, 134, 66182, 65926, 43658, 196999, 390, 262793, 131974, 33414,
      134, 66182, 65926, 163974, 163974, 163974, 163974, 163974, 163974, 134, 163974, 163974, 43658, 43658, 390, 197511, 131974, 33414, 134, 66182, 65926, 164230, 230024, 390,
      196871, 131974, 33414, 134, 66182, 65926, 2182, 2182, 2182, 2182, 2182, 2182, 134, 2182, 2182, 2182, 2182, 2182, 2182, 2182, 2182, 134, 2182, 2182,
      2182, 2182, 2182, 2182, 2182, 2182, 134, 2182, 2182, 2182, 2182, 2182, 2182, 2182, 2182, 134, 2182, 2182, 2182, 2182, 2182, 2182, 2182, 2182,
      134, 2182, 2182, 2182, 2182, 2182, 2182, 2182, 2182, 134, 2182, 2182, 163974, 163974, 163974, 163974, 163974, 163974, 134, 163974, 163974, 2182, 2182, 2182,
      2182, 2182, 2182, 134, 2182, 2182, 2182, 2182, 2182, 2182, 2182, 2182, 134, 2182, 2182, 164742, 76426, 390, 197511, 131974, 33414, 134, 66182, 65926,
      76426, 76426, 390, 263049, 131974, 33414, 134, 66182, 65926, 76426, 197383, 390, 229896, 131974, 33414, 134, 66182, 65926, 76426, 230152, 390, 197383, 131974, 33414,
      134, 66182, 65926, 76427, 76427, 390, 230152, 131974, 33414, 134, 66182, 65926, 76427, 196999, 390, 262793, 131974, 33414, 134, 66182, 65926, 163974, 163974, 163974,
      163974, 163974, 163974, 134, 163974, 163974, 76427, 76427, 390, 197511, 131974, 33414, 134, 66182, 65926, 164230, 230024, 390, 196871, 131974, 33414, 134, 66182, 65926,
      164742, 72072, 390, 197511, 131974, 33414, 134, 66182, 65926, 72072, 72072, 390, 72072, 131974, 33414, 134, 66182, 65926, 72072, 197383, 390, 72072, 131974, 33414,
      134, 66182, 65926, 72072, 72072, 390, 197383, 131974, 33414, 134, 66182, 65926, 72073, 72073, 390, 230152, 131974, 33414, 134, 66182, 65926, 72073, 196999, 390,
      72073, 131974, 33414, 134, 66182, 65926, 163974, 163974, 163974, 163974, 163974, 163974, 134, 163974, 163974, 72073, 72073, 390, 197511, 131974, 33414, 134, 66182, 65926,
      164230, 230024, 390, 196871, 131974, 33414, 134, 66182, 65926
    ]
  | 6 => #[
      197511, 426894, 391, 230280, 131975, 33415, 135, 66183, 65927, 13198, 492560, 391, 295818, 131975, 33415, 135, 66183, 65927, 393613, 230152, 391, 262665, 131975, 33415,
      135, 66183, 65927, 13199, 262921, 391, 230152, 131975, 33415, 135, 66183, 65927, 426382, 428437, 391, 262921, 131975, 33415, 135, 66183, 65927, 459663, 229768, 391,
      295562, 131975, 33415, 135, 66183, 65927, 196743, 196743, 196743, 196743, 196743, 196743, 135, 196743, 196743, 459791, 656277, 391, 230280, 131975, 33415, 135, 66183, 65927,
      196999, 262793, 391, 229640, 131975, 33415, 135, 66183, 65927, 197511, 426894, 391, 230280, 131975, 33415, 135, 66183, 65927, 43926, 492560, 391, 295818, 131975, 33415,
      135, 66183, 65927, 393613, 230152, 391, 262665, 131975, 33415, 135, 66183, 65927, 273168, 262921, 391, 230152, 131975, 33415, 135, 66183, 65927, 426382, 721815, 391,
      262921, 131975, 33415, 135, 66183, 65927, 233871, 229768, 391, 295562, 131975, 33415, 135, 66183, 65927, 196743, 196743, 196743, 196743, 196743, 196743, 135, 196743, 196743,
      459791, 656277, 391, 230280, 131975, 33415, 135, 66183, 65927, 196999, 262793, 391, 229640, 131975, 33415, 135, 66183, 65927, 197511, 6536, 391, 6536, 131975, 33415,
      135, 66183, 65927, 6536, 6536, 391, 6536, 131975, 33415, 135, 66183, 65927, 6536, 6536, 391, 6536, 131975, 33415, 135, 66183, 65927, 6537, 6537, 391,
      230152, 131975, 33415, 135, 66183, 65927, 6537, 6537, 391, 6537, 131975, 33415, 135, 66183, 65927, 6537, 229768, 391, 6537, 131975, 33415, 135, 66183, 65927,
      196743, 196743, 196743, 196743, 196743, 196743, 135, 196743, 196743, 6537, 6537, 391, 230280, 131975, 33415, 135, 66183, 65927, 196999, 6537, 391, 229640, 131975, 33415,
      135, 66183, 65927, 197511, 426894, 391, 230280, 131975, 33415, 135, 66183, 65927, 45969, 492560, 391, 295818, 131975, 33415, 135, 66183, 65927, 393613, 230152, 391,
      262665, 131975, 33415, 135, 66183, 65927, 240401, 262921, 391, 230152, 131975, 33415, 135, 66183, 65927, 426382, 273169, 391, 262921, 131975, 33415, 135, 66183, 65927,
      459663, 229768, 391, 295562, 131975, 33415, 135, 66183, 65927, 196743, 196743, 196743, 196743, 196743, 196743, 135, 196743, 196743, 459791, 111507, 391, 230280, 131975, 33415,
      135, 66183, 65927, 196999, 262793, 391, 229640, 131975, 33415, 135, 66183, 65927, 197511, 146316, 391, 230280, 131975, 33415, 135, 66183, 65927, 146316, 146316, 391,
      295818, 131975, 33415, 135, 66183, 65927, 146316, 230152, 391, 262665, 131975, 33415, 135, 66183, 65927, 146316, 262921, 391, 230152, 131975, 33415, 135, 66183, 65927,
      146316, 146316, 391, 262921, 131975, 33415, 135, 66183, 65927, 146316, 229768, 391, 295562, 131975, 33415, 135, 66183, 65927, 196743, 196743, 196743, 196743, 196743, 196743,
      135, 196743, 196743, 146316, 146316, 391, 230280, 131975, 33415, 135, 66183, 65927, 196999, 262793, 391, 229640, 131975, 33415, 135, 66183, 65927, 197511, 43658, 391,
      230280, 131975, 33415, 135, 66183, 65927, 43659, 43659, 391, 295818, 131975, 33415, 135, 66183, 65927, 43659, 230152, 391, 262665, 131975, 33415, 135, 66183, 65927,
      43659, 262921, 391, 230152, 131975, 33415, 135, 66183, 65927, 43659, 43659, 391, 262921, 131975, 33415, 135, 66183, 65927, 43659, 229768, 391, 295562, 131975, 33415,
      135, 66183, 65927, 196743, 196743, 196743, 196743, 196743, 196743, 135, 196743, 196743, 43659, 43659, 391, 230280, 131975, 33415, 135, 66183, 65927, 196999, 262793, 391,
      229640, 131975, 33415, 135, 66183, 65927, 2183, 2183, 2183, 2183, 2183, 2183, 135, 2183, 2183, 2183, 2183, 2183, 2183, 2183, 2183, 135, 2183, 2183,
      2183, 2183, 2183, 2183, 2183, 2183, 135, 2183, 2183, 2183, 2183, 2183, 2183, 2183, 2183, 135, 2183, 2183, 2183, 2183, 2183, 2183, 2183, 2183,
      135, 2183, 2183, 2183, 2183, 2183, 2183, 2183, 2183, 135, 2183, 2183, 196743, 196743, 196743, 196743, 196743, 196743, 135, 196743, 196743, 2183, 2183, 2183,
      2183, 2183, 2183, 135, 2183, 2183, 2183, 2183, 2183, 2183, 2183, 2183, 135, 2183, 2183, 197511, 76427, 391, 230280, 131975, 33415, 135, 66183, 65927,
      76427, 76427, 391, 295818, 131975, 33415, 135, 66183, 65927, 76427, 230152, 391, 262665, 131975, 33415, 135, 66183, 65927, 76427, 262921, 391, 230152, 131975, 33415,
      135, 66183, 65927, 76428, 76428, 391, 262921, 131975, 33415, 135, 66183, 65927, 76428, 229768, 391, 295562, 131975, 33415, 135, 66183, 65927, 196743, 196743, 196743,
      196743, 196743, 196743, 135, 196743, 196743, 76428, 76428, 391, 230280, 131975, 33415, 135, 66183, 65927, 196999, 262793, 391, 229640, 131975, 33415, 135, 66183, 65927,
      197511, 72073, 391, 230280, 131975, 33415, 135, 66183, 65927, 72073, 72073, 391, 72073, 131975, 33415, 135, 66183, 65927, 72073, 230152, 391, 72073, 131975, 33415,
      135, 66183, 65927, 72073, 72073, 391, 230152, 131975, 33415, 135, 66183, 65927, 72074, 72074, 391, 262921, 131975, 33415, 135, 66183, 65927, 72074, 229768, 391,
      72074, 131975, 33415, 135, 66183, 65927, 196743, 196743, 196743, 196743, 196743, 196743, 135, 196743, 196743, 72074, 72074, 391, 230280, 131975, 33415, 135, 66183, 65927,
      196999, 262793, 391, 229640, 131975, 33415, 135, 66183, 65927
    ]
  | 7 => #[
      230280, 492432, 392, 263049, 131976, 33416, 136, 66184, 65928, 13200, 558098, 392, 328587, 131976, 33416, 136, 66184, 65928, 459151, 262921, 392, 295434, 131976, 33416,
      136, 66184, 65928, 13201, 295690, 392, 262921, 131976, 33416, 136, 66184, 65928, 491920, 493976, 392, 295690, 131976, 33416, 136, 66184, 65928, 525201, 262537, 392,
      328331, 131976, 33416, 136, 66184, 65928, 229512, 229512, 229512, 229512, 229512, 229512, 136, 229512, 229512, 525329, 754584, 392, 263049, 131976, 33416, 136, 66184, 65928,
      229768, 295562, 392, 262409, 131976, 33416, 136, 66184, 65928, 230280, 492432, 392, 263049, 131976, 33416, 136, 66184, 65928, 43929, 558098, 392, 328587, 131976, 33416,
      136, 66184, 65928, 459151, 262921, 392, 295434, 131976, 33416, 136, 66184, 65928, 305938, 295690, 392, 262921, 131976, 33416, 136, 66184, 65928, 491920, 820122, 392,
      295690, 131976, 33416, 136, 66184, 65928, 266641, 262537, 392, 328331, 131976, 33416, 136, 66184, 65928, 229512, 229512, 229512, 229512, 229512, 229512, 136, 229512, 229512,
      525329, 754584, 392, 263049, 131976, 33416, 136, 66184, 65928, 229768, 295562, 392, 262409, 131976, 33416, 136, 66184, 65928, 230280, 6537, 392, 6537, 131976, 33416,
      136, 66184, 65928, 6537, 6537, 392, 6537, 131976, 33416, 136, 66184, 65928, 6537, 6537, 392, 6537, 131976, 33416, 136, 66184, 65928, 6538, 6538, 392,
      262921, 131976, 33416, 136, 66184, 65928, 6538, 6538, 392, 6538, 131976, 33416, 136, 66184, 65928, 6538, 262537, 392, 6538, 131976, 33416, 136, 66184, 65928,
      229512, 229512, 229512, 229512, 229512, 229512, 136, 229512, 229512, 6538, 6538, 392, 263049, 131976, 33416, 136, 66184, 65928, 229768, 6538, 392, 262409, 131976, 33416,
      136, 66184, 65928, 230280, 492432, 392, 263049, 131976, 33416, 136, 66184, 65928, 45971, 558098, 392, 328587, 131976, 33416, 136, 66184, 65928, 459151, 262921, 392,
      295434, 131976, 33416, 136, 66184, 65928, 273171, 295690, 392, 262921, 131976, 33416, 136, 66184, 65928, 491920, 305939, 392, 295690, 131976, 33416, 136, 66184, 65928,
      525201, 262537, 392, 328331, 131976, 33416, 136, 66184, 65928, 229512, 229512, 229512, 229512, 229512, 229512, 136, 229512, 229512, 525329, 111509, 392, 263049, 131976, 33416,
      136, 66184, 65928, 229768, 295562, 392, 262409, 131976, 33416, 136, 66184, 65928, 230280, 146317, 392, 263049, 131976, 33416, 136, 66184, 65928, 146317, 146317, 392,
      328587, 131976, 33416, 136, 66184, 65928, 146317, 262921, 392, 295434, 131976, 33416, 136, 66184, 65928, 146317, 295690, 392, 262921, 131976, 33416, 136, 66184, 65928,
      146317, 146317, 392, 295690, 131976, 33416, 136, 66184, 65928, 146317, 262537, 392, 328331, 131976, 33416, 136, 66184, 65928, 229512, 229512, 229512, 229512, 229512, 229512,
      136, 229512, 229512, 146317, 146317, 392, 263049, 131976, 33416, 136, 66184, 65928, 229768, 295562, 392, 262409, 131976, 33416, 136, 66184, 65928, 230280, 43659, 392,
      263049, 131976, 33416, 136, 66184, 65928, 43660, 43660, 392, 328587, 131976, 33416, 136, 66184, 65928, 43660, 262921, 392, 295434, 131976, 33416, 136, 66184, 65928,
      43660, 295690, 392, 262921, 131976, 33416, 136, 66184, 65928, 43660, 43660, 392, 295690, 131976, 33416, 136, 66184, 65928, 43660, 262537, 392, 328331, 131976, 33416,
      136, 66184, 65928, 229512, 229512, 229512, 229512, 229512, 229512, 136, 229512, 229512, 43660, 43660, 392, 263049, 131976, 33416, 136, 66184, 65928, 229768, 295562, 392,
      262409, 131976, 33416, 136, 66184, 65928, 2184, 2184, 2184, 2184, 2184, 2184, 136, 2184, 2184, 2184, 2184, 2184, 2184, 2184, 2184, 136, 2184, 2184,
      2184, 2184, 2184, 2184, 2184, 2184, 136, 2184, 2184, 2184, 2184, 2184, 2184, 2184, 2184, 136, 2184, 2184, 2184, 2184, 2184, 2184, 2184, 2184,
      136, 2184, 2184, 2184, 2184, 2184, 2184, 2184, 2184, 136, 2184, 2184, 229512, 229512, 229512, 229512, 229512, 229512, 136, 229512, 229512, 2184, 2184, 2184,
      2184, 2184, 2184, 136, 2184, 2184, 2184, 2184, 2184, 2184, 2184, 2184, 136, 2184, 2184, 230280, 76428, 392, 263049, 131976, 33416, 136, 66184, 65928,
      76428, 76428, 392, 328587, 131976, 33416, 136, 66184, 65928, 76428, 262921, 392, 295434, 131976, 33416, 136, 66184, 65928, 76428, 295690, 392, 262921, 131976, 33416,
      136, 66184, 65928, 76429, 76429, 392, 295690, 131976, 33416, 136, 66184, 65928, 76429, 262537, 392, 328331, 131976, 33416, 136, 66184, 65928, 229512, 229512, 229512,
      229512, 229512, 229512, 136, 229512, 229512, 76429, 76429, 392, 263049, 131976, 33416, 136, 66184, 65928, 229768, 295562, 392, 262409, 131976, 33416, 136, 66184, 65928,
      230280, 72074, 392, 263049, 131976, 33416, 136, 66184, 65928, 72074, 72074, 392, 72074, 131976, 33416, 136, 66184, 65928, 72074, 262921, 392, 72074, 131976, 33416,
      136, 66184, 65928, 72074, 72074, 392, 262921, 131976, 33416, 136, 66184, 65928, 72075, 72075, 392, 295690, 131976, 33416, 136, 66184, 65928, 72075, 262537, 392,
      72075, 131976, 33416, 136, 66184, 65928, 229512, 229512, 229512, 229512, 229512, 229512, 136, 229512, 229512, 72075, 72075, 392, 263049, 131976, 33416, 136, 66184, 65928,
      229768, 295562, 392, 262409, 131976, 33416, 136, 66184, 65928
    ]
  | 8 => #[
      263049, 557970, 393, 295818, 131977, 33417, 137, 66185, 65929, 13202, 623636, 393, 361356, 131977, 33417, 137, 66185, 65929, 524689, 295690, 393, 328203, 131977, 33417,
      137, 66185, 65929, 13203, 328459, 393, 295690, 131977, 33417, 137, 66185, 65929, 557458, 559515, 393, 328459, 131977, 33417, 137, 66185, 65929, 590739, 295306, 393,
      361100, 131977, 33417, 137, 66185, 65929, 262281, 262281, 262281, 262281, 262281, 262281, 137, 262281, 262281, 590867, 852891, 393, 295818, 131977, 33417, 137, 66185, 65929,
      262537, 328331, 393, 295178, 131977, 33417, 137, 66185, 65929, 263049, 557970, 393, 295818, 131977, 33417, 137, 66185, 65929, 43932, 623636, 393, 361356, 131977, 33417,
      137, 66185, 65929, 524689, 295690, 393, 328203, 131977, 33417, 137, 66185, 65929, 338708, 328459, 393, 295690, 131977, 33417, 137, 66185, 65929, 557458, 918429, 393,
      328459, 131977, 33417, 137, 66185, 65929, 299411, 295306, 393, 361100, 131977, 33417, 137, 66185, 65929, 262281, 262281, 262281, 262281, 262281, 262281, 137, 262281, 262281,
      590867, 852891, 393, 295818, 131977, 33417, 137, 66185, 65929, 262537, 328331, 393, 295178, 131977, 33417, 137, 66185, 65929, 263049, 6538, 393, 6538, 131977, 33417,
      137, 66185, 65929, 6538, 6538, 393, 6538, 131977, 33417, 137, 66185, 65929, 6538, 6538, 393, 6538, 131977, 33417, 137, 66185, 65929, 6539, 6539, 393,
      295690, 131977, 33417, 137, 66185, 65929, 6539, 6539, 393, 6539, 131977, 33417, 137, 66185, 65929, 6539, 295306, 393, 6539, 131977, 33417, 137, 66185, 65929,
      262281, 262281, 262281, 262281, 262281, 262281, 137, 262281, 262281, 6539, 6539, 393, 295818, 131977, 33417, 137, 66185, 65929, 262537, 6539, 393, 295178, 131977, 33417,
      137, 66185, 65929, 263049, 557970, 393, 295818, 131977, 33417, 137, 66185, 65929, 45973, 623636, 393, 361356, 131977, 33417, 137, 66185, 65929, 524689, 295690, 393,
      328203, 131977, 33417, 137, 66185, 65929, 305941, 328459, 393, 295690, 131977, 33417, 137, 66185, 65929, 557458, 338709, 393, 328459, 131977, 33417, 137, 66185, 65929,
      590739, 295306, 393, 361100, 131977, 33417, 137, 66185, 65929, 262281, 262281, 262281, 262281, 262281, 262281, 137, 262281, 262281, 590867, 111511, 393, 295818, 131977, 33417,
      137, 66185, 65929, 262537, 328331, 393, 295178, 131977, 33417, 137, 66185, 65929, 263049, 146318, 393, 295818, 131977, 33417, 137, 66185, 65929, 146318, 146318, 393,
      361356, 131977, 33417, 137, 66185, 65929, 146318, 295690, 393, 328203, 131977, 33417, 137, 66185, 65929, 146318, 328459, 393, 295690, 131977, 33417, 137, 66185, 65929,
      146318, 146318, 393, 328459, 131977, 33417, 137, 66185, 65929, 146318, 295306, 393, 361100, 131977, 33417, 137, 66185, 65929, 262281, 262281, 262281, 262281, 262281, 262281,
      137, 262281, 262281, 146318, 146318, 393, 295818, 131977, 33417, 137, 66185, 65929, 262537, 328331, 393, 295178, 131977, 33417, 137, 66185, 65929, 263049, 43660, 393,
      295818, 131977, 33417, 137, 66185, 65929, 43661, 43661, 393, 361356, 131977, 33417, 137, 66185, 65929, 43661, 295690, 393, 328203, 131977, 33417, 137, 66185, 65929,
      43661, 328459, 393, 295690, 131977, 33417, 137, 66185, 65929, 43661, 43661, 393, 328459, 131977, 33417, 137, 66185, 65929, 43661, 295306, 393, 361100, 131977, 33417,
      137, 66185, 65929, 262281, 262281, 262281, 262281, 262281, 262281, 137, 262281, 262281, 43661, 43661, 393, 295818, 131977, 33417, 137, 66185, 65929, 262537, 328331, 393,
      295178, 131977, 33417, 137, 66185, 65929, 2185, 2185, 2185, 2185, 2185, 2185, 137, 2185, 2185, 2185, 2185, 2185, 2185, 2185, 2185, 137, 2185, 2185,
      2185, 2185, 2185, 2185, 2185, 2185, 137, 2185, 2185, 2185, 2185, 2185, 2185, 2185, 2185, 137, 2185, 2185, 2185, 2185, 2185, 2185, 2185, 2185,
      137, 2185, 2185, 2185, 2185, 2185, 2185, 2185, 2185, 137, 2185, 2185, 262281, 262281, 262281, 262281, 262281, 262281, 137, 262281, 262281, 2185, 2185, 2185,
      2185, 2185, 2185, 137, 2185, 2185, 2185, 2185, 2185, 2185, 2185, 2185, 137, 2185, 2185, 263049, 76429, 393, 295818, 131977, 33417, 137, 66185, 65929,
      76429, 76429, 393, 361356, 131977, 33417, 137, 66185, 65929, 76429, 295690, 393, 328203, 131977, 33417, 137, 66185, 65929, 76429, 328459, 393, 295690, 131977, 33417,
      137, 66185, 65929, 76430, 76430, 393, 328459, 131977, 33417, 137, 66185, 65929, 76430, 295306, 393, 361100, 131977, 33417, 137, 66185, 65929, 262281, 262281, 262281,
      262281, 262281, 262281, 137, 262281, 262281, 76430, 76430, 393, 295818, 131977, 33417, 137, 66185, 65929, 262537, 328331, 393, 295178, 131977, 33417, 137, 66185, 65929,
      263049, 72075, 393, 295818, 131977, 33417, 137, 66185, 65929, 72075, 72075, 393, 72075, 131977, 33417, 137, 66185, 65929, 72075, 295690, 393, 72075, 131977, 33417,
      137, 66185, 65929, 72075, 72075, 393, 295690, 131977, 33417, 137, 66185, 65929, 72076, 72076, 393, 328459, 131977, 33417, 137, 66185, 65929, 72076, 295306, 393,
      72076, 131977, 33417, 137, 66185, 65929, 262281, 262281, 262281, 262281, 262281, 262281, 137, 262281, 262281, 72076, 72076, 393, 295818, 131977, 33417, 137, 66185, 65929,
      262537, 328331, 393, 295178, 131977, 33417, 137, 66185, 65929
    ]
  | 9 => #[
      295818, 623508, 394, 328587, 131978, 33418, 138, 66186, 65930, 13204, 689174, 394, 394125, 131978, 33418, 138, 66186, 65930, 590227, 328459, 394, 360972, 131978, 33418,
      138, 66186, 65930, 13205, 361228, 394, 328459, 131978, 33418, 138, 66186, 65930, 622996, 625054, 394, 361228, 131978, 33418, 138, 66186, 65930, 656277, 328075, 394,
      393869, 131978, 33418, 138, 66186, 65930, 295050, 295050, 295050, 295050, 295050, 295050, 138, 295050, 295050, 656405, 951198, 394, 328587, 131978, 33418, 138, 66186, 65930,
      295306, 361100, 394, 327947, 131978, 33418, 138, 66186, 65930, 295818, 623508, 394, 328587, 131978, 33418, 138, 66186, 65930, 43935, 689174, 394, 394125, 131978, 33418,
      138, 66186, 65930, 590227, 328459, 394, 360972, 131978, 33418, 138, 66186, 65930, 371478, 361228, 394, 328459, 131978, 33418, 138, 66186, 65930, 622996, 1016736, 394,
      361228, 131978, 33418, 138, 66186, 65930, 332181, 328075, 394, 393869, 131978, 33418, 138, 66186, 65930, 295050, 295050, 295050, 295050, 295050, 295050, 138, 295050, 295050,
      656405, 951198, 394, 328587, 131978, 33418, 138, 66186, 65930, 295306, 361100, 394, 327947, 131978, 33418, 138, 66186, 65930, 295818, 6539, 394, 6539, 131978, 33418,
      138, 66186, 65930, 6539, 6539, 394, 6539, 131978, 33418, 138, 66186, 65930, 6539, 6539, 394, 6539, 131978, 33418, 138, 66186, 65930, 6540, 6540, 394,
      328459, 131978, 33418, 138, 66186, 65930, 6540, 6540, 394, 6540, 131978, 33418, 138, 66186, 65930, 6540, 328075, 394, 6540, 131978, 33418, 138, 66186, 65930,
      295050, 295050, 295050, 295050, 295050, 295050, 138, 295050, 295050, 6540, 6540, 394, 328587, 131978, 33418, 138, 66186, 65930, 295306, 6540, 394, 327947, 131978, 33418,
      138, 66186, 65930, 295818, 623508, 394, 328587, 131978, 33418, 138, 66186, 65930, 45975, 689174, 394, 394125, 131978, 33418, 138, 66186, 65930, 590227, 328459, 394,
      360972, 131978, 33418, 138, 66186, 65930, 338711, 361228, 394, 328459, 131978, 33418, 138, 66186, 65930, 622996, 371479, 394, 361228, 131978, 33418, 138, 66186, 65930,
      656277, 328075, 394, 393869, 131978, 33418, 138, 66186, 65930, 295050, 295050, 295050, 295050, 295050, 295050, 138, 295050, 295050, 656405, 111513, 394, 328587, 131978, 33418,
      138, 66186, 65930, 295306, 361100, 394, 327947, 131978, 33418, 138, 66186, 65930, 295818, 146319, 394, 328587, 131978, 33418, 138, 66186, 65930, 146319, 146319, 394,
      394125, 131978, 33418, 138, 66186, 65930, 146319, 328459, 394, 360972, 131978, 33418, 138, 66186, 65930, 146319, 361228, 394, 328459, 131978, 33418, 138, 66186, 65930,
      146319, 146319, 394, 361228, 131978, 33418, 138, 66186, 65930, 146319, 328075, 394, 393869, 131978, 33418, 138, 66186, 65930, 295050, 295050, 295050, 295050, 295050, 295050,
      138, 295050, 295050, 146319, 146319, 394, 328587, 131978, 33418, 138, 66186, 65930, 295306, 361100, 394, 327947, 131978, 33418, 138, 66186, 65930, 295818, 43661, 394,
      328587, 131978, 33418, 138, 66186, 65930, 43662, 43662, 394, 394125, 131978, 33418, 138, 66186, 65930, 43662, 328459, 394, 360972, 131978, 33418, 138, 66186, 65930,
      43662, 361228, 394, 328459, 131978, 33418, 138, 66186, 65930, 43662, 43662, 394, 361228, 131978, 33418, 138, 66186, 65930, 43662, 328075, 394, 393869, 131978, 33418,
      138, 66186, 65930, 295050, 295050, 295050, 295050, 295050, 295050, 138, 295050, 295050, 43662, 43662, 394, 328587, 131978, 33418, 138, 66186, 65930, 295306, 361100, 394,
      327947, 131978, 33418, 138, 66186, 65930, 2186, 2186, 2186, 2186, 2186, 2186, 138, 2186, 2186, 2186, 2186, 2186, 2186, 2186, 2186, 138, 2186, 2186,
      2186, 2186, 2186, 2186, 2186, 2186, 138, 2186, 2186, 2186, 2186, 2186, 2186, 2186, 2186, 138, 2186, 2186, 2186, 2186, 2186, 2186, 2186, 2186,
      138, 2186, 2186, 2186, 2186, 2186, 2186, 2186, 2186, 138, 2186, 2186, 295050, 295050, 295050, 295050, 295050, 295050, 138, 295050, 295050, 2186, 2186, 2186,
      2186, 2186, 2186, 138, 2186, 2186, 2186, 2186, 2186, 2186, 2186, 2186, 138, 2186, 2186, 295818, 76430, 394, 328587, 131978, 33418, 138, 66186, 65930,
      76430, 76430, 394, 394125, 131978, 33418, 138, 66186, 65930, 76430, 328459, 394, 360972, 131978, 33418, 138, 66186, 65930, 76430, 361228, 394, 328459, 131978, 33418,
      138, 66186, 65930, 76431, 76431, 394, 361228, 131978, 33418, 138, 66186, 65930, 76431, 328075, 394, 393869, 131978, 33418, 138, 66186, 65930, 295050, 295050, 295050,
      295050, 295050, 295050, 138, 295050, 295050, 76431, 76431, 394, 328587, 131978, 33418, 138, 66186, 65930, 295306, 361100, 394, 327947, 131978, 33418, 138, 66186, 65930,
      295818, 72076, 394, 328587, 131978, 33418, 138, 66186, 65930, 72076, 72076, 394, 72076, 131978, 33418, 138, 66186, 65930, 72076, 328459, 394, 72076, 131978, 33418,
      138, 66186, 65930, 72076, 72076, 394, 328459, 131978, 33418, 138, 66186, 65930, 72077, 72077, 394, 361228, 131978, 33418, 138, 66186, 65930, 72077, 328075, 394,
      72077, 131978, 33418, 138, 66186, 65930, 295050, 295050, 295050, 295050, 295050, 295050, 138, 295050, 295050, 72077, 72077, 394, 328587, 131978, 33418, 138, 66186, 65930,
      295306, 361100, 394, 327947, 131978, 33418, 138, 66186, 65930
    ]
  | 10 => #[
      328587, 689046, 395, 361356, 131979, 33419, 139, 66187, 65931, 13206, 754712, 395, 426894, 131979, 33419, 139, 66187, 65931, 655765, 361228, 395, 393741, 131979, 33419,
      139, 66187, 65931, 13207, 393997, 395, 361228, 131979, 33419, 139, 66187, 65931, 688534, 690593, 395, 393997, 131979, 33419, 139, 66187, 65931, 721815, 360844, 395,
      426638, 131979, 33419, 139, 66187, 65931, 327819, 327819, 327819, 327819, 327819, 327819, 139, 327819, 327819, 721943, 1049505, 395, 361356, 131979, 33419, 139, 66187, 65931,
      328075, 393869, 395, 360716, 131979, 33419, 139, 66187, 65931, 328587, 689046, 395, 361356, 131979, 33419, 139, 66187, 65931, 43938, 754712, 395, 426894, 131979, 33419,
      139, 66187, 65931, 655765, 361228, 395, 393741, 131979, 33419, 139, 66187, 65931, 404248, 393997, 395, 361228, 131979, 33419, 139, 66187, 65931, 688534, 1115043, 395,
      393997, 131979, 33419, 139, 66187, 65931, 364951, 360844, 395, 426638, 131979, 33419, 139, 66187, 65931, 327819, 327819, 327819, 327819, 327819, 327819, 139, 327819, 327819,
      721943, 1049505, 395, 361356, 131979, 33419, 139, 66187, 65931, 328075, 393869, 395, 360716, 131979, 33419, 139, 66187, 65931, 328587, 6540, 395, 6540, 131979, 33419,
      139, 66187, 65931, 6540, 6540, 395, 6540, 131979, 33419, 139, 66187, 65931, 6540, 6540, 395, 6540, 131979, 33419, 139, 66187, 65931, 6541, 6541, 395,
      361228, 131979, 33419, 139, 66187, 65931, 6541, 6541, 395, 6541, 131979, 33419, 139, 66187, 65931, 6541, 360844, 395, 6541, 131979, 33419, 139, 66187, 65931,
      327819, 327819, 327819, 327819, 327819, 327819, 139, 327819, 327819, 6541, 6541, 395, 361356, 131979, 33419, 139, 66187, 65931, 328075, 6541, 395, 360716, 131979, 33419,
      139, 66187, 65931, 328587, 689046, 395, 361356, 131979, 33419, 139, 66187, 65931, 45977, 754712, 395, 426894, 131979, 33419, 139, 66187, 65931, 655765, 361228, 395,
      393741, 131979, 33419, 139, 66187, 65931, 371481, 393997, 395, 361228, 131979, 33419, 139, 66187, 65931, 688534, 404249, 395, 393997, 131979, 33419, 139, 66187, 65931,
      721815, 360844, 395, 426638, 131979, 33419, 139, 66187, 65931, 327819, 327819, 327819, 327819, 327819, 327819, 139, 327819, 327819, 721943, 111515, 395, 361356, 131979, 33419,
      139, 66187, 65931, 328075, 393869, 395, 360716, 131979, 33419, 139, 66187, 65931, 328587, 146320, 395, 361356, 131979, 33419, 139, 66187, 65931, 146320, 146320, 395,
      426894, 131979, 33419, 139, 66187, 65931, 146320, 361228, 395, 393741, 131979, 33419, 139, 66187, 65931, 146320, 393997, 395, 361228, 131979, 33419, 139, 66187, 65931,
      146320, 146320, 395, 393997, 131979, 33419, 139, 66187, 65931, 146320, 360844, 395, 426638, 131979, 33419, 139, 66187, 65931, 327819, 327819, 327819, 327819, 327819, 327819,
      139, 327819, 327819, 146320, 146320, 395, 361356, 131979, 33419, 139, 66187, 65931, 328075, 393869, 395, 360716, 131979, 33419, 139, 66187, 65931, 328587, 43662, 395,
      361356, 131979, 33419, 139, 66187, 65931, 43663, 43663, 395, 426894, 131979, 33419, 139, 66187, 65931, 43663, 361228, 395, 393741, 131979, 33419, 139, 66187, 65931,
      43663, 393997, 395, 361228, 131979, 33419, 139, 66187, 65931, 43663, 43663, 395, 393997, 131979, 33419, 139, 66187, 65931, 43663, 360844, 395, 426638, 131979, 33419,
      139, 66187, 65931, 327819, 327819, 327819, 327819, 327819, 327819, 139, 327819, 327819, 43663, 43663, 395, 361356, 131979, 33419, 139, 66187, 65931, 328075, 393869, 395,
      360716, 131979, 33419, 139, 66187, 65931, 2187, 2187, 2187, 2187, 2187, 2187, 139, 2187, 2187, 2187, 2187, 2187, 2187, 2187, 2187, 139, 2187, 2187,
      2187, 2187, 2187, 2187, 2187, 2187, 139, 2187, 2187, 2187, 2187, 2187, 2187, 2187, 2187, 139, 2187, 2187, 2187, 2187, 2187, 2187, 2187, 2187,
      139, 2187, 2187, 2187, 2187, 2187, 2187, 2187, 2187, 139, 2187, 2187, 327819, 327819, 327819, 327819, 327819, 327819, 139, 327819, 327819, 2187, 2187, 2187,
      2187, 2187, 2187, 139, 2187, 2187, 2187, 2187, 2187, 2187, 2187, 2187, 139, 2187, 2187, 328587, 76431, 395, 361356, 131979, 33419, 139, 66187, 65931,
      76431, 76431, 395, 426894, 131979, 33419, 139, 66187, 65931, 76431, 361228, 395, 393741, 131979, 33419, 139, 66187, 65931, 76431, 393997, 395, 361228, 131979, 33419,
      139, 66187, 65931, 76432, 76432, 395, 393997, 131979, 33419, 139, 66187, 65931, 76432, 360844, 395, 426638, 131979, 33419, 139, 66187, 65931, 327819, 327819, 327819,
      327819, 327819, 327819, 139, 327819, 327819, 76432, 76432, 395, 361356, 131979, 33419, 139, 66187, 65931, 328075, 393869, 395, 360716, 131979, 33419, 139, 66187, 65931,
      328587, 72077, 395, 361356, 131979, 33419, 139, 66187, 65931, 72077, 72077, 395, 72077, 131979, 33419, 139, 66187, 65931, 72077, 361228, 395, 72077, 131979, 33419,
      139, 66187, 65931, 72077, 72077, 395, 361228, 131979, 33419, 139, 66187, 65931, 72078, 72078, 395, 393997, 131979, 33419, 139, 66187, 65931, 72078, 360844, 395,
      72078, 131979, 33419, 139, 66187, 65931, 327819, 327819, 327819, 327819, 327819, 327819, 139, 327819, 327819, 72078, 72078, 395, 361356, 131979, 33419, 139, 66187, 65931,
      328075, 393869, 395, 360716, 131979, 33419, 139, 66187, 65931
    ]
  | 11 => #[
      361356, 754584, 396, 394125, 131980, 33420, 140, 66188, 65932, 13208, 820250, 396, 459663, 131980, 33420, 140, 66188, 65932, 721303, 393997, 396, 426510, 131980, 33420,
      140, 66188, 65932, 13209, 426766, 396, 393997, 131980, 33420, 140, 66188, 65932, 754072, 756132, 396, 426766, 131980, 33420, 140, 66188, 65932, 787353, 393613, 396,
      459407, 131980, 33420, 140, 66188, 65932, 360588, 360588, 360588, 360588, 360588, 360588, 140, 360588, 360588, 787481, 1147812, 396, 394125, 131980, 33420, 140, 66188, 65932,
      360844, 426638, 396, 393485, 131980, 33420, 140, 66188, 65932, 361356, 754584, 396, 394125, 131980, 33420, 140, 66188, 65932, 43941, 820250, 396, 459663, 131980, 33420,
      140, 66188, 65932, 721303, 393997, 396, 426510, 131980, 33420, 140, 66188, 65932, 437018, 426766, 396, 393997, 131980, 33420, 140, 66188, 65932, 754072, 1213350, 396,
      426766, 131980, 33420, 140, 66188, 65932, 397721, 393613, 396, 459407, 131980, 33420, 140, 66188, 65932, 360588, 360588, 360588, 360588, 360588, 360588, 140, 360588, 360588,
      787481, 1147812, 396, 394125, 131980, 33420, 140, 66188, 65932, 360844, 426638, 396, 393485, 131980, 33420, 140, 66188, 65932, 361356, 6541, 396, 6541, 131980, 33420,
      140, 66188, 65932, 6541, 6541, 396, 6541, 131980, 33420, 140, 66188, 65932, 6541, 6541, 396, 6541, 131980, 33420, 140, 66188, 65932, 6542, 6542, 396,
      393997, 131980, 33420, 140, 66188, 65932, 6542, 6542, 396, 6542, 131980, 33420, 140, 66188, 65932, 6542, 393613, 396, 6542, 131980, 33420, 140, 66188, 65932,
      360588, 360588, 360588, 360588, 360588, 360588, 140, 360588, 360588, 6542, 6542, 396, 394125, 131980, 33420, 140, 66188, 65932, 360844, 6542, 396, 393485, 131980, 33420,
      140, 66188, 65932, 361356, 754584, 396, 394125, 131980, 33420, 140, 66188, 65932, 45979, 820250, 396, 459663, 131980, 33420, 140, 66188, 65932, 721303, 393997, 396,
      426510, 131980, 33420, 140, 66188, 65932, 404251, 426766, 396, 393997, 131980, 33420, 140, 66188, 65932, 754072, 437019, 396, 426766, 131980, 33420, 140, 66188, 65932,
      787353, 393613, 396, 459407, 131980, 33420, 140, 66188, 65932, 360588, 360588, 360588, 360588, 360588, 360588, 140, 360588, 360588, 787481, 111517, 396, 394125, 131980, 33420,
      140, 66188, 65932, 360844, 426638, 396, 393485, 131980, 33420, 140, 66188, 65932, 361356, 146321, 396, 394125, 131980, 33420, 140, 66188, 65932, 146321, 146321, 396,
      459663, 131980, 33420, 140, 66188, 65932, 146321, 393997, 396, 426510, 131980, 33420, 140, 66188, 65932, 146321, 426766, 396, 393997, 131980, 33420, 140, 66188, 65932,
      146321, 146321, 396, 426766, 131980, 33420, 140, 66188, 65932, 146321, 393613, 396, 459407, 131980, 33420, 140, 66188, 65932, 360588, 360588, 360588, 360588, 360588, 360588,
      140, 360588, 360588, 146321, 146321, 396, 394125, 131980, 33420, 140, 66188, 65932, 360844, 426638, 396, 393485, 131980, 33420, 140, 66188, 65932, 361356, 43663, 396,
      394125, 131980, 33420, 140, 66188, 65932, 43664, 43664, 396, 459663, 131980, 33420, 140, 66188, 65932, 43664, 393997, 396, 426510, 131980, 33420, 140, 66188, 65932,
      43664, 426766, 396, 393997, 131980, 33420, 140, 66188, 65932, 43664, 43664, 396, 426766, 131980, 33420, 140, 66188, 65932, 43664, 393613, 396, 459407, 131980, 33420,
      140, 66188, 65932, 360588, 360588, 360588, 360588, 360588, 360588, 140, 360588, 360588, 43664, 43664, 396, 394125, 131980, 33420, 140, 66188, 65932, 360844, 426638, 396,
      393485, 131980, 33420, 140, 66188, 65932, 2188, 2188, 2188, 2188, 2188, 2188, 140, 2188, 2188, 2188, 2188, 2188, 2188, 2188, 2188, 140, 2188, 2188,
      2188, 2188, 2188, 2188, 2188, 2188, 140, 2188, 2188, 2188, 2188, 2188, 2188, 2188, 2188, 140, 2188, 2188, 2188, 2188, 2188, 2188, 2188, 2188,
      140, 2188, 2188, 2188, 2188, 2188, 2188, 2188, 2188, 140, 2188, 2188, 360588, 360588, 360588, 360588, 360588, 360588, 140, 360588, 360588, 2188, 2188, 2188,
      2188, 2188, 2188, 140, 2188, 2188, 2188, 2188, 2188, 2188, 2188, 2188, 140, 2188, 2188, 361356, 76432, 396, 394125, 131980, 33420, 140, 66188, 65932,
      76432, 76432, 396, 459663, 131980, 33420, 140, 66188, 65932, 76432, 393997, 396, 426510, 131980, 33420, 140, 66188, 65932, 76432, 426766, 396, 393997, 131980, 33420,
      140, 66188, 65932, 76433, 76433, 396, 426766, 131980, 33420, 140, 66188, 65932, 76433, 393613, 396, 459407, 131980, 33420, 140, 66188, 65932, 360588, 360588, 360588,
      360588, 360588, 360588, 140, 360588, 360588, 76433, 76433, 396, 394125, 131980, 33420, 140, 66188, 65932, 360844, 426638, 396, 393485, 131980, 33420, 140, 66188, 65932,
      361356, 72078, 396, 394125, 131980, 33420, 140, 66188, 65932, 72078, 72078, 396, 72078, 131980, 33420, 140, 66188, 65932, 72078, 393997, 396, 72078, 131980, 33420,
      140, 66188, 65932, 72078, 72078, 396, 393997, 131980, 33420, 140, 66188, 65932, 72079, 72079, 396, 426766, 131980, 33420, 140, 66188, 65932, 72079, 393613, 396,
      72079, 131980, 33420, 140, 66188, 65932, 360588, 360588, 360588, 360588, 360588, 360588, 140, 360588, 360588, 72079, 72079, 396, 394125, 131980, 33420, 140, 66188, 65932,
      360844, 426638, 396, 393485, 131980, 33420, 140, 66188, 65932
    ]
  | 12 => #[
      394125, 820122, 397, 426894, 131981, 33421, 141, 66189, 65933, 13210, 885788, 397, 492432, 131981, 33421, 141, 66189, 65933, 786841, 426766, 397, 459279, 131981, 33421,
      141, 66189, 65933, 13211, 459535, 397, 426766, 131981, 33421, 141, 66189, 65933, 819610, 821671, 397, 459535, 131981, 33421, 141, 66189, 65933, 852891, 426382, 397,
      492176, 131981, 33421, 141, 66189, 65933, 393357, 393357, 393357, 393357, 393357, 393357, 141, 393357, 393357, 853019, 1246119, 397, 426894, 131981, 33421, 141, 66189, 65933,
      393613, 459407, 397, 426254, 131981, 33421, 141, 66189, 65933, 394125, 820122, 397, 426894, 131981, 33421, 141, 66189, 65933, 43944, 885788, 397, 492432, 131981, 33421,
      141, 66189, 65933, 786841, 426766, 397, 459279, 131981, 33421, 141, 66189, 65933, 469788, 459535, 397, 426766, 131981, 33421, 141, 66189, 65933, 819610, 1311657, 397,
      459535, 131981, 33421, 141, 66189, 65933, 430491, 426382, 397, 492176, 131981, 33421, 141, 66189, 65933, 393357, 393357, 393357, 393357, 393357, 393357, 141, 393357, 393357,
      853019, 1246119, 397, 426894, 131981, 33421, 141, 66189, 65933, 393613, 459407, 397, 426254, 131981, 33421, 141, 66189, 65933, 394125, 6542, 397, 6542, 131981, 33421,
      141, 66189, 65933, 6542, 6542, 397, 6542, 131981, 33421, 141, 66189, 65933, 6542, 6542, 397, 6542, 131981, 33421, 141, 66189, 65933, 6543, 6543, 397,
      426766, 131981, 33421, 141, 66189, 65933, 6543, 6543, 397, 6543, 131981, 33421, 141, 66189, 65933, 6543, 426382, 397, 6543, 131981, 33421, 141, 66189, 65933,
      393357, 393357, 393357, 393357, 393357, 393357, 141, 393357, 393357, 6543, 6543, 397, 426894, 131981, 33421, 141, 66189, 65933, 393613, 6543, 397, 426254, 131981, 33421,
      141, 66189, 65933, 394125, 820122, 397, 426894, 131981, 33421, 141, 66189, 65933, 45981, 885788, 397, 492432, 131981, 33421, 141, 66189, 65933, 786841, 426766, 397,
      459279, 131981, 33421, 141, 66189, 65933, 437021, 459535, 397, 426766, 131981, 33421, 141, 66189, 65933, 819610, 469789, 397, 459535, 131981, 33421, 141, 66189, 65933,
      852891, 426382, 397, 492176, 131981, 33421, 141, 66189, 65933, 393357, 393357, 393357, 393357, 393357, 393357, 141, 393357, 393357, 853019, 111519, 397, 426894, 131981, 33421,
      141, 66189, 65933, 393613, 459407, 397, 426254, 131981, 33421, 141, 66189, 65933, 394125, 146322, 397, 426894, 131981, 33421, 141, 66189, 65933, 146322, 146322, 397,
      492432, 131981, 33421, 141, 66189, 65933, 146322, 426766, 397, 459279, 131981, 33421, 141, 66189, 65933, 146322, 459535, 397, 426766, 131981, 33421, 141, 66189, 65933,
      146322, 146322, 397, 459535, 131981, 33421, 141, 66189, 65933, 146322, 426382, 397, 492176, 131981, 33421, 141, 66189, 65933, 393357, 393357, 393357, 393357, 393357, 393357,
      141, 393357, 393357, 146322, 146322, 397, 426894, 131981, 33421, 141, 66189, 65933, 393613, 459407, 397, 426254, 131981, 33421, 141, 66189, 65933, 394125, 43664, 397,
      426894, 131981, 33421, 141, 66189, 65933, 43665, 43665, 397, 492432, 131981, 33421, 141, 66189, 65933, 43665, 426766, 397, 459279, 131981, 33421, 141, 66189, 65933,
      43665, 459535, 397, 426766, 131981, 33421, 141, 66189, 65933, 43665, 43665, 397, 459535, 131981, 33421, 141, 66189, 65933, 43665, 426382, 397, 492176, 131981, 33421,
      141, 66189, 65933, 393357, 393357, 393357, 393357, 393357, 393357, 141, 393357, 393357, 43665, 43665, 397, 426894, 131981, 33421, 141, 66189, 65933, 393613, 459407, 397,
      426254, 131981, 33421, 141, 66189, 65933, 2189, 2189, 2189, 2189, 2189, 2189, 141, 2189, 2189, 2189, 2189, 2189, 2189, 2189, 2189, 141, 2189, 2189,
      2189, 2189, 2189, 2189, 2189, 2189, 141, 2189, 2189, 2189, 2189, 2189, 2189, 2189, 2189, 141, 2189, 2189, 2189, 2189, 2189, 2189, 2189, 2189,
      141, 2189, 2189, 2189, 2189, 2189, 2189, 2189, 2189, 141, 2189, 2189, 393357, 393357, 393357, 393357, 393357, 393357, 141, 393357, 393357, 2189, 2189, 2189,
      2189, 2189, 2189, 141, 2189, 2189, 2189, 2189, 2189, 2189, 2189, 2189, 141, 2189, 2189, 394125, 76433, 397, 426894, 131981, 33421, 141, 66189, 65933,
      76433, 76433, 397, 492432, 131981, 33421, 141, 66189, 65933, 76433, 426766, 397, 459279, 131981, 33421, 141, 66189, 65933, 76433, 459535, 397, 426766, 131981, 33421,
      141, 66189, 65933, 76434, 76434, 397, 459535, 131981, 33421, 141, 66189, 65933, 76434, 426382, 397, 492176, 131981, 33421, 141, 66189, 65933, 393357, 393357, 393357,
      393357, 393357, 393357, 141, 393357, 393357, 76434, 76434, 397, 426894, 131981, 33421, 141, 66189, 65933, 393613, 459407, 397, 426254, 131981, 33421, 141, 66189, 65933,
      394125, 72079, 397, 426894, 131981, 33421, 141, 66189, 65933, 72079, 72079, 397, 72079, 131981, 33421, 141, 66189, 65933, 72079, 426766, 397, 72079, 131981, 33421,
      141, 66189, 65933, 72079, 72079, 397, 426766, 131981, 33421, 141, 66189, 65933, 72080, 72080, 397, 459535, 131981, 33421, 141, 66189, 65933, 72080, 426382, 397,
      72080, 131981, 33421, 141, 66189, 65933, 393357, 393357, 393357, 393357, 393357, 393357, 141, 393357, 393357, 72080, 72080, 397, 426894, 131981, 33421, 141, 66189, 65933,
      393613, 459407, 397, 426254, 131981, 33421, 141, 66189, 65933
    ]
  | 13 => #[
      426894, 885660, 398, 459663, 131982, 33422, 142, 66190, 65934, 13212, 951326, 398, 525201, 131982, 33422, 142, 66190, 65934, 852379, 459535, 398, 492048, 131982, 33422,
      142, 66190, 65934, 13213, 492304, 398, 459535, 131982, 33422, 142, 66190, 65934, 885148, 887210, 398, 492304, 131982, 33422, 142, 66190, 65934, 918429, 459151, 398,
      524945, 131982, 33422, 142, 66190, 65934, 426126, 426126, 426126, 426126, 426126, 426126, 142, 426126, 426126, 918557, 1344426, 398, 459663, 131982, 33422, 142, 66190, 65934,
      426382, 492176, 398, 459023, 131982, 33422, 142, 66190, 65934, 426894, 885660, 398, 459663, 131982, 33422, 142, 66190, 65934, 43947, 951326, 398, 525201, 131982, 33422,
      142, 66190, 65934, 852379, 459535, 398, 492048, 131982, 33422, 142, 66190, 65934, 502558, 492304, 398, 459535, 131982, 33422, 142, 66190, 65934, 885148, 1409964, 398,
      492304, 131982, 33422, 142, 66190, 65934, 463261, 459151, 398, 524945, 131982, 33422, 142, 66190, 65934, 426126, 426126, 426126, 426126, 426126, 426126, 142, 426126, 426126,
      918557, 1344426, 398, 459663, 131982, 33422, 142, 66190, 65934, 426382, 492176, 398, 459023, 131982, 33422, 142, 66190, 65934, 426894, 6543, 398, 6543, 131982, 33422,
      142, 66190, 65934, 6543, 6543, 398, 6543, 131982, 33422, 142, 66190, 65934, 6543, 6543, 398, 6543, 131982, 33422, 142, 66190, 65934, 6544, 6544, 398,
      459535, 131982, 33422, 142, 66190, 65934, 6544, 6544, 398, 6544, 131982, 33422, 142, 66190, 65934, 6544, 459151, 398, 6544, 131982, 33422, 142, 66190, 65934,
      426126, 426126, 426126, 426126, 426126, 426126, 142, 426126, 426126, 6544, 6544, 398, 459663, 131982, 33422, 142, 66190, 65934, 426382, 6544, 398, 459023, 131982, 33422,
      142, 66190, 65934, 426894, 885660, 398, 459663, 131982, 33422, 142, 66190, 65934, 45983, 951326, 398, 525201, 131982, 33422, 142, 66190, 65934, 852379, 459535, 398,
      492048, 131982, 33422, 142, 66190, 65934, 469791, 492304, 398, 459535, 131982, 33422, 142, 66190, 65934, 885148, 502559, 398, 492304, 131982, 33422, 142, 66190, 65934,
      918429, 459151, 398, 524945, 131982, 33422, 142, 66190, 65934, 426126, 426126, 426126, 426126, 426126, 426126, 142, 426126, 426126, 918557, 111521, 398, 459663, 131982, 33422,
      142, 66190, 65934, 426382, 492176, 398, 459023, 131982, 33422, 142, 66190, 65934, 426894, 146323, 398, 459663, 131982, 33422, 142, 66190, 65934, 146323, 146323, 398,
      525201, 131982, 33422, 142, 66190, 65934, 146323, 459535, 398, 492048, 131982, 33422, 142, 66190, 65934, 146323, 492304, 398, 459535, 131982, 33422, 142, 66190, 65934,
      146323, 146323, 398, 492304, 131982, 33422, 142, 66190, 65934, 146323, 459151, 398, 524945, 131982, 33422, 142, 66190, 65934, 426126, 426126, 426126, 426126, 426126, 426126,
      142, 426126, 426126, 146323, 146323, 398, 459663, 131982, 33422, 142, 66190, 65934, 426382, 492176, 398, 459023, 131982, 33422, 142, 66190, 65934, 426894, 43665, 398,
      459663, 131982, 33422, 142, 66190, 65934, 43666, 43666, 398, 525201, 131982, 33422, 142, 66190, 65934, 43666, 459535, 398, 492048, 131982, 33422, 142, 66190, 65934,
      43666, 492304, 398, 459535, 131982, 33422, 142, 66190, 65934, 43666, 43666, 398, 492304, 131982, 33422, 142, 66190, 65934, 43666, 459151, 398, 524945, 131982, 33422,
      142, 66190, 65934, 426126, 426126, 426126, 426126, 426126, 426126, 142, 426126, 426126, 43666, 43666, 398, 459663, 131982, 33422, 142, 66190, 65934, 426382, 492176, 398,
      459023, 131982, 33422, 142, 66190, 65934, 2190, 2190, 2190, 2190, 2190, 2190, 142, 2190, 2190, 2190, 2190, 2190, 2190, 2190, 2190, 142, 2190, 2190,
      2190, 2190, 2190, 2190, 2190, 2190, 142, 2190, 2190, 2190, 2190, 2190, 2190, 2190, 2190, 142, 2190, 2190, 2190, 2190, 2190, 2190, 2190, 2190,
      142, 2190, 2190, 2190, 2190, 2190, 2190, 2190, 2190, 142, 2190, 2190, 426126, 426126, 426126, 426126, 426126, 426126, 142, 426126, 426126, 2190, 2190, 2190,
      2190, 2190, 2190, 142, 2190, 2190, 2190, 2190, 2190, 2190, 2190, 2190, 142, 2190, 2190, 426894, 76434, 398, 459663, 131982, 33422, 142, 66190, 65934,
      76434, 76434, 398, 525201, 131982, 33422, 142, 66190, 65934, 76434, 459535, 398, 492048, 131982, 33422, 142, 66190, 65934, 76434, 492304, 398, 459535, 131982, 33422,
      142, 66190, 65934, 76435, 76435, 398, 492304, 131982, 33422, 142, 66190, 65934, 76435, 459151, 398, 524945, 131982, 33422, 142, 66190, 65934, 426126, 426126, 426126,
      426126, 426126, 426126, 142, 426126, 426126, 76435, 76435, 398, 459663, 131982, 33422, 142, 66190, 65934, 426382, 492176, 398, 459023, 131982, 33422, 142, 66190, 65934,
      426894, 72080, 398, 459663, 131982, 33422, 142, 66190, 65934, 72080, 72080, 398, 72080, 131982, 33422, 142, 66190, 65934, 72080, 459535, 398, 72080, 131982, 33422,
      142, 66190, 65934, 72080, 72080, 398, 459535, 131982, 33422, 142, 66190, 65934, 72081, 72081, 398, 492304, 131982, 33422, 142, 66190, 65934, 72081, 459151, 398,
      72081, 131982, 33422, 142, 66190, 65934, 426126, 426126, 426126, 426126, 426126, 426126, 142, 426126, 426126, 72081, 72081, 398, 459663, 131982, 33422, 142, 66190, 65934,
      426382, 492176, 398, 459023, 131982, 33422, 142, 66190, 65934
    ]
  | 14 => #[
      459663, 951198, 399, 492432, 131983, 33423, 143, 66191, 65935, 13214, 1016864, 399, 557970, 131983, 33423, 143, 66191, 65935, 917917, 492304, 399, 524817, 131983, 33423,
      143, 66191, 65935, 13215, 525073, 399, 492304, 131983, 33423, 143, 66191, 65935, 950686, 952749, 399, 525073, 131983, 33423, 143, 66191, 65935, 983967, 491920, 399,
      557714, 131983, 33423, 143, 66191, 65935, 458895, 458895, 458895, 458895, 458895, 458895, 143, 458895, 458895, 984095, 1442733, 399, 492432, 131983, 33423, 143, 66191, 65935,
      459151, 524945, 399, 491792, 131983, 33423, 143, 66191, 65935, 459663, 951198, 399, 492432, 131983, 33423, 143, 66191, 65935, 43950, 1016864, 399, 557970, 131983, 33423,
      143, 66191, 65935, 917917, 492304, 399, 524817, 131983, 33423, 143, 66191, 65935, 535328, 525073, 399, 492304, 131983, 33423, 143, 66191, 65935, 950686, 1508271, 399,
      525073, 131983, 33423, 143, 66191, 65935, 496031, 491920, 399, 557714, 131983, 33423, 143, 66191, 65935, 458895, 458895, 458895, 458895, 458895, 458895, 143, 458895, 458895,
      984095, 1442733, 399, 492432, 131983, 33423, 143, 66191, 65935, 459151, 524945, 399, 491792, 131983, 33423, 143, 66191, 65935, 459663, 6544, 399, 6544, 131983, 33423,
      143, 66191, 65935, 6544, 6544, 399, 6544, 131983, 33423, 143, 66191, 65935, 6544, 6544, 399, 6544, 131983, 33423, 143, 66191, 65935, 6545, 6545, 399,
      492304, 131983, 33423, 143, 66191, 65935, 6545, 6545, 399, 6545, 131983, 33423, 143, 66191, 65935, 6545, 491920, 399, 6545, 131983, 33423, 143, 66191, 65935,
      458895, 458895, 458895, 458895, 458895, 458895, 143, 458895, 458895, 6545, 6545, 399, 492432, 131983, 33423, 143, 66191, 65935, 459151, 6545, 399, 491792, 131983, 33423,
      143, 66191, 65935, 459663, 951198, 399, 492432, 131983, 33423, 143, 66191, 65935, 45985, 1016864, 399, 557970, 131983, 33423, 143, 66191, 65935, 917917, 492304, 399,
      524817, 131983, 33423, 143, 66191, 65935, 502561, 525073, 399, 492304, 131983, 33423, 143, 66191, 65935, 950686, 535329, 399, 525073, 131983, 33423, 143, 66191, 65935,
      983967, 491920, 399, 557714, 131983, 33423, 143, 66191, 65935, 458895, 458895, 458895, 458895, 458895, 458895, 143, 458895, 458895, 984095, 111523, 399, 492432, 131983, 33423,
      143, 66191, 65935, 459151, 524945, 399, 491792, 131983, 33423, 143, 66191, 65935, 459663, 146324, 399, 492432, 131983, 33423, 143, 66191, 65935, 146324, 146324, 399,
      557970, 131983, 33423, 143, 66191, 65935, 146324, 492304, 399, 524817, 131983, 33423, 143, 66191, 65935, 146324, 525073, 399, 492304, 131983, 33423, 143, 66191, 65935,
      146324, 146324, 399, 525073, 131983, 33423, 143, 66191, 65935, 146324, 491920, 399, 557714, 131983, 33423, 143, 66191, 65935, 458895, 458895, 458895, 458895, 458895, 458895,
      143, 458895, 458895, 146324, 146324, 399, 492432, 131983, 33423, 143, 66191, 65935, 459151, 524945, 399, 491792, 131983, 33423, 143, 66191, 65935, 459663, 43666, 399,
      492432, 131983, 33423, 143, 66191, 65935, 43667, 43667, 399, 557970, 131983, 33423, 143, 66191, 65935, 43667, 492304, 399, 524817, 131983, 33423, 143, 66191, 65935,
      43667, 525073, 399, 492304, 131983, 33423, 143, 66191, 65935, 43667, 43667, 399, 525073, 131983, 33423, 143, 66191, 65935, 43667, 491920, 399, 557714, 131983, 33423,
      143, 66191, 65935, 458895, 458895, 458895, 458895, 458895, 458895, 143, 458895, 458895, 43667, 43667, 399, 492432, 131983, 33423, 143, 66191, 65935, 459151, 524945, 399,
      491792, 131983, 33423, 143, 66191, 65935, 2191, 2191, 2191, 2191, 2191, 2191, 143, 2191, 2191, 2191, 2191, 2191, 2191, 2191, 2191, 143, 2191, 2191,
      2191, 2191, 2191, 2191, 2191, 2191, 143, 2191, 2191, 2191, 2191, 2191, 2191, 2191, 2191, 143, 2191, 2191, 2191, 2191, 2191, 2191, 2191, 2191,
      143, 2191, 2191, 2191, 2191, 2191, 2191, 2191, 2191, 143, 2191, 2191, 458895, 458895, 458895, 458895, 458895, 458895, 143, 458895, 458895, 2191, 2191, 2191,
      2191, 2191, 2191, 143, 2191, 2191, 2191, 2191, 2191, 2191, 2191, 2191, 143, 2191, 2191, 459663, 76435, 399, 492432, 131983, 33423, 143, 66191, 65935,
      76435, 76435, 399, 557970, 131983, 33423, 143, 66191, 65935, 76435, 492304, 399, 524817, 131983, 33423, 143, 66191, 65935, 76435, 525073, 399, 492304, 131983, 33423,
      143, 66191, 65935, 76436, 76436, 399, 525073, 131983, 33423, 143, 66191, 65935, 76436, 491920, 399, 557714, 131983, 33423, 143, 66191, 65935, 458895, 458895, 458895,
      458895, 458895, 458895, 143, 458895, 458895, 76436, 76436, 399, 492432, 131983, 33423, 143, 66191, 65935, 459151, 524945, 399, 491792, 131983, 33423, 143, 66191, 65935,
      459663, 72081, 399, 492432, 131983, 33423, 143, 66191, 65935, 72081, 72081, 399, 72081, 131983, 33423, 143, 66191, 65935, 72081, 492304, 399, 72081, 131983, 33423,
      143, 66191, 65935, 72081, 72081, 399, 492304, 131983, 33423, 143, 66191, 65935, 72082, 72082, 399, 525073, 131983, 33423, 143, 66191, 65935, 72082, 491920, 399,
      72082, 131983, 33423, 143, 66191, 65935, 458895, 458895, 458895, 458895, 458895, 458895, 143, 458895, 458895, 72082, 72082, 399, 492432, 131983, 33423, 143, 66191, 65935,
      459151, 524945, 399, 491792, 131983, 33423, 143, 66191, 65935
    ]
  | 15 => #[
      492432, 1016736, 400, 525201, 131984, 33424, 144, 66192, 65936, 13216, 1082402, 400, 590739, 131984, 33424, 144, 66192, 65936, 983455, 525073, 400, 557586, 131984, 33424,
      144, 66192, 65936, 13217, 557842, 400, 525073, 131984, 33424, 144, 66192, 65936, 1016224, 1018288, 400, 557842, 131984, 33424, 144, 66192, 65936, 1049505, 524689, 400,
      590483, 131984, 33424, 144, 66192, 65936, 491664, 491664, 491664, 491664, 491664, 491664, 144, 491664, 491664, 1049633, 1541040, 400, 525201, 131984, 33424, 144, 66192, 65936,
      491920, 557714, 400, 524561, 131984, 33424, 144, 66192, 65936, 492432, 1016736, 400, 525201, 131984, 33424, 144, 66192, 65936, 43953, 1082402, 400, 590739, 131984, 33424,
      144, 66192, 65936, 983455, 525073, 400, 557586, 131984, 33424, 144, 66192, 65936, 568098, 557842, 400, 525073, 131984, 33424, 144, 66192, 65936, 1016224, 1606578, 400,
      557842, 131984, 33424, 144, 66192, 65936, 528801, 524689, 400, 590483, 131984, 33424, 144, 66192, 65936, 491664, 491664, 491664, 491664, 491664, 491664, 144, 491664, 491664,
      1049633, 1541040, 400, 525201, 131984, 33424, 144, 66192, 65936, 491920, 557714, 400, 524561, 131984, 33424, 144, 66192, 65936, 492432, 6545, 400, 6545, 131984, 33424,
      144, 66192, 65936, 6545, 6545, 400, 6545, 131984, 33424, 144, 66192, 65936, 6545, 6545, 400, 6545, 131984, 33424, 144, 66192, 65936, 6546, 6546, 400,
      525073, 131984, 33424, 144, 66192, 65936, 6546, 6546, 400, 6546, 131984, 33424, 144, 66192, 65936, 6546, 524689, 400, 6546, 131984, 33424, 144, 66192, 65936,
      491664, 491664, 491664, 491664, 491664, 491664, 144, 491664, 491664, 6546, 6546, 400, 525201, 131984, 33424, 144, 66192, 65936, 491920, 6546, 400, 524561, 131984, 33424,
      144, 66192, 65936, 492432, 1016736, 400, 525201, 131984, 33424, 144, 66192, 65936, 45987, 1082402, 400, 590739, 131984, 33424, 144, 66192, 65936, 983455, 525073, 400,
      557586, 131984, 33424, 144, 66192, 65936, 535331, 557842, 400, 525073, 131984, 33424, 144, 66192, 65936, 1016224, 568099, 400, 557842, 131984, 33424, 144, 66192, 65936,
      1049505, 524689, 400, 590483, 131984, 33424, 144, 66192, 65936, 491664, 491664, 491664, 491664, 491664, 491664, 144, 491664, 491664, 1049633, 111525, 400, 525201, 131984, 33424,
      144, 66192, 65936, 491920, 557714, 400, 524561, 131984, 33424, 144, 66192, 65936, 492432, 146325, 400, 525201, 131984, 33424, 144, 66192, 65936, 146325, 146325, 400,
      590739, 131984, 33424, 144, 66192, 65936, 146325, 525073, 400, 557586, 131984, 33424, 144, 66192, 65936, 146325, 557842, 400, 525073, 131984, 33424, 144, 66192, 65936,
      146325, 146325, 400, 557842, 131984, 33424, 144, 66192, 65936, 146325, 524689, 400, 590483, 131984, 33424, 144, 66192, 65936, 491664, 491664, 491664, 491664, 491664, 491664,
      144, 491664, 491664, 146325, 146325, 400, 525201, 131984, 33424, 144, 66192, 65936, 491920, 557714, 400, 524561, 131984, 33424, 144, 66192, 65936, 492432, 43667, 400,
      525201, 131984, 33424, 144, 66192, 65936, 43668, 43668, 400, 590739, 131984, 33424, 144, 66192, 65936, 43668, 525073, 400, 557586, 131984, 33424, 144, 66192, 65936,
      43668, 557842, 400, 525073, 131984, 33424, 144, 66192, 65936, 43668, 43668, 400, 557842, 131984, 33424, 144, 66192, 65936, 43668, 524689, 400, 590483, 131984, 33424,
      144, 66192, 65936, 491664, 491664, 491664, 491664, 491664, 491664, 144, 491664, 491664, 43668, 43668, 400, 525201, 131984, 33424, 144, 66192, 65936, 491920, 557714, 400,
      524561, 131984, 33424, 144, 66192, 65936, 2192, 2192, 2192, 2192, 2192, 2192, 144, 2192, 2192, 2192, 2192, 2192, 2192, 2192, 2192, 144, 2192, 2192,
      2192, 2192, 2192, 2192, 2192, 2192, 144, 2192, 2192, 2192, 2192, 2192, 2192, 2192, 2192, 144, 2192, 2192, 2192, 2192, 2192, 2192, 2192, 2192,
      144, 2192, 2192, 2192, 2192, 2192, 2192, 2192, 2192, 144, 2192, 2192, 491664, 491664, 491664, 491664, 491664, 491664, 144, 491664, 491664, 2192, 2192, 2192,
      2192, 2192, 2192, 144, 2192, 2192, 2192, 2192, 2192, 2192, 2192, 2192, 144, 2192, 2192, 492432, 76436, 400, 525201, 131984, 33424, 144, 66192, 65936,
      76436, 76436, 400, 590739, 131984, 33424, 144, 66192, 65936, 76436, 525073, 400, 557586, 131984, 33424, 144, 66192, 65936, 76436, 557842, 400, 525073, 131984, 33424,
      144, 66192, 65936, 76437, 76437, 400, 557842, 131984, 33424, 144, 66192, 65936, 76437, 524689, 400, 590483, 131984, 33424, 144, 66192, 65936, 491664, 491664, 491664,
      491664, 491664, 491664, 144, 491664, 491664, 76437, 76437, 400, 525201, 131984, 33424, 144, 66192, 65936, 491920, 557714, 400, 524561, 131984, 33424, 144, 66192, 65936,
      492432, 72082, 400, 525201, 131984, 33424, 144, 66192, 65936, 72082, 72082, 400, 72082, 131984, 33424, 144, 66192, 65936, 72082, 525073, 400, 72082, 131984, 33424,
      144, 66192, 65936, 72082, 72082, 400, 525073, 131984, 33424, 144, 66192, 65936, 72083, 72083, 400, 557842, 131984, 33424, 144, 66192, 65936, 72083, 524689, 400,
      72083, 131984, 33424, 144, 66192, 65936, 491664, 491664, 491664, 491664, 491664, 491664, 144, 491664, 491664, 72083, 72083, 400, 525201, 131984, 33424, 144, 66192, 65936,
      491920, 557714, 400, 524561, 131984, 33424, 144, 66192, 65936
    ]
  | _ => #[]

private def leadingTable : ℕ → Array ℕ
  | 1 => #[
      2945, 70019, 385, 101124, 35460, 33410, 129, 35074, 65923, 35586, 72067, 385, 35202, 72068, 33410, 129, 66179, 65923, 4482, 6532, 385, 6532, 35203, 33410,
      129, 66179, 65923, 37378, 37251, 385, 35202, 72068, 33410, 129, 66179, 65923, 37250, 68483, 385, 67971, 37252, 33410, 129, 66179, 35074, 70019, 35586, 385,
      67971, 131973, 33410, 129, 35203, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 37250, 35074, 385, 41477, 101125, 33410, 129, 66179, 65923,
      2433, 35074, 385, 68356, 35460, 33410, 129, 66179, 65923, 2945, 35330, 385, 35331, 35203, 33410, 129, 66179, 35074, 35842, 68099, 385, 35074, 102788, 33410,
      129, 66179, 65923, 4482, 35202, 385, 6532, 67971, 35074, 129, 66179, 65923, 37122, 37122, 385, 37123, 37123, 33410, 129, 37123, 37123, 35202, 70019, 385,
      102788, 35203, 33410, 129, 66179, 65923, 37122, 37123, 385, 37123, 37123, 33410, 129, 37123, 37123, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177,
      69890, 35586, 385, 69891, 69891, 33410, 129, 69891, 69891, 2433, 103044, 385, 100868, 35203, 33410, 129, 66179, 65923, 2945, 35202, 385, 100868, 35460, 35074,
      129, 66179, 65923, 37250, 68611, 385, 72069, 72069, 33410, 129, 66179, 35074, 4482, 68483, 385, 68356, 35203, 33410, 129, 66179, 65923, 35458, 68227, 385,
      35074, 102788, 33410, 129, 66179, 65923, 35074, 68355, 385, 70020, 37252, 33410, 129, 67971, 65923, 35074, 37251, 385, 67971, 67971, 33410, 129, 35074, 65923,
      2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 35074, 39300, 385, 68099, 68228, 33410, 129, 66179, 65923, 2433, 35715, 385, 35202, 35460, 33410,
      129, 66179, 67843, 2945, 35586, 385, 37252, 35203, 33410, 129, 35203, 67843, 69890, 69891, 385, 69891, 69891, 33410, 129, 35074, 67843, 35330, 35074, 385,
      6533, 70020, 33410, 129, 66179, 35074, 35330, 35074, 385, 133893, 100996, 33410, 129, 67843, 67843, 35586, 170502, 385, 100996, 35203, 33410, 129, 67843, 65923,
      35586, 35330, 385, 35331, 70020, 33410, 129, 67843, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 72581, 35202, 385, 102788, 131973, 35074,
      129, 67843, 65923, 2433, 35843, 385, 68228, 35203, 33410, 129, 67843, 65923, 2945, 68355, 385, 35717, 35460, 33410, 129, 67971, 65923, 69891, 69891, 385,
      69891, 69891, 33410, 129, 69891, 69891, 35714, 35586, 385, 70020, 35203, 33410, 129, 35203, 65923, 35458, 68099, 385, 35588, 70020, 33410, 129, 66179, 35074,
      35458, 68099, 385, 101124, 37252, 33410, 129, 66179, 65923, 137604, 35202, 385, 102788, 102788, 35074, 129, 67971, 65923, 2177, 2177, 2177, 2177, 2177, 2177,
      129, 2177, 2177, 35202, 70148, 385, 67971, 101125, 33410, 129, 66179, 65923, 2433, 67971, 385, 35074, 35460, 33410, 129, 66179, 65923, 2945, 69891, 385,
      69891, 69891, 33410, 129, 35074, 65923, 35586, 67971, 385, 35202, 102788, 33410, 129, 66179, 65923, 35586, 67971, 385, 102788, 67971, 33410, 129, 66179, 65923,
      37379, 67971, 385, 35202, 131973, 33410, 129, 66179, 65923, 37251, 67971, 385, 70020, 35203, 33410, 129, 66179, 35074, 37763, 35586, 385, 37252, 104837, 33410,
      129, 35203, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 35330, 35074, 385, 100868, 133893, 33410, 129, 66179, 65923, 2433, 35074, 385,
      69891, 69891, 33410, 129, 66179, 65923, 34945, 34945, 34945, 34945, 34945, 34945, 129, 34945, 34945, 34945, 34945, 34945, 34945, 34945, 34945, 129, 34945, 34945,
      34945, 34945, 34945, 34945, 34945, 34945, 129, 34945, 34945, 34945, 34945, 34945, 34945, 34945, 34945, 129, 34945, 34945, 34945, 34945, 34945, 34945, 34945, 34945,
      129, 34945, 34945, 34945, 34945, 34945, 34945, 34945, 34945, 129, 34945, 34945, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 34945, 34945, 34945,
      34945, 34945, 34945, 129, 34945, 34945, 34945, 34945, 34945, 34945, 34945, 34945, 129, 34945, 34945, 2945, 35202, 385, 68099, 35203, 35074, 129, 66179, 65923,
      35714, 69891, 385, 69891, 69891, 33410, 129, 67971, 35074, 4483, 101252, 385, 6533, 35460, 33410, 129, 66179, 65923, 35842, 102659, 385, 35074, 102659, 33410,
      129, 66179, 65923, 35074, 102659, 385, 102659, 102659, 33410, 129, 66179, 65923, 35074, 102659, 385, 102659, 102659, 33410, 129, 35074, 65923, 2177, 2177, 2177,
      2177, 2177, 2177, 129, 2177, 2177, 35074, 69891, 385, 67843, 69891, 33410, 129, 66179, 65923, 2433, 102659, 385, 35202, 102659, 33410, 129, 66179, 65923,
      2945, 35586, 385, 67843, 35460, 33410, 129, 35203, 65923, 35202, 70020, 385, 67843, 100996, 33410, 129, 35074, 65923, 35202, 35074, 385, 67843, 35203, 33410,
      129, 66179, 35074, 35330, 35074, 385, 67843, 100740, 33410, 129, 66179, 65923, 35458, 100996, 385, 67843, 100740, 33410, 129, 66179, 67843, 35586, 35330, 385,
      67843, 100740, 33410, 129, 66179, 67843, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 68611, 35202, 385, 67843, 100740, 35074, 129, 66179, 67843,
      2433, 35843, 385, 67843, 100740, 33410, 129, 66179, 67843
    ]
  | 2 => #[
      2945, 37765, 385, 135685, 35203, 33410, 129, 66179, 65923, 68483, 170759, 385, 70149, 100740, 33410, 129, 66179, 65923, 4483, 35586, 385, 102788, 67971, 33410,
      129, 35203, 65923, 68483, 37894, 385, 70020, 100740, 33410, 129, 66179, 35074, 37251, 101252, 385, 104838, 35203, 33410, 129, 66179, 65923, 70019, 35202, 385,
      100868, 100740, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 68483, 68355, 385, 100868, 100996, 33410, 129, 67843, 65923,
      2433, 68227, 385, 35074, 35203, 33410, 129, 67843, 65923, 2945, 37765, 385, 100996, 35203, 33410, 129, 66179, 65923, 138247, 68355, 385, 68099, 101125, 33410,
      129, 67971, 65923, 4483, 35586, 385, 67971, 35460, 33410, 129, 35203, 65923, 136069, 70148, 385, 67971, 100996, 33410, 129, 66179, 35074, 37251, 270856, 385,
      68485, 35203, 33410, 129, 66179, 65923, 102788, 35202, 385, 68099, 68228, 35074, 129, 66179, 67843, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177,
      70019, 136069, 385, 101124, 131973, 33410, 129, 66179, 67843, 2433, 68227, 385, 35074, 35203, 33410, 129, 66179, 67843, 2945, 68355, 385, 100868, 35203, 33410,
      129, 67971, 65923, 102916, 102788, 385, 100868, 68228, 33410, 129, 66179, 65923, 4483, 35586, 385, 100868, 67971, 33410, 129, 35203, 65923, 102788, 68099, 385,
      100868, 131973, 33410, 129, 66179, 35074, 37251, 68099, 385, 133637, 35203, 33410, 129, 66179, 65923, 236296, 35202, 385, 133637, 101125, 35074, 129, 67971, 65923,
      2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 137734, 70148, 385, 67971, 133893, 33410, 129, 66179, 65923, 2433, 67971, 385, 35074, 35203, 33410,
      129, 66179, 65923, 2945, 133893, 385, 68356, 35203, 33410, 129, 66179, 65923, 170887, 101124, 385, 234376, 101125, 33410, 129, 66179, 65923, 4484, 35586, 385,
      133893, 35460, 33410, 129, 35203, 65923, 103300, 101124, 385, 100996, 133893, 33410, 129, 66179, 35074, 37252, 68355, 385, 168454, 35203, 33410, 129, 67971, 65923,
      135941, 35202, 385, 135557, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 70148, 68483, 385, 68356, 133765, 33410,
      129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 66179, 65923, 2945, 37766, 385, 133893, 35203, 33410, 129, 66179, 65923, 168326, 171017, 385,
      166918, 100740, 33410, 129, 66179, 65923, 4484, 35586, 385, 68099, 67971, 33410, 129, 35203, 65923, 168326, 68355, 385, 35588, 100740, 33410, 129, 67971, 35074,
      37252, 101380, 385, 68356, 35203, 33410, 129, 66179, 65923, 70532, 35202, 385, 100996, 100740, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177,
      129, 2177, 2177, 70660, 101124, 385, 70021, 100996, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 100740, 385,
      35717, 35203, 33410, 129, 66179, 65923, 102788, 100740, 385, 133765, 101125, 33410, 129, 66179, 65923, 4484, 35586, 385, 133765, 35460, 33410, 129, 35203, 65923,
      135941, 100740, 385, 35588, 100996, 33410, 129, 66179, 35074, 37252, 100740, 385, 101124, 35203, 33410, 129, 66179, 65923, 102660, 35202, 385, 102660, 102660, 35074,
      129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 102916, 68355, 385, 133765, 131973, 33410, 129, 67843, 65923, 2433, 68227, 385,
      35074, 35203, 33410, 129, 67843, 65923, 67713, 67713, 67713, 67713, 67713, 67713, 129, 67713, 67713, 67713, 67713, 67713, 67713, 67713, 67713, 129, 67713, 67713,
      67713, 67713, 67713, 67713, 67713, 67713, 129, 67713, 67713, 67713, 67713, 67713, 67713, 67713, 67713, 129, 67713, 67713, 67713, 67713, 67713, 67713, 67713, 67713,
      129, 67713, 67713, 67713, 67713, 67713, 67713, 67713, 67713, 129, 67713, 67713, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 67713, 67713, 67713,
      67713, 67713, 67713, 129, 67713, 67713, 67713, 67713, 67713, 67713, 67713, 67713, 129, 67713, 67713, 2945, 68355, 385, 35717, 35203, 33410, 129, 67971, 65923,
      103300, 170504, 385, 101124, 101125, 33410, 129, 66179, 65923, 4484, 35586, 385, 100996, 35460, 33410, 129, 35203, 65923, 70532, 68099, 385, 35588, 133893, 33410,
      129, 66179, 35074, 37252, 68099, 385, 135557, 35203, 33410, 129, 66179, 65923, 102916, 35202, 385, 168326, 68228, 35074, 129, 67971, 65923, 2177, 2177, 2177,
      2177, 2177, 2177, 129, 2177, 2177, 102916, 102788, 385, 67971, 131973, 33410, 129, 66179, 65923, 2433, 67971, 385, 35074, 35203, 33410, 129, 66179, 65923,
      2945, 135557, 385, 100612, 35203, 33410, 129, 66179, 65923, 67971, 133765, 385, 100612, 100740, 33410, 129, 66179, 65923, 67971, 35586, 385, 100612, 67971, 33410,
      129, 35203, 65923, 67971, 102660, 385, 100612, 102660, 33410, 129, 66179, 35074, 67971, 68355, 385, 100612, 35203, 33410, 129, 67971, 65923, 67971, 35202, 385,
      100612, 100740, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 67971, 68483, 385, 100612, 100996, 33410, 129, 66179, 65923,
      2433, 68227, 385, 35074, 35203, 33410, 129, 66179, 65923
    ]
  | 3 => #[
      2945, 37766, 385, 35717, 35203, 33410, 129, 66179, 65923, 101252, 136199, 385, 166790, 133509, 33410, 129, 66179, 65923, 4484, 35586, 385, 68099, 35460, 33410,
      129, 35203, 65923, 101252, 68355, 385, 100868, 100996, 33410, 129, 67971, 35074, 37252, 168838, 385, 100868, 35203, 33410, 129, 66179, 65923, 101252, 35202, 385,
      100868, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 101252, 168838, 385, 70021, 133509, 33410, 129, 66179, 65923,
      2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 37766, 385, 35717, 35203, 33410, 129, 66179, 65923, 271372, 136070, 385, 168454, 101125, 33410,
      129, 66179, 65923, 4484, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 138249, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37252, 267145, 385,
      68356, 35203, 33410, 129, 66179, 65923, 135557, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177,
      136069, 168454, 385, 101124, 133765, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 133893, 385, 35717, 35203, 33410,
      129, 66179, 65923, 135685, 135557, 385, 134021, 101125, 33410, 129, 66179, 65923, 4484, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 135557, 68355, 385,
      35588, 100996, 33410, 129, 67971, 35074, 37252, 101380, 385, 68356, 35203, 33410, 129, 66179, 65923, 70533, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923,
      2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 70661, 101124, 385, 133637, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410,
      129, 67971, 65923, 2945, 101380, 385, 35717, 35203, 33410, 129, 66179, 65923, 236553, 166662, 385, 166790, 101125, 33410, 129, 66179, 65923, 4485, 35586, 385,
      68099, 35460, 33410, 129, 35203, 65923, 136069, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37253, 166662, 385, 68356, 35203, 33410, 129, 66179, 65923,
      70533, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 70661, 102918, 385, 35717, 131973, 33410,
      129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 37767, 385, 35717, 35203, 33410, 129, 66179, 65923, 233864, 103431, 385,
      101253, 133509, 33410, 129, 66179, 65923, 4485, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 233864, 68355, 385, 35588, 100996, 33410, 129, 67971, 35074,
      37253, 137609, 385, 68356, 35203, 33410, 129, 66179, 65923, 70533, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177,
      129, 2177, 2177, 70661, 136199, 385, 35717, 133509, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 133509, 385,
      133893, 35203, 33410, 129, 66179, 65923, 135557, 133509, 385, 133893, 101125, 33410, 129, 66179, 65923, 4485, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923,
      168710, 68355, 385, 100868, 133893, 33410, 129, 67971, 35074, 37253, 133509, 385, 100868, 35203, 33410, 129, 66179, 65923, 135429, 35202, 385, 100868, 68228, 35074,
      129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 135685, 133509, 385, 35717, 133765, 33410, 129, 66179, 65923, 2433, 68227, 385,
      35074, 35203, 33410, 129, 67971, 65923, 100481, 100481, 100481, 100481, 100481, 100481, 129, 100481, 100481, 100481, 100481, 100481, 100481, 100481, 100481, 129, 100481, 100481,
      100481, 100481, 100481, 100481, 100481, 100481, 129, 100481, 100481, 100481, 100481, 100481, 100481, 100481, 100481, 129, 100481, 100481, 100481, 100481, 100481, 100481, 100481, 100481,
      129, 100481, 100481, 100481, 100481, 100481, 100481, 100481, 100481, 129, 100481, 100481, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 100481, 100481, 100481,
      100481, 100481, 100481, 129, 100481, 100481, 100481, 100481, 100481, 100481, 100481, 100481, 129, 100481, 100481, 2945, 37767, 385, 35717, 35203, 33410, 129, 66179, 65923,
      136069, 168454, 385, 135687, 101125, 33410, 129, 66179, 65923, 4485, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 168966, 68355, 385, 35588, 133893, 33410,
      129, 67971, 35074, 37253, 101380, 385, 68356, 35203, 33410, 129, 66179, 65923, 135685, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177,
      2177, 2177, 2177, 129, 2177, 2177, 70661, 101124, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923,
      2945, 101380, 385, 133381, 35203, 33410, 129, 66179, 65923, 100740, 166534, 385, 133381, 133509, 33410, 129, 66179, 65923, 100740, 35586, 385, 68099, 35460, 33410,
      129, 35203, 65923, 100740, 68355, 385, 35588, 100996, 33410, 129, 67971, 35074, 100740, 166534, 385, 68356, 35203, 33410, 129, 66179, 65923, 100740, 35202, 385,
      100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 100740, 102918, 385, 133381, 133509, 33410, 129, 66179, 65923,
      2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923
    ]
  | 4 => #[
      2945, 37767, 385, 35717, 35203, 33410, 129, 66179, 65923, 134021, 103432, 385, 101253, 101125, 33410, 129, 66179, 65923, 4485, 35586, 385, 68099, 35460, 33410,
      129, 35203, 65923, 134021, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37253, 201607, 385, 68356, 35203, 33410, 129, 66179, 65923, 134021, 35202, 385,
      100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 134021, 201607, 385, 35717, 133765, 33410, 129, 66179, 65923,
      2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 37767, 385, 35717, 35203, 33410, 129, 66179, 65923, 336911, 168839, 385, 101253, 101125, 33410,
      129, 66179, 65923, 4485, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 171019, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37253, 300042, 385,
      68356, 35203, 33410, 129, 66179, 65923, 168326, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177,
      168838, 201223, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 166662, 385, 35717, 35203, 33410,
      129, 66179, 65923, 168454, 168326, 385, 101253, 101125, 33410, 129, 66179, 65923, 4485, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 168326, 68355, 385,
      35588, 133893, 33410, 129, 67971, 35074, 37253, 166662, 385, 68356, 35203, 33410, 129, 66179, 65923, 70534, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923,
      2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 70662, 166662, 385, 35717, 133765, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410,
      129, 67971, 65923, 2945, 199431, 385, 35717, 35203, 33410, 129, 66179, 65923, 302091, 199431, 385, 133893, 101125, 33410, 129, 66179, 65923, 4486, 35586, 385,
      68099, 35460, 33410, 129, 35203, 65923, 168838, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37254, 199431, 385, 68356, 35203, 33410, 129, 66179, 65923,
      70534, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 70662, 199431, 385, 35717, 131973, 33410,
      129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 37768, 385, 35717, 35203, 33410, 129, 66179, 65923, 299402, 103432, 385,
      101253, 101125, 33410, 129, 66179, 65923, 4486, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 299402, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074,
      37254, 170379, 385, 68356, 35203, 33410, 129, 66179, 65923, 70534, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177,
      129, 2177, 2177, 70662, 201608, 385, 35717, 133765, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 166278, 385,
      35717, 35203, 33410, 129, 66179, 65923, 168326, 166278, 385, 101253, 101125, 33410, 129, 66179, 65923, 4486, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923,
      201479, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37254, 166278, 385, 68356, 35203, 33410, 129, 66179, 65923, 168198, 35202, 385, 100996, 68228, 35074,
      129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 168454, 166278, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385,
      35074, 35203, 33410, 129, 67971, 65923, 133249, 133249, 133249, 133249, 133249, 133249, 129, 133249, 133249, 133249, 133249, 133249, 133249, 133249, 133249, 129, 133249, 133249,
      133249, 133249, 133249, 133249, 133249, 133249, 129, 133249, 133249, 133249, 133249, 133249, 133249, 133249, 133249, 129, 133249, 133249, 133249, 133249, 133249, 133249, 133249, 133249,
      129, 133249, 133249, 133249, 133249, 133249, 133249, 133249, 133249, 129, 133249, 133249, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 133249, 133249, 133249,
      133249, 133249, 133249, 129, 133249, 133249, 133249, 133249, 133249, 133249, 133249, 133249, 129, 133249, 133249, 2945, 37768, 385, 35717, 35203, 33410, 129, 66179, 65923,
      168838, 201223, 385, 101253, 101125, 33410, 129, 66179, 65923, 4486, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 201735, 68355, 385, 35588, 133893, 33410,
      129, 67971, 35074, 37254, 201608, 385, 68356, 35203, 33410, 129, 66179, 65923, 168454, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177,
      2177, 2177, 2177, 129, 2177, 2177, 70662, 201095, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923,
      2945, 199303, 385, 35717, 35203, 33410, 129, 66179, 65923, 133509, 199303, 385, 133893, 101125, 33410, 129, 66179, 65923, 133509, 35586, 385, 68099, 35460, 33410,
      129, 35203, 65923, 133509, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 133509, 199303, 385, 68356, 35203, 33410, 129, 66179, 65923, 133509, 35202, 385,
      100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 133509, 199303, 385, 35717, 133765, 33410, 129, 66179, 65923,
      2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923
    ]
  | 5 => #[
      2945, 37768, 385, 35717, 35203, 33410, 129, 66179, 65923, 166790, 103433, 385, 101253, 101125, 33410, 129, 66179, 65923, 4486, 35586, 385, 68099, 35460, 33410,
      129, 35203, 65923, 166790, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37254, 234376, 385, 68356, 35203, 33410, 129, 66179, 65923, 166790, 35202, 385,
      100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 166790, 234376, 385, 35717, 131973, 33410, 129, 66179, 65923,
      2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 37768, 385, 35717, 35203, 33410, 129, 66179, 65923, 402450, 201608, 385, 101253, 101125, 33410,
      129, 66179, 65923, 4486, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 203789, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37254, 138126, 385,
      68356, 35203, 33410, 129, 66179, 65923, 201095, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177,
      201607, 233992, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 199431, 385, 35717, 35203, 33410,
      129, 66179, 65923, 201223, 201095, 385, 101253, 101125, 33410, 129, 66179, 65923, 4486, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 201095, 68355, 385,
      35588, 133893, 33410, 129, 67971, 35074, 37254, 199431, 385, 68356, 35203, 33410, 129, 66179, 65923, 70535, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923,
      2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 70663, 199431, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410,
      129, 67971, 65923, 2945, 232200, 385, 35717, 35203, 33410, 129, 66179, 65923, 367629, 232200, 385, 101253, 101125, 33410, 129, 66179, 65923, 4487, 35586, 385,
      68099, 35460, 33410, 129, 35203, 65923, 201607, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37255, 232200, 385, 68356, 35203, 33410, 129, 66179, 65923,
      70535, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 70663, 232200, 385, 35717, 131973, 33410,
      129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 37769, 385, 35717, 35203, 33410, 129, 66179, 65923, 364940, 103433, 385,
      101253, 101125, 33410, 129, 66179, 65923, 4487, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 364940, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074,
      37255, 203149, 385, 68356, 35203, 33410, 129, 66179, 65923, 70535, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177,
      129, 2177, 2177, 70663, 234377, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 199047, 385,
      35717, 35203, 33410, 129, 66179, 65923, 201095, 199047, 385, 101253, 101125, 33410, 129, 66179, 65923, 4487, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923,
      234248, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37255, 199047, 385, 68356, 35203, 33410, 129, 66179, 65923, 200967, 35202, 385, 100996, 68228, 35074,
      129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 201223, 199047, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385,
      35074, 35203, 33410, 129, 67971, 65923, 166017, 166017, 166017, 166017, 166017, 166017, 129, 166017, 166017, 166017, 166017, 166017, 166017, 166017, 166017, 129, 166017, 166017,
      166017, 166017, 166017, 166017, 166017, 166017, 129, 166017, 166017, 166017, 166017, 166017, 166017, 166017, 166017, 129, 166017, 166017, 166017, 166017, 166017, 166017, 166017, 166017,
      129, 166017, 166017, 166017, 166017, 166017, 166017, 166017, 166017, 129, 166017, 166017, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 166017, 166017, 166017,
      166017, 166017, 166017, 129, 166017, 166017, 166017, 166017, 166017, 166017, 166017, 166017, 129, 166017, 166017, 2945, 37769, 385, 35717, 35203, 33410, 129, 66179, 65923,
      201607, 233992, 385, 101253, 101125, 33410, 129, 66179, 65923, 4487, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 234504, 68355, 385, 35588, 133893, 33410,
      129, 67971, 35074, 37255, 234377, 385, 68356, 35203, 33410, 129, 66179, 65923, 201223, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177,
      2177, 2177, 2177, 129, 2177, 2177, 70663, 233864, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923,
      2945, 232072, 385, 35717, 35203, 33410, 129, 66179, 65923, 166278, 232072, 385, 101253, 101125, 33410, 129, 66179, 65923, 166278, 35586, 385, 68099, 35460, 33410,
      129, 35203, 65923, 166278, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 166278, 232072, 385, 68356, 35203, 33410, 129, 66179, 65923, 166278, 35202, 385,
      100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 166278, 232072, 385, 35717, 131973, 33410, 129, 66179, 65923,
      2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923
    ]
  | 6 => #[
      2945, 37769, 385, 35717, 35203, 33410, 129, 66179, 65923, 199559, 103434, 385, 101253, 101125, 33410, 129, 66179, 65923, 4487, 35586, 385, 68099, 35460, 33410,
      129, 35203, 65923, 199559, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37255, 267145, 385, 68356, 35203, 33410, 129, 66179, 65923, 199559, 35202, 385,
      100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 199559, 267145, 385, 35717, 131973, 33410, 129, 66179, 65923,
      2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 37769, 385, 35717, 35203, 33410, 129, 66179, 65923, 467989, 234377, 385, 101253, 101125, 33410,
      129, 66179, 65923, 4487, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 236559, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37255, 138128, 385,
      68356, 35203, 33410, 129, 66179, 65923, 233864, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177,
      234376, 266761, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 232200, 385, 35717, 35203, 33410,
      129, 66179, 65923, 233992, 233864, 385, 101253, 101125, 33410, 129, 66179, 65923, 4487, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 233864, 68355, 385,
      35588, 133893, 33410, 129, 67971, 35074, 37255, 232200, 385, 68356, 35203, 33410, 129, 66179, 65923, 70536, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923,
      2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 70664, 232200, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410,
      129, 67971, 65923, 2945, 264969, 385, 35717, 35203, 33410, 129, 66179, 65923, 433167, 264969, 385, 101253, 101125, 33410, 129, 66179, 65923, 4488, 35586, 385,
      68099, 35460, 33410, 129, 35203, 65923, 234376, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37256, 264969, 385, 68356, 35203, 33410, 129, 66179, 65923,
      70536, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 70664, 264969, 385, 35717, 131973, 33410,
      129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 37770, 385, 35717, 35203, 33410, 129, 66179, 65923, 430478, 103434, 385,
      101253, 101125, 33410, 129, 66179, 65923, 4488, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 430478, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074,
      37256, 235919, 385, 68356, 35203, 33410, 129, 66179, 65923, 70536, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177,
      129, 2177, 2177, 70664, 267146, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 231816, 385,
      35717, 35203, 33410, 129, 66179, 65923, 233864, 231816, 385, 101253, 101125, 33410, 129, 66179, 65923, 4488, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923,
      267017, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37256, 231816, 385, 68356, 35203, 33410, 129, 66179, 65923, 233736, 35202, 385, 100996, 68228, 35074,
      129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 233992, 231816, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385,
      35074, 35203, 33410, 129, 67971, 65923, 198785, 198785, 198785, 198785, 198785, 198785, 129, 198785, 198785, 198785, 198785, 198785, 198785, 198785, 198785, 129, 198785, 198785,
      198785, 198785, 198785, 198785, 198785, 198785, 129, 198785, 198785, 198785, 198785, 198785, 198785, 198785, 198785, 129, 198785, 198785, 198785, 198785, 198785, 198785, 198785, 198785,
      129, 198785, 198785, 198785, 198785, 198785, 198785, 198785, 198785, 129, 198785, 198785, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 198785, 198785, 198785,
      198785, 198785, 198785, 129, 198785, 198785, 198785, 198785, 198785, 198785, 198785, 198785, 129, 198785, 198785, 2945, 37770, 385, 35717, 35203, 33410, 129, 66179, 65923,
      234376, 266761, 385, 101253, 101125, 33410, 129, 66179, 65923, 4488, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 267273, 68355, 385, 35588, 133893, 33410,
      129, 67971, 35074, 37256, 267146, 385, 68356, 35203, 33410, 129, 66179, 65923, 233992, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177,
      2177, 2177, 2177, 129, 2177, 2177, 70664, 266633, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923,
      2945, 264841, 385, 35717, 35203, 33410, 129, 66179, 65923, 199047, 264841, 385, 101253, 101125, 33410, 129, 66179, 65923, 199047, 35586, 385, 68099, 35460, 33410,
      129, 35203, 65923, 199047, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 199047, 264841, 385, 68356, 35203, 33410, 129, 66179, 65923, 199047, 35202, 385,
      100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 199047, 264841, 385, 35717, 131973, 33410, 129, 66179, 65923,
      2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923
    ]
  | 7 => #[
      2945, 37770, 385, 35717, 35203, 33410, 129, 66179, 65923, 232328, 103435, 385, 101253, 101125, 33410, 129, 66179, 65923, 4488, 35586, 385, 68099, 35460, 33410,
      129, 35203, 65923, 232328, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37256, 299914, 385, 68356, 35203, 33410, 129, 66179, 65923, 232328, 35202, 385,
      100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 232328, 299914, 385, 35717, 131973, 33410, 129, 66179, 65923,
      2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 37770, 385, 35717, 35203, 33410, 129, 66179, 65923, 533528, 267146, 385, 101253, 101125, 33410,
      129, 66179, 65923, 4488, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 269329, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37256, 138130, 385,
      68356, 35203, 33410, 129, 66179, 65923, 266633, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177,
      267145, 299530, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 264969, 385, 35717, 35203, 33410,
      129, 66179, 65923, 266761, 266633, 385, 101253, 101125, 33410, 129, 66179, 65923, 4488, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 266633, 68355, 385,
      35588, 133893, 33410, 129, 67971, 35074, 37256, 264969, 385, 68356, 35203, 33410, 129, 66179, 65923, 70537, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923,
      2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 70665, 264969, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410,
      129, 67971, 65923, 2945, 297738, 385, 35717, 35203, 33410, 129, 66179, 65923, 498705, 297738, 385, 101253, 101125, 33410, 129, 66179, 65923, 4489, 35586, 385,
      68099, 35460, 33410, 129, 35203, 65923, 267145, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37257, 297738, 385, 68356, 35203, 33410, 129, 66179, 65923,
      70537, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 70665, 297738, 385, 35717, 131973, 33410,
      129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 37771, 385, 35717, 35203, 33410, 129, 66179, 65923, 496016, 103435, 385,
      101253, 101125, 33410, 129, 66179, 65923, 4489, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 496016, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074,
      37257, 268689, 385, 68356, 35203, 33410, 129, 66179, 65923, 70537, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177,
      129, 2177, 2177, 70665, 299915, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 264585, 385,
      35717, 35203, 33410, 129, 66179, 65923, 266633, 264585, 385, 101253, 101125, 33410, 129, 66179, 65923, 4489, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923,
      299786, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37257, 264585, 385, 68356, 35203, 33410, 129, 66179, 65923, 266505, 35202, 385, 100996, 68228, 35074,
      129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 266761, 264585, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385,
      35074, 35203, 33410, 129, 67971, 65923, 231553, 231553, 231553, 231553, 231553, 231553, 129, 231553, 231553, 231553, 231553, 231553, 231553, 231553, 231553, 129, 231553, 231553,
      231553, 231553, 231553, 231553, 231553, 231553, 129, 231553, 231553, 231553, 231553, 231553, 231553, 231553, 231553, 129, 231553, 231553, 231553, 231553, 231553, 231553, 231553, 231553,
      129, 231553, 231553, 231553, 231553, 231553, 231553, 231553, 231553, 129, 231553, 231553, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 231553, 231553, 231553,
      231553, 231553, 231553, 129, 231553, 231553, 231553, 231553, 231553, 231553, 231553, 231553, 129, 231553, 231553, 2945, 37771, 385, 35717, 35203, 33410, 129, 66179, 65923,
      267145, 299530, 385, 101253, 101125, 33410, 129, 66179, 65923, 4489, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 300042, 68355, 385, 35588, 133893, 33410,
      129, 67971, 35074, 37257, 299915, 385, 68356, 35203, 33410, 129, 66179, 65923, 266761, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177,
      2177, 2177, 2177, 129, 2177, 2177, 70665, 299402, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923,
      2945, 297610, 385, 35717, 35203, 33410, 129, 66179, 65923, 231816, 297610, 385, 101253, 101125, 33410, 129, 66179, 65923, 231816, 35586, 385, 68099, 35460, 33410,
      129, 35203, 65923, 231816, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 231816, 297610, 385, 68356, 35203, 33410, 129, 66179, 65923, 231816, 35202, 385,
      100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 231816, 297610, 385, 35717, 131973, 33410, 129, 66179, 65923,
      2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923
    ]
  | 8 => #[
      2945, 37771, 385, 35717, 35203, 33410, 129, 66179, 65923, 265097, 103436, 385, 101253, 101125, 33410, 129, 66179, 65923, 4489, 35586, 385, 68099, 35460, 33410,
      129, 35203, 65923, 265097, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37257, 332683, 385, 68356, 35203, 33410, 129, 66179, 65923, 265097, 35202, 385,
      100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 265097, 332683, 385, 35717, 131973, 33410, 129, 66179, 65923,
      2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 37771, 385, 35717, 35203, 33410, 129, 66179, 65923, 599067, 299915, 385, 101253, 101125, 33410,
      129, 66179, 65923, 4489, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 302099, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37257, 138132, 385,
      68356, 35203, 33410, 129, 66179, 65923, 299402, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177,
      299914, 332299, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 297738, 385, 35717, 35203, 33410,
      129, 66179, 65923, 299530, 299402, 385, 101253, 101125, 33410, 129, 66179, 65923, 4489, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 299402, 68355, 385,
      35588, 133893, 33410, 129, 67971, 35074, 37257, 297738, 385, 68356, 35203, 33410, 129, 66179, 65923, 70538, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923,
      2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 70666, 297738, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410,
      129, 67971, 65923, 2945, 330507, 385, 35717, 35203, 33410, 129, 66179, 65923, 564243, 330507, 385, 101253, 101125, 33410, 129, 66179, 65923, 4490, 35586, 385,
      68099, 35460, 33410, 129, 35203, 65923, 299914, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37258, 330507, 385, 68356, 35203, 33410, 129, 66179, 65923,
      70538, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 70666, 330507, 385, 35717, 131973, 33410,
      129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 37772, 385, 35717, 35203, 33410, 129, 66179, 65923, 561554, 103436, 385,
      101253, 101125, 33410, 129, 66179, 65923, 4490, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 561554, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074,
      37258, 301459, 385, 68356, 35203, 33410, 129, 66179, 65923, 70538, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177,
      129, 2177, 2177, 70666, 332684, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 297354, 385,
      35717, 35203, 33410, 129, 66179, 65923, 299402, 297354, 385, 101253, 101125, 33410, 129, 66179, 65923, 4490, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923,
      332555, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37258, 297354, 385, 68356, 35203, 33410, 129, 66179, 65923, 299274, 35202, 385, 100996, 68228, 35074,
      129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 299530, 297354, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385,
      35074, 35203, 33410, 129, 67971, 65923, 264321, 264321, 264321, 264321, 264321, 264321, 129, 264321, 264321, 264321, 264321, 264321, 264321, 264321, 264321, 129, 264321, 264321,
      264321, 264321, 264321, 264321, 264321, 264321, 129, 264321, 264321, 264321, 264321, 264321, 264321, 264321, 264321, 129, 264321, 264321, 264321, 264321, 264321, 264321, 264321, 264321,
      129, 264321, 264321, 264321, 264321, 264321, 264321, 264321, 264321, 129, 264321, 264321, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 264321, 264321, 264321,
      264321, 264321, 264321, 129, 264321, 264321, 264321, 264321, 264321, 264321, 264321, 264321, 129, 264321, 264321, 2945, 37772, 385, 35717, 35203, 33410, 129, 66179, 65923,
      299914, 332299, 385, 101253, 101125, 33410, 129, 66179, 65923, 4490, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 332811, 68355, 385, 35588, 133893, 33410,
      129, 67971, 35074, 37258, 332684, 385, 68356, 35203, 33410, 129, 66179, 65923, 299530, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177,
      2177, 2177, 2177, 129, 2177, 2177, 70666, 332171, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923,
      2945, 330379, 385, 35717, 35203, 33410, 129, 66179, 65923, 264585, 330379, 385, 101253, 101125, 33410, 129, 66179, 65923, 264585, 35586, 385, 68099, 35460, 33410,
      129, 35203, 65923, 264585, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 264585, 330379, 385, 68356, 35203, 33410, 129, 66179, 65923, 264585, 35202, 385,
      100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 264585, 330379, 385, 35717, 131973, 33410, 129, 66179, 65923,
      2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923
    ]
  | 9 => #[
      2945, 37772, 385, 35717, 35203, 33410, 129, 66179, 65923, 297866, 103437, 385, 101253, 101125, 33410, 129, 66179, 65923, 4490, 35586, 385, 68099, 35460, 33410,
      129, 35203, 65923, 297866, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37258, 365452, 385, 68356, 35203, 33410, 129, 66179, 65923, 297866, 35202, 385,
      100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 297866, 365452, 385, 35717, 131973, 33410, 129, 66179, 65923,
      2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 37772, 385, 35717, 35203, 33410, 129, 66179, 65923, 664606, 332684, 385, 101253, 101125, 33410,
      129, 66179, 65923, 4490, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 334869, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37258, 138134, 385,
      68356, 35203, 33410, 129, 66179, 65923, 332171, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177,
      332683, 365068, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 330507, 385, 35717, 35203, 33410,
      129, 66179, 65923, 332299, 332171, 385, 101253, 101125, 33410, 129, 66179, 65923, 4490, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 332171, 68355, 385,
      35588, 133893, 33410, 129, 67971, 35074, 37258, 330507, 385, 68356, 35203, 33410, 129, 66179, 65923, 70539, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923,
      2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 70667, 330507, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410,
      129, 67971, 65923, 2945, 363276, 385, 35717, 35203, 33410, 129, 66179, 65923, 629781, 363276, 385, 101253, 101125, 33410, 129, 66179, 65923, 4491, 35586, 385,
      68099, 35460, 33410, 129, 35203, 65923, 332683, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37259, 363276, 385, 68356, 35203, 33410, 129, 66179, 65923,
      70539, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 70667, 363276, 385, 35717, 131973, 33410,
      129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 37773, 385, 35717, 35203, 33410, 129, 66179, 65923, 627092, 103437, 385,
      101253, 101125, 33410, 129, 66179, 65923, 4491, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 627092, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074,
      37259, 334229, 385, 68356, 35203, 33410, 129, 66179, 65923, 70539, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177,
      129, 2177, 2177, 70667, 365453, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 330123, 385,
      35717, 35203, 33410, 129, 66179, 65923, 332171, 330123, 385, 101253, 101125, 33410, 129, 66179, 65923, 4491, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923,
      365324, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37259, 330123, 385, 68356, 35203, 33410, 129, 66179, 65923, 332043, 35202, 385, 100996, 68228, 35074,
      129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 332299, 330123, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385,
      35074, 35203, 33410, 129, 67971, 65923, 297089, 297089, 297089, 297089, 297089, 297089, 129, 297089, 297089, 297089, 297089, 297089, 297089, 297089, 297089, 129, 297089, 297089,
      297089, 297089, 297089, 297089, 297089, 297089, 129, 297089, 297089, 297089, 297089, 297089, 297089, 297089, 297089, 129, 297089, 297089, 297089, 297089, 297089, 297089, 297089, 297089,
      129, 297089, 297089, 297089, 297089, 297089, 297089, 297089, 297089, 129, 297089, 297089, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 297089, 297089, 297089,
      297089, 297089, 297089, 129, 297089, 297089, 297089, 297089, 297089, 297089, 297089, 297089, 129, 297089, 297089, 2945, 37773, 385, 35717, 35203, 33410, 129, 66179, 65923,
      332683, 365068, 385, 101253, 101125, 33410, 129, 66179, 65923, 4491, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 365580, 68355, 385, 35588, 133893, 33410,
      129, 67971, 35074, 37259, 365453, 385, 68356, 35203, 33410, 129, 66179, 65923, 332299, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177,
      2177, 2177, 2177, 129, 2177, 2177, 70667, 364940, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923,
      2945, 363148, 385, 35717, 35203, 33410, 129, 66179, 65923, 297354, 363148, 385, 101253, 101125, 33410, 129, 66179, 65923, 297354, 35586, 385, 68099, 35460, 33410,
      129, 35203, 65923, 297354, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 297354, 363148, 385, 68356, 35203, 33410, 129, 66179, 65923, 297354, 35202, 385,
      100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 297354, 363148, 385, 35717, 131973, 33410, 129, 66179, 65923,
      2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923
    ]
  | 10 => #[
      2945, 37773, 385, 35717, 35203, 33410, 129, 66179, 65923, 330635, 103438, 385, 101253, 101125, 33410, 129, 66179, 65923, 4491, 35586, 385, 68099, 35460, 33410,
      129, 35203, 65923, 330635, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37259, 398221, 385, 68356, 35203, 33410, 129, 66179, 65923, 330635, 35202, 385,
      100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 330635, 398221, 385, 35717, 131973, 33410, 129, 66179, 65923,
      2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 37773, 385, 35717, 35203, 33410, 129, 66179, 65923, 730145, 365453, 385, 101253, 101125, 33410,
      129, 66179, 65923, 4491, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 367639, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37259, 138136, 385,
      68356, 35203, 33410, 129, 66179, 65923, 364940, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177,
      365452, 397837, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 363276, 385, 35717, 35203, 33410,
      129, 66179, 65923, 365068, 364940, 385, 101253, 101125, 33410, 129, 66179, 65923, 4491, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 364940, 68355, 385,
      35588, 133893, 33410, 129, 67971, 35074, 37259, 363276, 385, 68356, 35203, 33410, 129, 66179, 65923, 70540, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923,
      2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 70668, 363276, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410,
      129, 67971, 65923, 2945, 396045, 385, 35717, 35203, 33410, 129, 66179, 65923, 695319, 396045, 385, 101253, 101125, 33410, 129, 66179, 65923, 4492, 35586, 385,
      68099, 35460, 33410, 129, 35203, 65923, 365452, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37260, 396045, 385, 68356, 35203, 33410, 129, 66179, 65923,
      70540, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 70668, 396045, 385, 35717, 131973, 33410,
      129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 37774, 385, 35717, 35203, 33410, 129, 66179, 65923, 692630, 103438, 385,
      101253, 101125, 33410, 129, 66179, 65923, 4492, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 692630, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074,
      37260, 366999, 385, 68356, 35203, 33410, 129, 66179, 65923, 70540, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177,
      129, 2177, 2177, 70668, 398222, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 362892, 385,
      35717, 35203, 33410, 129, 66179, 65923, 364940, 362892, 385, 101253, 101125, 33410, 129, 66179, 65923, 4492, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923,
      398093, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37260, 362892, 385, 68356, 35203, 33410, 129, 66179, 65923, 364812, 35202, 385, 100996, 68228, 35074,
      129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 365068, 362892, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385,
      35074, 35203, 33410, 129, 67971, 65923, 329857, 329857, 329857, 329857, 329857, 329857, 129, 329857, 329857, 329857, 329857, 329857, 329857, 329857, 329857, 129, 329857, 329857,
      329857, 329857, 329857, 329857, 329857, 329857, 129, 329857, 329857, 329857, 329857, 329857, 329857, 329857, 329857, 129, 329857, 329857, 329857, 329857, 329857, 329857, 329857, 329857,
      129, 329857, 329857, 329857, 329857, 329857, 329857, 329857, 329857, 129, 329857, 329857, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 329857, 329857, 329857,
      329857, 329857, 329857, 129, 329857, 329857, 329857, 329857, 329857, 329857, 329857, 329857, 129, 329857, 329857, 2945, 37774, 385, 35717, 35203, 33410, 129, 66179, 65923,
      365452, 397837, 385, 101253, 101125, 33410, 129, 66179, 65923, 4492, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 398349, 68355, 385, 35588, 133893, 33410,
      129, 67971, 35074, 37260, 398222, 385, 68356, 35203, 33410, 129, 66179, 65923, 365068, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177,
      2177, 2177, 2177, 129, 2177, 2177, 70668, 397709, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923,
      2945, 395917, 385, 35717, 35203, 33410, 129, 66179, 65923, 330123, 395917, 385, 101253, 101125, 33410, 129, 66179, 65923, 330123, 35586, 385, 68099, 35460, 33410,
      129, 35203, 65923, 330123, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 330123, 395917, 385, 68356, 35203, 33410, 129, 66179, 65923, 330123, 35202, 385,
      100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 330123, 395917, 385, 35717, 131973, 33410, 129, 66179, 65923,
      2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923
    ]
  | 11 => #[
      2945, 37774, 385, 35717, 35203, 33410, 129, 66179, 65923, 363404, 103439, 385, 101253, 101125, 33410, 129, 66179, 65923, 4492, 35586, 385, 68099, 35460, 33410,
      129, 35203, 65923, 363404, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37260, 430990, 385, 68356, 35203, 33410, 129, 66179, 65923, 363404, 35202, 385,
      100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 363404, 430990, 385, 35717, 131973, 33410, 129, 66179, 65923,
      2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 37774, 385, 35717, 35203, 33410, 129, 66179, 65923, 795684, 398222, 385, 101253, 101125, 33410,
      129, 66179, 65923, 4492, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 400409, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37260, 138138, 385,
      68356, 35203, 33410, 129, 66179, 65923, 397709, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177,
      398221, 430606, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 396045, 385, 35717, 35203, 33410,
      129, 66179, 65923, 397837, 397709, 385, 101253, 101125, 33410, 129, 66179, 65923, 4492, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 397709, 68355, 385,
      35588, 133893, 33410, 129, 67971, 35074, 37260, 396045, 385, 68356, 35203, 33410, 129, 66179, 65923, 70541, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923,
      2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 70669, 396045, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410,
      129, 67971, 65923, 2945, 428814, 385, 35717, 35203, 33410, 129, 66179, 65923, 760857, 428814, 385, 101253, 101125, 33410, 129, 66179, 65923, 4493, 35586, 385,
      68099, 35460, 33410, 129, 35203, 65923, 398221, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37261, 428814, 385, 68356, 35203, 33410, 129, 66179, 65923,
      70541, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 70669, 428814, 385, 35717, 131973, 33410,
      129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 37775, 385, 35717, 35203, 33410, 129, 66179, 65923, 758168, 103439, 385,
      101253, 101125, 33410, 129, 66179, 65923, 4493, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 758168, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074,
      37261, 399769, 385, 68356, 35203, 33410, 129, 66179, 65923, 70541, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177,
      129, 2177, 2177, 70669, 430991, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 395661, 385,
      35717, 35203, 33410, 129, 66179, 65923, 397709, 395661, 385, 101253, 101125, 33410, 129, 66179, 65923, 4493, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923,
      430862, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37261, 395661, 385, 68356, 35203, 33410, 129, 66179, 65923, 397581, 35202, 385, 100996, 68228, 35074,
      129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 397837, 395661, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385,
      35074, 35203, 33410, 129, 67971, 65923, 362625, 362625, 362625, 362625, 362625, 362625, 129, 362625, 362625, 362625, 362625, 362625, 362625, 362625, 362625, 129, 362625, 362625,
      362625, 362625, 362625, 362625, 362625, 362625, 129, 362625, 362625, 362625, 362625, 362625, 362625, 362625, 362625, 129, 362625, 362625, 362625, 362625, 362625, 362625, 362625, 362625,
      129, 362625, 362625, 362625, 362625, 362625, 362625, 362625, 362625, 129, 362625, 362625, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 362625, 362625, 362625,
      362625, 362625, 362625, 129, 362625, 362625, 362625, 362625, 362625, 362625, 362625, 362625, 129, 362625, 362625, 2945, 37775, 385, 35717, 35203, 33410, 129, 66179, 65923,
      398221, 430606, 385, 101253, 101125, 33410, 129, 66179, 65923, 4493, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 431118, 68355, 385, 35588, 133893, 33410,
      129, 67971, 35074, 37261, 430991, 385, 68356, 35203, 33410, 129, 66179, 65923, 397837, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177,
      2177, 2177, 2177, 129, 2177, 2177, 70669, 430478, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923,
      2945, 428686, 385, 35717, 35203, 33410, 129, 66179, 65923, 362892, 428686, 385, 101253, 101125, 33410, 129, 66179, 65923, 362892, 35586, 385, 68099, 35460, 33410,
      129, 35203, 65923, 362892, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 362892, 428686, 385, 68356, 35203, 33410, 129, 66179, 65923, 362892, 35202, 385,
      100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 362892, 428686, 385, 35717, 131973, 33410, 129, 66179, 65923,
      2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923
    ]
  | 12 => #[
      2945, 37775, 385, 35717, 35203, 33410, 129, 66179, 65923, 396173, 103440, 385, 101253, 101125, 33410, 129, 66179, 65923, 4493, 35586, 385, 68099, 35460, 33410,
      129, 35203, 65923, 396173, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37261, 463759, 385, 68356, 35203, 33410, 129, 66179, 65923, 396173, 35202, 385,
      100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 396173, 463759, 385, 35717, 131973, 33410, 129, 66179, 65923,
      2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 37775, 385, 35717, 35203, 33410, 129, 66179, 65923, 861223, 430991, 385, 101253, 101125, 33410,
      129, 66179, 65923, 4493, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 433179, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37261, 138140, 385,
      68356, 35203, 33410, 129, 66179, 65923, 430478, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177,
      430990, 463375, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 428814, 385, 35717, 35203, 33410,
      129, 66179, 65923, 430606, 430478, 385, 101253, 101125, 33410, 129, 66179, 65923, 4493, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 430478, 68355, 385,
      35588, 133893, 33410, 129, 67971, 35074, 37261, 428814, 385, 68356, 35203, 33410, 129, 66179, 65923, 70542, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923,
      2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 70670, 428814, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410,
      129, 67971, 65923, 2945, 461583, 385, 35717, 35203, 33410, 129, 66179, 65923, 826395, 461583, 385, 101253, 101125, 33410, 129, 66179, 65923, 4494, 35586, 385,
      68099, 35460, 33410, 129, 35203, 65923, 430990, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37262, 461583, 385, 68356, 35203, 33410, 129, 66179, 65923,
      70542, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 70670, 461583, 385, 35717, 131973, 33410,
      129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 37776, 385, 35717, 35203, 33410, 129, 66179, 65923, 823706, 103440, 385,
      101253, 101125, 33410, 129, 66179, 65923, 4494, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 823706, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074,
      37262, 432539, 385, 68356, 35203, 33410, 129, 66179, 65923, 70542, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177,
      129, 2177, 2177, 70670, 463760, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 428430, 385,
      35717, 35203, 33410, 129, 66179, 65923, 430478, 428430, 385, 101253, 101125, 33410, 129, 66179, 65923, 4494, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923,
      463631, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37262, 428430, 385, 68356, 35203, 33410, 129, 66179, 65923, 430350, 35202, 385, 100996, 68228, 35074,
      129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 430606, 428430, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385,
      35074, 35203, 33410, 129, 67971, 65923, 395393, 395393, 395393, 395393, 395393, 395393, 129, 395393, 395393, 395393, 395393, 395393, 395393, 395393, 395393, 129, 395393, 395393,
      395393, 395393, 395393, 395393, 395393, 395393, 129, 395393, 395393, 395393, 395393, 395393, 395393, 395393, 395393, 129, 395393, 395393, 395393, 395393, 395393, 395393, 395393, 395393,
      129, 395393, 395393, 395393, 395393, 395393, 395393, 395393, 395393, 129, 395393, 395393, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 395393, 395393, 395393,
      395393, 395393, 395393, 129, 395393, 395393, 395393, 395393, 395393, 395393, 395393, 395393, 129, 395393, 395393, 2945, 37776, 385, 35717, 35203, 33410, 129, 66179, 65923,
      430990, 463375, 385, 101253, 101125, 33410, 129, 66179, 65923, 4494, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 463887, 68355, 385, 35588, 133893, 33410,
      129, 67971, 35074, 37262, 463760, 385, 68356, 35203, 33410, 129, 66179, 65923, 430606, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177,
      2177, 2177, 2177, 129, 2177, 2177, 70670, 463247, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923,
      2945, 461455, 385, 35717, 35203, 33410, 129, 66179, 65923, 395661, 461455, 385, 101253, 101125, 33410, 129, 66179, 65923, 395661, 35586, 385, 68099, 35460, 33410,
      129, 35203, 65923, 395661, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 395661, 461455, 385, 68356, 35203, 33410, 129, 66179, 65923, 395661, 35202, 385,
      100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 395661, 461455, 385, 35717, 131973, 33410, 129, 66179, 65923,
      2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923
    ]
  | 13 => #[
      2945, 37776, 385, 35717, 35203, 33410, 129, 66179, 65923, 428942, 103441, 385, 101253, 101125, 33410, 129, 66179, 65923, 4494, 35586, 385, 68099, 35460, 33410,
      129, 35203, 65923, 428942, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37262, 496528, 385, 68356, 35203, 33410, 129, 66179, 65923, 428942, 35202, 385,
      100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 428942, 496528, 385, 35717, 131973, 33410, 129, 66179, 65923,
      2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 37776, 385, 35717, 35203, 33410, 129, 66179, 65923, 926762, 463760, 385, 101253, 101125, 33410,
      129, 66179, 65923, 4494, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 465949, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37262, 138142, 385,
      68356, 35203, 33410, 129, 66179, 65923, 463247, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177,
      463759, 496144, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 461583, 385, 35717, 35203, 33410,
      129, 66179, 65923, 463375, 463247, 385, 101253, 101125, 33410, 129, 66179, 65923, 4494, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 463247, 68355, 385,
      35588, 133893, 33410, 129, 67971, 35074, 37262, 461583, 385, 68356, 35203, 33410, 129, 66179, 65923, 70543, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923,
      2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 70671, 461583, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410,
      129, 67971, 65923, 2945, 494352, 385, 35717, 35203, 33410, 129, 66179, 65923, 891933, 494352, 385, 101253, 101125, 33410, 129, 66179, 65923, 4495, 35586, 385,
      68099, 35460, 33410, 129, 35203, 65923, 463759, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37263, 494352, 385, 68356, 35203, 33410, 129, 66179, 65923,
      70543, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 70671, 494352, 385, 35717, 131973, 33410,
      129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 37777, 385, 35717, 35203, 33410, 129, 66179, 65923, 889244, 103441, 385,
      101253, 101125, 33410, 129, 66179, 65923, 4495, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 889244, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074,
      37263, 465309, 385, 68356, 35203, 33410, 129, 66179, 65923, 70543, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177,
      129, 2177, 2177, 70671, 496529, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 461199, 385,
      35717, 35203, 33410, 129, 66179, 65923, 463247, 461199, 385, 101253, 101125, 33410, 129, 66179, 65923, 4495, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923,
      496400, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37263, 461199, 385, 68356, 35203, 33410, 129, 66179, 65923, 463119, 35202, 385, 100996, 68228, 35074,
      129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 463375, 461199, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385,
      35074, 35203, 33410, 129, 67971, 65923, 428161, 428161, 428161, 428161, 428161, 428161, 129, 428161, 428161, 428161, 428161, 428161, 428161, 428161, 428161, 129, 428161, 428161,
      428161, 428161, 428161, 428161, 428161, 428161, 129, 428161, 428161, 428161, 428161, 428161, 428161, 428161, 428161, 129, 428161, 428161, 428161, 428161, 428161, 428161, 428161, 428161,
      129, 428161, 428161, 428161, 428161, 428161, 428161, 428161, 428161, 129, 428161, 428161, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 428161, 428161, 428161,
      428161, 428161, 428161, 129, 428161, 428161, 428161, 428161, 428161, 428161, 428161, 428161, 129, 428161, 428161, 2945, 37777, 385, 35717, 35203, 33410, 129, 66179, 65923,
      463759, 496144, 385, 101253, 101125, 33410, 129, 66179, 65923, 4495, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 496656, 68355, 385, 35588, 133893, 33410,
      129, 67971, 35074, 37263, 496529, 385, 68356, 35203, 33410, 129, 66179, 65923, 463375, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177,
      2177, 2177, 2177, 129, 2177, 2177, 70671, 496016, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923,
      2945, 494224, 385, 35717, 35203, 33410, 129, 66179, 65923, 428430, 494224, 385, 101253, 101125, 33410, 129, 66179, 65923, 428430, 35586, 385, 68099, 35460, 33410,
      129, 35203, 65923, 428430, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 428430, 494224, 385, 68356, 35203, 33410, 129, 66179, 65923, 428430, 35202, 385,
      100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 428430, 494224, 385, 35717, 131973, 33410, 129, 66179, 65923,
      2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923
    ]
  | 14 => #[
      2945, 37777, 385, 35717, 35203, 33410, 129, 66179, 65923, 461711, 103442, 385, 101253, 101125, 33410, 129, 66179, 65923, 4495, 35586, 385, 68099, 35460, 33410,
      129, 35203, 65923, 461711, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37263, 529297, 385, 68356, 35203, 33410, 129, 66179, 65923, 461711, 35202, 385,
      100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 461711, 529297, 385, 35717, 131973, 33410, 129, 66179, 65923,
      2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 37777, 385, 35717, 35203, 33410, 129, 66179, 65923, 992301, 496529, 385, 101253, 101125, 33410,
      129, 66179, 65923, 4495, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 498719, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37263, 138144, 385,
      68356, 35203, 33410, 129, 66179, 65923, 496016, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177,
      496528, 528913, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 494352, 385, 35717, 35203, 33410,
      129, 66179, 65923, 496144, 496016, 385, 101253, 101125, 33410, 129, 66179, 65923, 4495, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 496016, 68355, 385,
      35588, 133893, 33410, 129, 67971, 35074, 37263, 494352, 385, 68356, 35203, 33410, 129, 66179, 65923, 70544, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923,
      2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 70672, 494352, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410,
      129, 67971, 65923, 2945, 527121, 385, 35717, 35203, 33410, 129, 66179, 65923, 957471, 527121, 385, 101253, 101125, 33410, 129, 66179, 65923, 4496, 35586, 385,
      68099, 35460, 33410, 129, 35203, 65923, 496528, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37264, 527121, 385, 68356, 35203, 33410, 129, 66179, 65923,
      70544, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 70672, 527121, 385, 35717, 131973, 33410,
      129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 37778, 385, 35717, 35203, 33410, 129, 66179, 65923, 954782, 103442, 385,
      101253, 101125, 33410, 129, 66179, 65923, 4496, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 954782, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074,
      37264, 498079, 385, 68356, 35203, 33410, 129, 66179, 65923, 70544, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177,
      129, 2177, 2177, 70672, 529298, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 493968, 385,
      35717, 35203, 33410, 129, 66179, 65923, 496016, 493968, 385, 101253, 101125, 33410, 129, 66179, 65923, 4496, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923,
      529169, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37264, 493968, 385, 68356, 35203, 33410, 129, 66179, 65923, 495888, 35202, 385, 100996, 68228, 35074,
      129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 496144, 493968, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385,
      35074, 35203, 33410, 129, 67971, 65923, 460929, 460929, 460929, 460929, 460929, 460929, 129, 460929, 460929, 460929, 460929, 460929, 460929, 460929, 460929, 129, 460929, 460929,
      460929, 460929, 460929, 460929, 460929, 460929, 129, 460929, 460929, 460929, 460929, 460929, 460929, 460929, 460929, 129, 460929, 460929, 460929, 460929, 460929, 460929, 460929, 460929,
      129, 460929, 460929, 460929, 460929, 460929, 460929, 460929, 460929, 129, 460929, 460929, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 460929, 460929, 460929,
      460929, 460929, 460929, 129, 460929, 460929, 460929, 460929, 460929, 460929, 460929, 460929, 129, 460929, 460929, 2945, 37778, 385, 35717, 35203, 33410, 129, 66179, 65923,
      496528, 528913, 385, 101253, 101125, 33410, 129, 66179, 65923, 4496, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 529425, 68355, 385, 35588, 133893, 33410,
      129, 67971, 35074, 37264, 529298, 385, 68356, 35203, 33410, 129, 66179, 65923, 496144, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177,
      2177, 2177, 2177, 129, 2177, 2177, 70672, 528785, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923,
      2945, 526993, 385, 35717, 35203, 33410, 129, 66179, 65923, 461199, 526993, 385, 101253, 101125, 33410, 129, 66179, 65923, 461199, 35586, 385, 68099, 35460, 33410,
      129, 35203, 65923, 461199, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 461199, 526993, 385, 68356, 35203, 33410, 129, 66179, 65923, 461199, 35202, 385,
      100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 461199, 526993, 385, 35717, 131973, 33410, 129, 66179, 65923,
      2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923
    ]
  | 15 => #[
      2945, 37778, 385, 35717, 35203, 33410, 129, 66179, 65923, 494480, 103443, 385, 101253, 101125, 33410, 129, 66179, 65923, 4496, 35586, 385, 68099, 35460, 33410,
      129, 35203, 65923, 494480, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37264, 562066, 385, 68356, 35203, 33410, 129, 66179, 65923, 494480, 35202, 385,
      100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 494480, 562066, 385, 35717, 131973, 33410, 129, 66179, 65923,
      2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 37778, 385, 35717, 35203, 33410, 129, 66179, 65923, 1057840, 529298, 385, 101253, 101125, 33410,
      129, 66179, 65923, 4496, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 531489, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37264, 138146, 385,
      68356, 35203, 33410, 129, 66179, 65923, 528785, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177,
      529297, 561682, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 527121, 385, 35717, 35203, 33410,
      129, 66179, 65923, 528913, 528785, 385, 101253, 101125, 33410, 129, 66179, 65923, 4496, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 528785, 68355, 385,
      35588, 133893, 33410, 129, 67971, 35074, 37264, 527121, 385, 68356, 35203, 33410, 129, 66179, 65923, 70545, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923,
      2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 70673, 527121, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410,
      129, 67971, 65923, 2945, 559890, 385, 35717, 35203, 33410, 129, 66179, 65923, 1023009, 559890, 385, 101253, 101125, 33410, 129, 66179, 65923, 4497, 35586, 385,
      68099, 35460, 33410, 129, 35203, 65923, 529297, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37265, 559890, 385, 68356, 35203, 33410, 129, 66179, 65923,
      70545, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 70673, 559890, 385, 35717, 131973, 33410,
      129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 37779, 385, 35717, 35203, 33410, 129, 66179, 65923, 1020320, 103443, 385,
      101253, 101125, 33410, 129, 66179, 65923, 4497, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 1020320, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074,
      37265, 530849, 385, 68356, 35203, 33410, 129, 66179, 65923, 70545, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177,
      129, 2177, 2177, 70673, 562067, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923, 2945, 526737, 385,
      35717, 35203, 33410, 129, 66179, 65923, 528785, 526737, 385, 101253, 101125, 33410, 129, 66179, 65923, 4497, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923,
      561938, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 37265, 526737, 385, 68356, 35203, 33410, 129, 66179, 65923, 528657, 35202, 385, 100996, 68228, 35074,
      129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 528913, 526737, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385,
      35074, 35203, 33410, 129, 67971, 65923, 493697, 493697, 493697, 493697, 493697, 493697, 129, 493697, 493697, 493697, 493697, 493697, 493697, 493697, 493697, 129, 493697, 493697,
      493697, 493697, 493697, 493697, 493697, 493697, 129, 493697, 493697, 493697, 493697, 493697, 493697, 493697, 493697, 129, 493697, 493697, 493697, 493697, 493697, 493697, 493697, 493697,
      129, 493697, 493697, 493697, 493697, 493697, 493697, 493697, 493697, 129, 493697, 493697, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 493697, 493697, 493697,
      493697, 493697, 493697, 129, 493697, 493697, 493697, 493697, 493697, 493697, 493697, 493697, 129, 493697, 493697, 2945, 37779, 385, 35717, 35203, 33410, 129, 66179, 65923,
      529297, 561682, 385, 101253, 101125, 33410, 129, 66179, 65923, 4497, 35586, 385, 68099, 35460, 33410, 129, 35203, 65923, 562194, 68355, 385, 35588, 133893, 33410,
      129, 67971, 35074, 37265, 562067, 385, 68356, 35203, 33410, 129, 66179, 65923, 528913, 35202, 385, 100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177,
      2177, 2177, 2177, 129, 2177, 2177, 70673, 561554, 385, 35717, 131973, 33410, 129, 66179, 65923, 2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923,
      2945, 559762, 385, 35717, 35203, 33410, 129, 66179, 65923, 493968, 559762, 385, 101253, 101125, 33410, 129, 66179, 65923, 493968, 35586, 385, 68099, 35460, 33410,
      129, 35203, 65923, 493968, 68355, 385, 35588, 133893, 33410, 129, 67971, 35074, 493968, 559762, 385, 68356, 35203, 33410, 129, 66179, 65923, 493968, 35202, 385,
      100996, 68228, 35074, 129, 66179, 65923, 2177, 2177, 2177, 2177, 2177, 2177, 129, 2177, 2177, 493968, 559762, 385, 35717, 131973, 33410, 129, 66179, 65923,
      2433, 68227, 385, 35074, 35203, 33410, 129, 67971, 65923
    ]
  | _ => #[]

private def edgeWitness (leading : Bool) (t : ℕ) (a b c : Fin 9) : ℕ × ℕ × ℕ × ℕ :=
  let book := if leading then leadingTable t else trailingTable t
  let code := book[(a.val * 9 + b.val) * 9 + c.val]?.getD 0
  (code / 128 % 16, code / 2048 % 16, code / 32768, code % 128)

private def edgeBase (leading : Bool) (t : ℕ) (a b c : Fin 9) : ℕ × ℕ :=
  if leading then ((a.val + 1) * 10 ^ t + (b.val + 1), c.val + 1)
  else (a.val + 1, (b.val + 1) * 10 ^ t + (c.val + 1))

private def edgeMin (leading : Bool) (t : ℕ) : ℕ :=
  if leading then 16 else t + 1

private def ValidEdge (leading : Bool) (t : ℕ) (a b c : Fin 9) : Prop :=
  let (A, B) := edgeBase leading t a b c
  let (k, i, j, d₀) := edgeWitness leading t a b c
  k ≤ 8 ∧ i ≤ k ∧ (i = k ∨ j + 1 ≤ d₀) ∧
    shiftLow A B k d₀ i < 10 ^ (d₀ * i) ∧
    shiftCoeff A B k i / 10 ^ j % 10 = 7 ∧
    ∀ x : Fin (d₀ - edgeMin leading t), ∃ n : Fin 7,
      7 ∈ Nat.digits 10 ((A * 10 ^ (x.val + edgeMin leading t) + B) ^ (n.val + 1))

private instance (leading : Bool) (t : ℕ) (a b c : Fin 9) : Decidable (ValidEdge leading t a b c) := by
  unfold ValidEdge
  generalize edgeBase leading t a b c = x
  generalize edgeWitness leading t a b c = y
  rcases x with ⟨A, B⟩
  rcases y with ⟨k, i, j, d₀⟩
  dsimp
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem trailing_certificate : ∀ t : Fin 15, ∀ a b c : Fin 9,
    ValidEdge false (t.val + 1) a b c := by
  intro t
  fin_cases t <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem leading_certificate : ∀ t : Fin 15, ∀ a b c : Fin 9,
    ValidEdge true (t.val + 1) a b c := by
  intro t
  fin_cases t <;> decide +kernel

private theorem edge_hit {leading : Bool} {t d : ℕ} {a b c : Fin 9}
    (valid : ValidEdge leading t a b c) (hd : edgeMin leading t ≤ d) :
    ∃ k ≤ 14, 7 ∈ Nat.digits 10 (((edgeBase leading t a b c).1 * 10 ^ d +
      (edgeBase leading t a b c).2) ^ k) := by
  rcases base : edgeBase leading t a b c with ⟨A, B⟩
  rcases witness : edgeWitness leading t a b c with ⟨k, i, j, d₀⟩
  unfold ValidEdge at valid
  rw [base, witness] at valid
  obtain ⟨hk, hi, hup, hlo, hit, direct⟩ := valid
  by_cases large : d₀ ≤ d
  · exact ⟨k, by omega, shift_hit hi large hup hlo hit⟩
  · let x : Fin (d₀ - edgeMin leading t) := ⟨d - edgeMin leading t, by omega⟩
    obtain ⟨n, hn⟩ := direct x
    have eq : x.val + edgeMin leading t = d := by dsimp [x]; omega
    exact ⟨n.val + 1, by have := n.isLt; omega, by rwa [eq] at hn⟩

theorem OMA.solution : OMA.R_oeis_a391205_R2_H1_R1.H2 := by
  intro a b c p g ha hb hc hp hg _ _ _ _ _
  by_cases psmall : p < 16
  · have ha' := Finset.mem_Icc.mp ha
    have hb' := Finset.mem_Icc.mp hb
    have hc' := Finset.mem_Icc.mp hc
    let a' : Fin 9 := ⟨a - 1, by omega⟩
    let b' : Fin 9 := ⟨b - 1, by omega⟩
    let c' : Fin 9 := ⟨c - 1, by omega⟩
    let t : Fin 15 := ⟨p - 1, by omega⟩
    have ea : a'.val + 1 = a := by dsimp [a']; omega
    have eb : b'.val + 1 = b := by dsimp [b']; omega
    have ec : c'.val + 1 = c := by dsimp [c']; omega
    have et : t.val + 1 = p := by dsimp [t]; omega
    have sol := edge_hit (d := p + g) (trailing_certificate t a' b' c')
      (by simp only [edgeMin, Bool.false_eq_true, if_false, et]; omega)
    simpa only [edgeBase, Bool.false_eq_true, if_false, Prod.fst, Prod.snd, ea, eb, ec, et, ← add_assoc]
      using sol
  by_cases gsmall : g < 16
  · have ha' := Finset.mem_Icc.mp ha
    have hb' := Finset.mem_Icc.mp hb
    have hc' := Finset.mem_Icc.mp hc
    let a' : Fin 9 := ⟨a - 1, by omega⟩
    let b' : Fin 9 := ⟨b - 1, by omega⟩
    let c' : Fin 9 := ⟨c - 1, by omega⟩
    let t : Fin 15 := ⟨g - 1, by omega⟩
    have ea : a'.val + 1 = a := by dsimp [a']; omega
    have eb : b'.val + 1 = b := by dsimp [b']; omega
    have ec : c'.val + 1 = c := by dsimp [c']; omega
    have et : t.val + 1 = g := by dsimp [t]; omega
    have sol := edge_hit (d := p) (leading_certificate t a' b' c')
      (by simp only [edgeMin, if_true]; omega)
    have eq : (a * 10 ^ g + b) * 10 ^ p + c = a * 10 ^ (p + g) + b * 10 ^ p + c := by
      rw [pow_add]
      ring
    simpa only [edgeBase, if_true, Prod.fst, Prod.snd, ea, eb, ec, et, eq] using sol
  exact large_hits a b c p g ha hb hc (by omega) (by omega)
