import OMAReductions.R_oeis_a015134_R1

/-!
# Proof of `OMA.R_oeis_a015134_R1.H3` (Nutt's lower bound on OEIS A015134)

We prove `a n ≥ (n + 1) / 2` for all `n ≥ 1` via elementary linear algebra over `ℤ` and `ZMod p`
together with Chinese Remainder Theorem orbit splitting:
1. `step n` is a bijection on `S n = range n ×ˢ range n`, partitioning it into periodic orbits.
   Any `step n`-invariant subset `T ⊆ S n` whose elements all satisfy `(step n)^[L] v = v`
   contributes at least `T.card / L` distinct orbits, and disjoint invariant subsets contribute
   disjoint sets of orbits.
2. For prime powers `p ^ k`:
   - `p = 2`: `M^3 ≡ I (mod 2)` lifts to `M^(3 * 2^(j-1)) ≡ I (mod 2^j)`, giving `a (2^k) ≥ 2^k`.
   - `p ≡ ±1 (mod 5)`: diagonalizing `(2M - I)^2 = 5I` via square roots of `5` in `ZMod p` gives
     `M^(p-1) ≡ I (mod p)`, lifting to `a (p^k) ≥ p^k`.
   - `p ≡ ±2 (mod 5)` (odd): `(I + B)^p = I + 5^((p-1)/2) B = I - B` in `ZMod p` yields
     `M^(2(p+1)) ≡ I (mod p)`, lifting to `2 * a (p^k) ≥ p^k + 1`, and the invariant
     `I(x, y) = x^2 + x y - y^2` forbids any nonzero odd-length orbit.
   - `p = 5`: `M^(4 * 5^(j-1)) ≡ I + 5^(j-1) * C (mod 5^j)` splits level `j` into `4 * 5^(2j-2)`
     vectors of period `∣ 4 * 5^(j-1)` and `20 * 5^(2j-2)` vectors of period `∣ 20 * 5^(j-1)`,
     giving `2 * a (5^k) ≥ 5^k + 1` and all nonzero orbits of even length.
3. By CRT (`crt_even_mul` and `crt_mul_le`), combining prime powers with `p = 5 ∨ p % 5 = 2 ∨ p % 5 = 3`
   preserves `2 * a m ≥ m + 1` (since pairing two even-length nonzero orbits yields at least two
   orbits), and multiplying by the remaining factor `g` (`a g ≥ g`) yields `2 * a n ≥ n + 1`.
-/

namespace OMA.P_oeis_a015134_R1_H3

open OMA.S_oeis_a015134

private def S (n : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range n ×ˢ Finset.range n

private lemma mem_S_iff {n : ℕ} {v : ℕ × ℕ} : v ∈ S n ↔ v.1 < n ∧ v.2 < n := by
  simp [S, Finset.mem_product, Finset.mem_range]

private lemma S_card (n : ℕ) : (S n).card = n * n := by
  simp [S, Finset.card_product, Finset.card_range]

private lemma step_mem_S {n : ℕ} (hn : 0 < n) {v : ℕ × ℕ} (hv : v ∈ S n) :
    step n v ∈ S n := by
  rw [mem_S_iff] at hv ⊢
  exact ⟨hv.2, Nat.mod_lt _ hn⟩

private lemma step_iter_mem_S {n : ℕ} (hn : 0 < n) (k : ℕ) {v : ℕ × ℕ} (hv : v ∈ S n) :
    (step n)^[k] v ∈ S n := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact step_mem_S hn ih

private lemma step_injOn (n : ℕ) : Set.InjOn (step n) (S n) := by
  intro v hv w hw hEq
  rw [Finset.mem_coe, mem_S_iff] at hv hw
  have h2 : v.2 = w.2 := congrArg Prod.fst hEq
  have h1 : (v.1 + v.2) % n = (w.1 + w.2) % n := congrArg Prod.snd hEq
  rw [h2] at h1
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hv.1
  have h1lt : (v.1 + w.2) / n = (w.1 + w.2) / n := by
    have hd1 := Nat.div_add_mod (v.1 + w.2) n
    have hd2 := Nat.div_add_mod (w.1 + w.2) n
    rw [h1] at hd1
    have hlt1 : v.1 + w.2 < 2 * n := by omega
    have hlt2 : w.1 + w.2 < 2 * n := by omega
    have hq1 : (v.1 + w.2) / n ≤ 1 := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hn).mpr hlt1)
    have hq2 : (w.1 + w.2) / n ≤ 1 := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hn).mpr hlt2)
    interval_cases h_q1 : (v.1 + w.2) / n <;> interval_cases h_q2 : (w.1 + w.2) / n <;> omega
  have hdv1 := Nat.div_add_mod (v.1 + w.2) n
  have hdv2 := Nat.div_add_mod (w.1 + w.2) n
  rw [h1lt, h1] at hdv1
  ext
  · omega
  · exact h2

private lemma step_iter_injOn {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Set.InjOn ((step n)^[k]) (S n) := by
  induction k with
  | zero =>
    intro v _ w _ h
    exact h
  | succ k ih =>
    intro v hv w hw h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    exact ih hv hw (step_injOn n (step_iter_mem_S hn k hv) (step_iter_mem_S hn k hw) h)

private lemma orbit_periodic {n : ℕ} (hn : 0 < n) {v : ℕ × ℕ} (hv : v ∈ S n) :
    ∃ L : ℕ, 1 ≤ L ∧ L ≤ n * n ∧ (step n)^[L] v = v := by
  have hcard : (S n).card < (Finset.range (n * n + 1)).card := by
    rw [S_card, Finset.card_range]
    omega
  obtain ⟨i, hi, j, hj, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (fun k _ => step_iter_mem_S hn k hv)
  rw [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨j - i, by omega, by omega, ?_⟩
    have hadd : (step n)^[i] ((step n)^[j - i] v) = (step n)^[i] v := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, heq.symm]
    exact step_iter_injOn hn i (step_iter_mem_S hn (j - i) hv) hv hadd
  · refine ⟨i - j, by omega, by omega, ?_⟩
    have hadd : (step n)^[j] ((step n)^[i - j] v) = (step n)^[j] v := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hgt.le, heq]
    exact step_iter_injOn hn j (step_iter_mem_S hn (i - j) hv) hv hadd

private lemma step_iter_mul_eq {n L : ℕ} (v : ℕ × ℕ) (hper : (step n)^[L] v = v) (q : ℕ) :
    (step n)^[L * q] v = v := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hper]

private lemma step_iter_mod {n L : ℕ} (v : ℕ × ℕ) (hper : (step n)^[L] v = v) (k : ℕ) :
    (step n)^[k] v = (step n)^[k % L] v := by
  conv_lhs => rw [← Nat.div_add_mod k L, add_comm, Function.iterate_add_apply,
    step_iter_mul_eq v hper (k / L)]

private lemma mem_orbit_self {n : ℕ} (hn : 0 < n) (v : ℕ × ℕ) : v ∈ orbit n v := by
  unfold orbit
  refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.mul_pos hn hn), rfl⟩

private lemma step_iter_mem_orbit {n : ℕ} (hn : 0 < n) {v : ℕ × ℕ} (hv : v ∈ S n) (k : ℕ) :
    (step n)^[k] v ∈ orbit n v := by
  obtain ⟨L, hL1, hLle, hper⟩ := orbit_periodic hn hv
  unfold orbit
  refine Finset.mem_image.mpr ⟨k % L, Finset.mem_range.mpr ((Nat.mod_lt k hL1).trans_le hLle), ?_⟩
  exact (step_iter_mod v hper k).symm

private lemma orbit_subset_of_invariant {n : ℕ} {T : Finset (ℕ × ℕ)}
    (hinv : ∀ v ∈ T, step n v ∈ T) {v : ℕ × ℕ} (hv : v ∈ T) :
    orbit n v ⊆ T := by
  have hiter : ∀ k : ℕ, (step n)^[k] v ∈ T := by
    intro k
    induction k with
    | zero => exact hv
    | succ k ih => rw [Function.iterate_succ_apply']; exact hinv _ ih
  intro u hu
  rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩
  exact hiter k

private lemma orbit_eq_of_mem {n : ℕ} (hn : 0 < n) {v u : ℕ × ℕ} (hv : v ∈ S n)
    (hu : u ∈ orbit n v) : orbit n u = orbit n v := by
  rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩
  have huS : (step n)^[k] v ∈ S n := step_iter_mem_S hn k hv
  apply Finset.Subset.antisymm
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨r, _, rfl⟩
    rw [← Function.iterate_add_apply]
    exact step_iter_mem_orbit hn hv (r + k)
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨r, _, rfl⟩
    obtain ⟨L, hL1, _, hper⟩ := orbit_periodic hn hv
    have hback : (step n)^[L - k % L] ((step n)^[k] v) = v := by
      rw [← Function.iterate_add_apply]
      have h1 : L - k % L + k = L + (k - k % L) := by
        have hlt := Nat.mod_lt k hL1
        have hle := Nat.mod_le k L
        omega
      rw [step_iter_mod v hper (L - k % L + k)]
      have hmod : (L - k % L + k) % L = 0 := by
        have hlt := Nat.mod_lt k hL1
        have hda := Nat.div_add_mod k L
        have hcalc : L - k % L + k = L * (k / L + 1) := by
          zify [hlt.le]
          have hdaZ : (L : ℤ) * (k / L : ℕ) + (k % L : ℕ) = k := by exact_mod_cast hda
          linarith
        rw [hcalc, Nat.mul_mod_right]
      rw [hmod]
      rfl
    have hw_eq : (step n)^[r + (L - k % L)] ((step n)^[k] v) = (step n)^[r] v := by
      rw [Function.iterate_add_apply, hback]
    rw [← hw_eq]
    exact step_iter_mem_orbit hn huS (r + (L - k % L))

private lemma orbit_card_le_of_period {n L : ℕ} (hL : 0 < L) {v : ℕ × ℕ}
    (hper : (step n)^[L] v = v) : (orbit n v).card ≤ L := by
  have hsub : orbit n v ⊆ (Finset.range L).image (fun r => (step n)^[r] v) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩
    refine Finset.mem_image.mpr ⟨k % L, Finset.mem_range.mpr (Nat.mod_lt k hL), ?_⟩
    exact (step_iter_mod v hper k).symm
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))

private noncomputable def minPeriod {n : ℕ} (hn : 0 < n) {v : ℕ × ℕ} (hv : v ∈ S n) : ℕ :=
  Nat.find (orbit_periodic hn hv)

private lemma minPeriod_pos {n : ℕ} (hn : 0 < n) {v : ℕ × ℕ} (hv : v ∈ S n) :
    0 < minPeriod hn hv :=
  (Nat.find_spec (orbit_periodic hn hv)).1

private lemma minPeriod_le {n : ℕ} (hn : 0 < n) {v : ℕ × ℕ} (hv : v ∈ S n) :
    minPeriod hn hv ≤ n * n :=
  (Nat.find_spec (orbit_periodic hn hv)).2.1

private lemma step_iter_minPeriod {n : ℕ} (hn : 0 < n) {v : ℕ × ℕ} (hv : v ∈ S n) :
    (step n)^[minPeriod hn hv] v = v :=
  (Nat.find_spec (orbit_periodic hn hv)).2.2

private lemma minPeriod_dvd_of_iter_eq {n : ℕ} (hn : 0 < n) {v : ℕ × ℕ} (hv : v ∈ S n)
    {k : ℕ} (hk : (step n)^[k] v = v) : minPeriod hn hv ∣ k := by
  by_contra hnd
  let d := minPeriod hn hv
  have hd0 : 0 < d := minPeriod_pos hn hv
  have hrem0 : 0 < k % d := Nat.pos_of_ne_zero fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
  have hlt : k % d < d := Nat.mod_lt k hd0
  have hper : (step n)^[k % d] v = v := by
    rw [← step_iter_mod v (step_iter_minPeriod hn hv) k, hk]
  have hmin := Nat.find_min (orbit_periodic hn hv) hlt
  exact hmin ⟨hrem0, hlt.le.trans (minPeriod_le hn hv), hper⟩

private lemma orbit_card_eq_minPeriod {n : ℕ} (hn : 0 < n) {v : ℕ × ℕ} (hv : v ∈ S n) :
    (orbit n v).card = minPeriod hn hv := by
  let d := minPeriod hn hv
  have hd0 : 0 < d := minPeriod_pos hn hv
  have hdle : d ≤ n * n := minPeriod_le hn hv
  have hper := step_iter_minPeriod hn hv
  have hEq : orbit n v = (Finset.range d).image (fun r => (step n)^[r] v) := by
    apply Finset.Subset.antisymm
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩
      exact Finset.mem_image.mpr ⟨k % d, Finset.mem_range.mpr (Nat.mod_lt k hd0),
        (step_iter_mod v hper k).symm⟩
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
      rw [Finset.mem_range] at hr
      exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (hr.trans_le hdle), rfl⟩
  rw [hEq, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hadd : (step n)^[i] ((step n)^[j - i] v) = (step n)^[i] v := by
      dsimp only at hij
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, hij.symm]
    have heq := step_iter_injOn hn i (step_iter_mem_S hn (j - i) hv) hv hadd
    have hdvd := minPeriod_dvd_of_iter_eq hn hv heq
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  · have hadd : (step n)^[j] ((step n)^[i - j] v) = (step n)^[j] v := by
      dsimp only at hij
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hgt.le, hij]
    have heq := step_iter_injOn hn j (step_iter_mem_S hn (i - j) hv) hv hadd
    have hdvd := minPeriod_dvd_of_iter_eq hn hv heq
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega

private lemma orbit_card_even_of_no_odd_period {n : ℕ} (hn : 0 < n) {v : ℕ × ℕ} (hv : v ∈ S n)
    (hno : ∀ L : ℕ, 0 < L → Odd L → (step n)^[L] v ≠ v) : Even (orbit n v).card := by
  rw [orbit_card_eq_minPeriod hn hv, Nat.even_iff]
  by_contra hmod
  have hodd : Odd (minPeriod hn hv) := Nat.odd_iff.mpr (by omega)
  exact hno (minPeriod hn hv) (minPeriod_pos hn hv) hodd (step_iter_minPeriod hn hv)

private lemma orbit_count_lower {n L : ℕ} (hn : 0 < n) {T : Finset (ℕ × ℕ)}
    (hbound : ∀ v ∈ T, (orbit n v).card ≤ L) :
    T.card ≤ L * (T.image (orbit n)).card := by
  have hsub : T ⊆ (T.image (orbit n)).biUnion id := by
    intro v hv
    exact Finset.mem_biUnion.mpr ⟨orbit n v, Finset.mem_image_of_mem _ hv, mem_orbit_self hn v⟩
  calc T.card ≤ ((T.image (orbit n)).biUnion id).card := Finset.card_le_card hsub
    _ ≤ ∑ C ∈ T.image (orbit n), C.card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ T.image (orbit n), L := by
      refine Finset.sum_le_sum fun C hC => ?_
      rcases Finset.mem_image.mp hC with ⟨v, hv, rfl⟩
      exact hbound v hv
    _ = L * (T.image (orbit n)).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma orbit_image_disjoint {n : ℕ} (hn : 0 < n) {T₁ T₂ : Finset (ℕ × ℕ)}
    (hdisj : Disjoint T₁ T₂) (hinv₁ : ∀ v ∈ T₁, step n v ∈ T₁) :
    Disjoint (T₁.image (orbit n)) (T₂.image (orbit n)) := by
  rw [Finset.disjoint_left]
  intro C hC₁ hC₂
  rcases Finset.mem_image.mp hC₁ with ⟨v₁, hv₁, rfl⟩
  rcases Finset.mem_image.mp hC₂ with ⟨v₂, hv₂, heq⟩
  have hv₂_orb : v₂ ∈ orbit n v₁ := by
    rw [← heq]
    exact mem_orbit_self hn v₂
  have hv₂_T₁ : v₂ ∈ T₁ := orbit_subset_of_invariant hinv₁ hv₁ hv₂_orb
  exact (Finset.disjoint_left.mp hdisj hv₂_T₁) hv₂

/-! ## Orbit invariants and matrix representation -/

private def invar (v : ℕ × ℕ) : ℤ :=
  (v.1 : ℤ) ^ 2 + (v.1 : ℤ) * (v.2 : ℤ) - (v.2 : ℤ) ^ 2

private lemma invar_step {n : ℕ} (hn : 0 < n) (v : ℕ × ℕ) :
    (n : ℤ) ∣ invar (step n v) + invar v := by
  unfold step invar
  dsimp only
  have hmod : ((v.1 + v.2) % n : ℤ) = (v.1 : ℤ) + (v.2 : ℤ) - (n : ℤ) * (((v.1 + v.2) / n : ℕ) : ℤ) := by
    have hda := Nat.div_add_mod (v.1 + v.2) n
    have hmod' : (v.1 + v.2) % n = v.1 + v.2 - n * ((v.1 + v.2) / n) := by omega
    zify [Nat.mul_div_le (v.1 + v.2) n] at hmod'
    exact hmod'
  have hcast : (((v.1 + v.2) % n : ℕ) : ℤ) = (v.1 : ℤ) + (v.2 : ℤ) - (n : ℤ) * (((v.1 + v.2) / n : ℕ) : ℤ) :=
    hmod
  rw [hcast]
  refine ⟨-(v.2 : ℤ) * (((v.1 + v.2) / n : ℕ) : ℤ) +
      2 * ((v.1 : ℤ) + (v.2 : ℤ)) * (((v.1 + v.2) / n : ℕ) : ℤ) -
      (n : ℤ) * (((v.1 + v.2) / n : ℕ) : ℤ) ^ 2, ?_⟩
  ring

private lemma invar_step_iter {n : ℕ} (hn : 0 < n) (v : ℕ × ℕ) (k : ℕ) :
    (n : ℤ) ∣ invar ((step n)^[k] v) - (-1 : ℤ) ^ k * invar v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep := invar_step hn ((step n)^[k] v)
    have hmul : (n : ℤ) ∣ (invar (step n ((step n)^[k] v)) + invar ((step n)^[k] v)) -
        (invar ((step n)^[k] v) - (-1 : ℤ) ^ k * invar v) := dvd_sub hstep ih
    convert hmul using 1
    rw [pow_succ]
    ring

private def Mℤ : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 1]

private def stepZ {n : ℕ} (p : Fin 2 → ZMod n) : Fin 2 → ZMod n :=
  ![p 1, p 0 + p 1]

private lemma M_mulVec_eq {n : ℕ} (p : Fin 2 → ZMod n) :
    (Mℤ.map (Int.castRingHom (ZMod n))).mulVec p = stepZ p := by
  ext i
  fin_cases i <;> simp [Mℤ, stepZ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma mulVec_mul {α : Type*} [CommRing α]
    (A B : Matrix (Fin 2) (Fin 2) α) (x : Fin 2 → α) :
    (A * B).mulVec x = A.mulVec (B.mulVec x) := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply] <;> ring

private lemma M_pow_mulVec_eq {n : ℕ} (k : ℕ) (p : Fin 2 → ZMod n) :
    ((Mℤ ^ k).map (Int.castRingHom (ZMod n))).mulVec p = stepZ^[k] p := by
  induction k with
  | zero =>
    ext i
    simp [Matrix.one_mulVec]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, pow_succ', Matrix.map_mul, mulVec_mul,
      M_mulVec_eq]

private lemma stepZ_iter_eq {n : ℕ} (k : ℕ) (v : ℕ × ℕ) :
    stepZ^[k] ![(v.1 : ZMod n), (v.2 : ZMod n)] =
      ![(((step n)^[k] v).1 : ZMod n), (((step n)^[k] v).2 : ZMod n)] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    ext i
    fin_cases i
    · rfl
    · simp [stepZ, step, ZMod.natCast_mod]

private lemma step_iter_eq_of_matrix_dvd {n d m L : ℕ} (hn : 0 < n) (hnd : n = m * d)
    {v : ℕ × ℕ} (hv : v ∈ S n) (hd1 : d ∣ v.1) (hd2 : d ∣ v.2)
    (hM : ∀ i j : Fin 2, (m : ℤ) ∣ (Mℤ ^ L - 1) i j) :
    (step n)^[L] v = v := by
  have hZ : ![( ((step n)^[L] v).1 : ZMod n ), ( ((step n)^[L] v).2 : ZMod n )] =
      ![(v.1 : ZMod n), (v.2 : ZMod n)] := by
    rw [← stepZ_iter_eq L v, ← M_pow_mulVec_eq L]
    have hdiff : ((Mℤ ^ L).map (Int.cast : ℤ → ZMod n)).mulVec ![(v.1 : ZMod n), (v.2 : ZMod n)] =
        ![(v.1 : ZMod n), (v.2 : ZMod n)] := by
      have hz : (((Mℤ ^ L - 1).map (Int.cast : ℤ → ZMod n)).mulVec ![(v.1 : ZMod n), (v.2 : ZMod n)]) = 0 := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
          Matrix.sub_apply, Matrix.one_apply, Pi.zero_apply]
        rcases hd1 with ⟨w1, hw1⟩
        rcases hd2 with ⟨w2, hw2⟩
        rcases hM i 0 with ⟨c0, hc0⟩
        rcases hM i 1 with ⟨c1, hc1⟩
        have hsub0 : (Mℤ ^ L) i 0 - (if i = 0 then (1 : ℤ) else 0) = (m : ℤ) * c0 := by
          fin_cases i <;> simpa using hc0
        have hsub1 : (Mℤ ^ L) i 1 - (if i = 1 then (1 : ℤ) else 0) = (m : ℤ) * c1 := by
          fin_cases i <;> simpa using hc1
        have h0' : (((Mℤ ^ L) i 0 - if i = 0 then (1 : ℤ) else 0 : ℤ) : ZMod n) * (v.1 : ZMod n) = 0 := by
          rw [hsub0, hw1]
          push_cast
          have hmn : ((m * d : ℕ) : ZMod n) = 0 := by
            rw [← hnd, ZMod.natCast_self]
          calc ((m : ZMod n) * (c0 : ZMod n)) * ((d : ZMod n) * (w1 : ZMod n))
              = ((m * d : ℕ) : ZMod n) * ((c0 : ZMod n) * (w1 : ZMod n)) := by push_cast; ring
            _ = 0 := by rw [hmn, zero_mul]
        have h1' : (((Mℤ ^ L) i 1 - if i = 1 then (1 : ℤ) else 0 : ℤ) : ZMod n) * (v.2 : ZMod n) = 0 := by
          rw [hsub1, hw2]
          push_cast
          have hmn : ((m * d : ℕ) : ZMod n) = 0 := by
            rw [← hnd, ZMod.natCast_self]
          calc ((m : ZMod n) * (c1 : ZMod n)) * ((d : ZMod n) * (w2 : ZMod n))
              = ((m * d : ℕ) : ZMod n) * ((c1 : ZMod n) * (w2 : ZMod n)) := by push_cast; ring
            _ = 0 := by rw [hmn, zero_mul]
        fin_cases i <;> simp at h0' h1' ⊢ <;> linear_combination h0' + h1'
      have hsub_mv : ((Mℤ ^ L).map (Int.cast : ℤ → ZMod n)).mulVec ![(v.1 : ZMod n), (v.2 : ZMod n)] -
          (1 : Matrix (Fin 2) (Fin 2) (ZMod n)).mulVec ![(v.1 : ZMod n), (v.2 : ZMod n)] = 0 := by
        rw [← Matrix.sub_mulVec]
        convert hz using 2
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      rw [Matrix.one_mulVec] at hsub_mv
      exact sub_eq_zero.mp hsub_mv
    exact hdiff
  have hv1 := step_iter_mem_S hn L hv
  rw [mem_S_iff] at hv hv1
  have hc1 := congrArg (fun p : Fin 2 → ZMod n => (p 0).val) hZ
  have hc2 := congrArg (fun p : Fin 2 → ZMod n => (p 1).val) hZ
  have : NeZero n := ⟨hn.ne'⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ZMod.val_natCast,
    Nat.mod_eq_of_lt hv.1, Nat.mod_eq_of_lt hv.2,
    Nat.mod_eq_of_lt hv1.1, Nat.mod_eq_of_lt hv1.2] at hc1 hc2
  exact Prod.ext hc1 hc2

/-! ## Binomial lifting for matrices over ℤ -/

private lemma matrix_lift_prime {p : ℕ} (hp : p.Prime) {A : Matrix (Fin 2) (Fin 2) ℤ}
    {m : ℕ} (hm : 1 ≤ m) (hA : ∀ i j : Fin 2, (p ^ m : ℤ) ∣ (A - 1) i j) :
    ∀ i j : Fin 2, (p ^ (m + 1) : ℤ) ∣ (A ^ p - 1) i j := by
  let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => (A - 1) i j / (p ^ m : ℤ)
  have hAB : A = 1 + (p ^ m : ℤ) • B := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      B, Matrix.of_apply]
    have hd := hA i j
    simp only [Matrix.sub_apply, Matrix.one_apply] at hd
    have hmul := Int.mul_ediv_cancel' hd
    rw [hmul]
    ring
  have hcomm : Commute ((p ^ m : ℤ) • B) (1 : Matrix (Fin 2) (Fin 2) ℤ) := Commute.one_right _
  have hpow : A ^ p = 1 + ∑ k ∈ Finset.range p,
      ((Nat.choose p (k + 1) : ℤ) * ((p ^ m : ℤ) ^ (k + 1))) • (B ^ (k + 1)) := by
    rw [hAB, add_comm 1 _, hcomm.add_pow, Finset.sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, tsub_zero, one_pow]
    rw [add_comm _ (1 : Matrix (Fin 2) (Fin 2) ℤ)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ext i j
    simp only [smul_pow, Matrix.mul_apply, Matrix.natCast_apply, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul]
    fin_cases j <;> simp <;> ring
  intro i j
  have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → Matrix (Fin 2) (Fin 2) ℤ) (a b : Fin 2),
      (∑ k ∈ s, f k) a b = ∑ k ∈ s, f k a b := by
    intro s f a b
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => simp [Finset.sum_insert hx, ih]
  rw [hpow, add_sub_cancel_left, hsum_apply]
  refine Finset.dvd_sum fun k hk => ?_
  rw [Finset.mem_range] at hk
  simp only [Matrix.smul_apply, smul_eq_mul]
  refine dvd_mul_of_dvd_left ?_ ((B ^ (k + 1)) i j)
  by_cases hk0 : k = 0
  · subst hk0
    rw [zero_add, Nat.choose_one_right, pow_one, pow_succ']
  · by_cases hkp : k + 1 = p
    · have hexp : m + 1 ≤ m * (k + 1) := by
        rw [hkp]
        have hp2 := hp.two_le
        nlinarith
      rw [← pow_mul]
      exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) hexp) _
    · have hdvd_ch : (p : ℤ) ∣ (Nat.choose p (k + 1) : ℤ) := by
        exact_mod_cast hp.dvd_choose_self (by omega) (by omega)
      have hexp : m ≤ m * (k + 1) := Nat.le_mul_of_pos_right m (by omega)
      have hpow_dvd : (p ^ m : ℤ) ∣ (p ^ m : ℤ) ^ (k + 1) := by
        rw [← pow_mul]
        exact pow_dvd_pow (p : ℤ) hexp
      rw [pow_succ']
      exact mul_dvd_mul hdvd_ch hpow_dvd

private lemma matrix_lift_prime_pow {p : ℕ} (hp : p.Prime) {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : ∀ i j : Fin 2, (p : ℤ) ∣ (A - 1) i j) (j : ℕ) (hj : 1 ≤ j) :
    ∀ i j' : Fin 2, (p ^ j : ℤ) ∣ (A ^ (p ^ (j - 1)) - 1) i j' := by
  induction j, hj using Nat.le_induction with
  | base =>
    simpa using hA
  | succ m hm ih =>
    have hpow : A ^ (p ^ (m + 1 - 1)) = (A ^ (p ^ (m - 1))) ^ p := by
      rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ, pow_mul]
    rw [hpow]
    exact matrix_lift_prime hp hm ih

/-! ## Level subsets `T_level` for prime powers -/

private noncomputable def Mset (p k m : ℕ) : Finset (ℕ × ℕ) :=
  (S (p ^ k)).filter fun v => m ∣ v.1 ∧ m ∣ v.2

private noncomputable def Tlevel (p k j : ℕ) : Finset (ℕ × ℕ) :=
  Mset p k (p ^ (k - j)) \ Mset p k (p ^ (k - j + 1))

private lemma Mset_invariant {p k m : ℕ} (hp : 0 < p) (hm : m ∣ p ^ k) {v : ℕ × ℕ} :
    v ∈ Mset p k m → step (p ^ k) v ∈ Mset p k m := by
  intro hv
  rw [Mset, Finset.mem_filter] at hv ⊢
  refine ⟨step_mem_S (pow_pos hp k) hv.1, hv.2.2, ?_⟩
  exact Nat.dvd_mod_iff hm |>.mpr (dvd_add hv.2.1 hv.2.2)

private lemma Mset_invariant_iff {p k m : ℕ} (hp : 0 < p) (hm : m ∣ p ^ k) {v : ℕ × ℕ}
    (hvS : v ∈ S (p ^ k)) : step (p ^ k) v ∈ Mset p k m ↔ v ∈ Mset p k m := by
  constructor
  · intro hs
    rw [Mset, Finset.mem_filter] at hs ⊢
    refine ⟨hvS, ?_, hs.2.1⟩
    have hsum : m ∣ v.1 + v.2 := (Nat.dvd_mod_iff hm).mp hs.2.2
    exact (Nat.dvd_add_left hs.2.1).mp hsum
  · exact Mset_invariant hp hm

private lemma Tlevel_invariant {p k j : ℕ} (hp : 0 < p) (hj : 1 ≤ j) (hjk : j ≤ k) :
    ∀ v ∈ Tlevel p k j, step (p ^ k) v ∈ Tlevel p k j := by
  intro v hv
  rw [Tlevel, Finset.mem_sdiff] at hv ⊢
  have hvS : v ∈ S (p ^ k) := (Finset.mem_filter.mp hv.1).1
  have hm1 : p ^ (k - j) ∣ p ^ k := pow_dvd_pow p (by omega)
  have hm2 : p ^ (k - j + 1) ∣ p ^ k := pow_dvd_pow p (by omega)
  refine ⟨Mset_invariant hp hm1 hv.1, ?_⟩
  intro hmem
  exact hv.2 ((Mset_invariant_iff hp hm2 hvS).mp hmem)

private lemma Tlevel_subset_S (p k j : ℕ) : Tlevel p k j ⊆ S (p ^ k) := by
  intro v hv
  rw [Tlevel, Finset.mem_sdiff, Mset, Finset.mem_filter] at hv
  exact hv.1.1

private lemma Tlevel_disjoint {p k j₁ j₂ : ℕ} (h12 : j₁ < j₂) (hj₂ : j₂ ≤ k) :
    Disjoint (Tlevel p k j₁) (Tlevel p k j₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [Tlevel, Finset.mem_sdiff, Mset, Finset.mem_filter] at hv₁ hv₂
  have hdvd : p ^ (k - j₂ + 1) ∣ p ^ (k - j₁) := pow_dvd_pow p (by omega)
  exact hv₂.2 (Finset.mem_filter.mpr ⟨hv₁.1.1, hdvd.trans hv₁.1.2.1, hdvd.trans hv₁.1.2.2⟩)

private lemma Tlevel_disjoint_zero {p k j : ℕ} (hp : 0 < p) (hj : 1 ≤ j) (hjk : j ≤ k) :
    Disjoint ({(0, 0)} : Finset (ℕ × ℕ)) (Tlevel p k j) := by
  rw [Finset.disjoint_left]
  intro v hv0 hv
  rw [Finset.mem_singleton] at hv0
  subst hv0
  rw [Tlevel, Finset.mem_sdiff, Mset, Finset.mem_filter] at hv
  exact hv.2 (Finset.mem_filter.mpr ⟨mem_S_iff.mpr ⟨pow_pos hp k, pow_pos hp k⟩,
    dvd_zero _, dvd_zero _⟩)

private lemma Mset_card {p k d : ℕ} (hp : 0 < p) (hd : d ≤ k) :
    (Mset p k (p ^ (k - d))).card = (p ^ d) ^ 2 := by
  have hbij : Finset.card (Mset p k (p ^ (k - d))) = Finset.card (S (p ^ d)) := by
    refine Finset.card_bij (fun v _ => (v.1 / p ^ (k - d), v.2 / p ^ (k - d)))
      (fun v hv => ?_) (fun v hv w hw heq => ?_) (fun w hw => ?_)
    · rw [Mset, Finset.mem_filter, mem_S_iff] at hv
      rw [mem_S_iff]
      have hpos : 0 < p ^ (k - d) := pow_pos hp _
      have hmul : p ^ (k - d) * p ^ d = p ^ k := by rw [← pow_add, Nat.sub_add_cancel hd]
      exact ⟨Nat.div_lt_of_lt_mul (by rw [hmul]; exact hv.1.1),
        Nat.div_lt_of_lt_mul (by rw [hmul]; exact hv.1.2)⟩
    · rw [Mset, Finset.mem_filter] at hv hw
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only at h1 h2
      ext
      · rw [← Nat.mul_div_cancel' hv.2.1, ← Nat.mul_div_cancel' hw.2.1, h1]
      · rw [← Nat.mul_div_cancel' hv.2.2, ← Nat.mul_div_cancel' hw.2.2, h2]
    · rw [mem_S_iff] at hw
      refine ⟨(p ^ (k - d) * w.1, p ^ (k - d) * w.2), ?_, ?_⟩
      · rw [Mset, Finset.mem_filter, mem_S_iff]
        have hmul : p ^ (k - d) * p ^ d = p ^ k := by rw [← pow_add, Nat.sub_add_cancel hd]
        exact ⟨⟨by rw [← hmul]; exact Nat.mul_lt_mul_of_pos_left hw.1 (pow_pos hp _),
          by rw [← hmul]; exact Nat.mul_lt_mul_of_pos_left hw.2 (pow_pos hp _)⟩,
          dvd_mul_right _ _, dvd_mul_right _ _⟩
      · ext <;> exact Nat.mul_div_right _ (pow_pos hp _)
  rw [hbij, S_card, sq]

private lemma Tlevel_card {p k j : ℕ} (hp : 0 < p) (hj : 1 ≤ j) (hjk : j ≤ k) :
    (Tlevel p k j).card = (p ^ j) ^ 2 - (p ^ (j - 1)) ^ 2 := by
  have hsub : Mset p k (p ^ (k - j + 1)) ⊆ Mset p k (p ^ (k - j)) := by
    intro v hv
    rw [Mset, Finset.mem_filter] at hv ⊢
    have hd : p ^ (k - j) ∣ p ^ (k - j + 1) := pow_dvd_pow p (Nat.le_succ _)
    exact ⟨hv.1, hd.trans hv.2.1, hd.trans hv.2.2⟩
  rw [Tlevel, Finset.card_sdiff_of_subset hsub, Mset_card hp hjk]
  have heq : k - j + 1 = k - (j - 1) := by omega
  rw [heq, Mset_card hp (by omega)]

private lemma count_from_levels {n : ℕ} (hn : 0 < n) {k : ℕ} (f : ℕ → Finset (ℕ × ℕ))
    (c : ℕ → ℕ)
    (hsub : ∀ j ∈ Finset.Icc 1 k, f j ⊆ S n)
    (hinv : ∀ j ∈ Finset.Icc 1 k, ∀ v ∈ f j, step n v ∈ f j)
    (hdisj : ∀ j₁ ∈ Finset.Icc 1 k, ∀ j₂ ∈ Finset.Icc 1 k, j₁ < j₂ → Disjoint (f j₁) (f j₂))
    (hdisj0 : ∀ j ∈ Finset.Icc 1 k, Disjoint ({(0, 0)} : Finset (ℕ × ℕ)) (f j))
    (hcount : ∀ j ∈ Finset.Icc 1 k, c j ≤ (f j |>.image (orbit n)).card) :
    1 + ∑ j ∈ Finset.Icc 1 k, c j ≤ a n := by
  let zeroOrb : Finset (Finset (ℕ × ℕ)) := ({(0, 0)} : Finset (ℕ × ℕ)).image (orbit n)
  let orbFam : ℕ → Finset (Finset (ℕ × ℕ)) := fun j => (f j).image (orbit n)
  have hzero_in : zeroOrb ⊆ (S n).image (orbit n) := by
    refine Finset.image_subset_image ?_
    intro v hv
    rw [Finset.mem_singleton] at hv
    subst hv
    exact mem_S_iff.mpr ⟨hn, hn⟩
  have hzero_inv : ∀ v ∈ ({(0, 0)} : Finset (ℕ × ℕ)), step n v ∈ ({(0, 0)} : Finset (ℕ × ℕ)) := by
    intro v hv
    rw [Finset.mem_singleton] at hv
    subst hv
    simp [step, Nat.zero_mod]
  have hfam_sub : (Finset.Icc 1 k).biUnion orbFam ⊆ (S n).image (orbit n) := by
    refine Finset.biUnion_subset.mpr fun j hj => Finset.image_subset_image (hsub j hj)
  have hdisj_zero_fam : Disjoint zeroOrb ((Finset.Icc 1 k).biUnion orbFam) := by
    rw [Finset.disjoint_biUnion_right]
    intro j hj
    exact orbit_image_disjoint hn (hdisj0 j hj) hzero_inv
  have hdisj_pw : Set.PairwiseDisjoint (Finset.Icc 1 k : Set ℕ) orbFam := by
    intro j₁ hj₁ j₂ hj₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact orbit_image_disjoint hn (hdisj j₁ hj₁ j₂ hj₂ hlt) (hinv j₁ hj₁)
    · exact (orbit_image_disjoint hn (hdisj j₂ hj₂ j₁ hj₁ hgt) (hinv j₂ hj₂)).symm
  have hunion_sub : zeroOrb ∪ (Finset.Icc 1 k).biUnion orbFam ⊆ (S n).image (orbit n) :=
    Finset.union_subset hzero_in hfam_sub
  have hle_a := Finset.card_le_card hunion_sub
  rw [Finset.card_union_of_disjoint hdisj_zero_fam, Finset.card_biUnion hdisj_pw] at hle_a
  have hzc : zeroOrb.card = 1 := by simp [zeroOrb]
  rw [hzc] at hle_a
  refine le_trans ?_ hle_a
  exact Nat.add_le_add_left (Finset.sum_le_sum fun j hj => hcount j hj) 1

/-! ## Prime power `p = 2` -/

private lemma zero_orbit_eq {n : ℕ} (hn : 0 < n) : orbit n (0, 0) = {(0, 0)} := by
  have h0 : ∀ m : ℕ, (step n)^[m] (0, 0) = (0, 0) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih]; simp [step, Nat.zero_mod]
  ext u
  simp only [orbit, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨t, _, rfl⟩
    exact h0 t
  · rintro rfl
    exact ⟨0, Nat.mul_pos hn hn, rfl⟩

private lemma M_pow_three_mod_two :
    ∀ i j : Fin 2, (2 : ℤ) ∣ ((Mℤ ^ 3 - 1 : Matrix (Fin 2) (Fin 2) ℤ) i j) := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private lemma M_pow_two_pow_mod {j : ℕ} (hj : 1 ≤ j) :
    ∀ i j' : Fin 2, ((2 ^ j : ℕ) : ℤ) ∣ ((Mℤ ^ (3 * 2 ^ (j - 1)) - 1 : Matrix (Fin 2) (Fin 2) ℤ) i j') := by
  have h := matrix_lift_prime_pow Nat.prime_two
    (fun i j' => by simpa using M_pow_three_mod_two i j') j hj
  intro i j'
  rw [pow_mul]
  simpa using h i j'

private lemma a_two_pow {k : ℕ} (hk : 1 ≤ k) : 2 ^ k ≤ a (2 ^ k) := by
  have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
  have hcnt := count_from_levels hpos (fun j => Tlevel 2 k j) (fun j => 2 ^ (j - 1))
    (fun j _ => Tlevel_subset_S 2 k j)
    (fun j hj => Tlevel_invariant (by norm_num) (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
    (fun j₁ hj₁ j₂ hj₂ hlt => Tlevel_disjoint hlt (Finset.mem_Icc.mp hj₂).2)
    (fun j hj => Tlevel_disjoint_zero (by norm_num) (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
    (fun j hj => by
      have hj1 := (Finset.mem_Icc.mp hj).1
      have hjk := (Finset.mem_Icc.mp hj).2
      have hcard := Tlevel_card (p := 2) (k := k) (j := j) (by norm_num) hj1 hjk
      have hbound : ∀ v ∈ Tlevel 2 k j, (orbit (2 ^ k) v).card ≤ 3 * 2 ^ (j - 1) := by
        intro v hv
        have hvS := Tlevel_subset_S 2 k j hv
        have hvM := (Finset.mem_sdiff.mp hv).1
        rw [Mset, Finset.mem_filter] at hvM
        have hper := step_iter_eq_of_matrix_dvd hpos
          (show 2 ^ k = 2 ^ j * 2 ^ (k - j) by rw [← pow_add, Nat.add_sub_cancel' hjk])
          hvS hvM.2.1 hvM.2.2 (M_pow_two_pow_mod hj1)
        exact orbit_card_le_of_period (mul_pos (by omega) (pow_pos (by omega) _)) hper
      have horb := orbit_count_lower hpos hbound
      rw [hcard] at horb
      have hT : (2 ^ j) ^ 2 - (2 ^ (j - 1)) ^ 2 = (3 * 2 ^ (j - 1)) * 2 ^ (j - 1) := by
        have h2j : 2 ^ j = 2 * 2 ^ (j - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hj1]
        rw [h2j]
        ring_nf
        omega
      rw [hT] at horb
      exact Nat.le_of_mul_le_mul_left horb (by positivity))
  have hsum : 1 + ∑ j ∈ Finset.Icc 1 k, 2 ^ (j - 1) = 2 ^ k := by
    clear hcnt hpos
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ← add_assoc, ih, Nat.add_sub_cancel, pow_succ, mul_two]
  rw [hsum] at hcnt
  exact hcnt

/-! ## Prime power `p = 5` -/

private def C5 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 3; 3, 4]

private lemma M_pow_four_eq : Mℤ ^ 4 = 1 + C5 := by decide

private lemma C5_sq_eq : C5 ^ 2 = (5 : ℤ) • (1 + C5) := by decide

private lemma M_pow_twenty_mod_five :
    ∀ i j : Fin 2, (5 : ℤ) ∣ ((Mℤ ^ 20 - 1 : Matrix (Fin 2) (Fin 2) ℤ) i j) := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private lemma M_pow_twenty_five_pow_mod {j : ℕ} (hj : 1 ≤ j) :
    ∀ i j' : Fin 2, ((5 ^ j : ℕ) : ℤ) ∣ ((Mℤ ^ (20 * 5 ^ (j - 1)) - 1 : Matrix (Fin 2) (Fin 2) ℤ) i j') := by
  have h := matrix_lift_prime_pow (by decide : Nat.Prime 5)
    (fun i j' => by simpa using M_pow_twenty_mod_five i j') j hj
  intro i j'
  rw [pow_mul]
  simpa using h i j'

private lemma M_pow_four_five_pow_eq (j : ℕ) (hj : 1 ≤ j) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℤ,
      Mℤ ^ (4 * 5 ^ (j - 1)) = 1 + (5 ^ (j - 1) : ℤ) • C5 + (5 ^ j : ℤ) • R := by
  induction j, hj using Nat.le_induction with
  | base =>
    refine ⟨0, ?_⟩
    simp [M_pow_four_eq]
  | succ m hm ih =>
    rcases ih with ⟨R, hR⟩
    let D : Matrix (Fin 2) (Fin 2) ℤ := C5 + (5 : ℤ) • R
    have hD_eq : Mℤ ^ (4 * 5 ^ (m - 1)) = 1 + (5 ^ (m - 1) : ℤ) • D := by
      rw [hR, smul_add, smul_smul,
        show (5 : ℤ) ^ (m - 1) * 5 = (5 : ℤ) ^ m by rw [← pow_succ, Nat.sub_add_cancel hm],
        add_assoc]
    have hpow : Mℤ ^ (4 * 5 ^ (m + 1 - 1)) = ((5 ^ (m - 1) : ℤ) • D + 1) ^ 5 := by
      rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ, ← mul_assoc, pow_mul, hD_eq, add_comm 1 _]
    have hcomm : Commute ((5 ^ (m - 1) : ℤ) • D) (1 : Matrix (Fin 2) (Fin 2) ℤ) :=
      Commute.one_right _
    rw [hpow, hcomm.add_pow, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_pow, pow_zero,
      Nat.choose_one_right, pow_one, mul_one, show Nat.choose 5 2 = 10 by decide,
      show Nat.choose 5 3 = 10 by decide, show Nat.choose 5 4 = 5 by decide,
      show Nat.choose 5 5 = 1 by decide, tsub_zero]
    have hD2 : D ^ 2 = (5 : ℤ) • (1 + C5 + (2 : ℤ) • (C5 * R) + (5 : ℤ) • R ^ 2) := by
      have hCR : C5 * R = R * C5 := by
        have hM_comm : (1 + C5) * Mℤ ^ (4 * 5 ^ (m - 1)) = Mℤ ^ (4 * 5 ^ (m - 1)) * (1 + C5) := by
          rw [← M_pow_four_eq, ← pow_add, add_comm 4, pow_add]
        have hC_comm : C5 * (Mℤ ^ (4 * 5 ^ (m - 1)) - 1) = (Mℤ ^ (4 * 5 ^ (m - 1)) - 1) * C5 := by
          have h1 : C5 * Mℤ ^ (4 * 5 ^ (m - 1)) = Mℤ ^ (4 * 5 ^ (m - 1)) * C5 := by
            have := congrArg (fun X => X - Mℤ ^ (4 * 5 ^ (m - 1))) hM_comm
            simpa [add_mul, mul_add] using this
          rw [mul_sub, sub_mul, mul_one, one_mul, h1]
        have hsub : Mℤ ^ (4 * 5 ^ (m - 1)) - 1 = (5 ^ (m - 1) : ℤ) • C5 + (5 ^ m : ℤ) • R := by
          rw [hR]; abel
        rw [hsub, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc] at hC_comm
        ext i j
        have hij := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ => X i j) hC_comm
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
        have h5ne : (5 ^ m : ℤ) ≠ 0 := by positivity
        exact Int.eq_of_mul_eq_mul_left h5ne (by linarith)
      calc D ^ 2 = (C5 + (5 : ℤ) • R) * (C5 + (5 : ℤ) • R) := sq D
        _ = C5 ^ 2 + (5 : ℤ) • (C5 * R) + (5 : ℤ) • (R * C5) + (25 : ℤ) • R ^ 2 := by
          ext a b
          simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, sq, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul]
          ring
        _ = (5 : ℤ) • (1 + C5) + (5 : ℤ) • (C5 * R) + (5 : ℤ) • (C5 * R) + (25 : ℤ) • R ^ 2 := by
          rw [C5_sq_eq, hCR]
        _ = (5 : ℤ) • (1 + C5 + (2 : ℤ) • (C5 * R) + (5 : ℤ) • R ^ 2) := by
          ext a b
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring
    let E : Matrix (Fin 2) (Fin 2) ℤ := 1 + C5 + (2 : ℤ) • (C5 * R) + (5 : ℤ) • R ^ 2
    have hD2E : D ^ 2 = (5 : ℤ) • E := hD2
    have hD3E : D ^ 3 = (5 : ℤ) • (D * E) := by rw [pow_succ', hD2E, mul_smul_comm]
    have hD4E : D ^ 4 = (25 : ℤ) • (E ^ 2) := by
      rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, hD2E, smul_mul_smul, sq]
      norm_num
    have hD5E : D ^ 5 = (25 : ℤ) • (D * E ^ 2) := by
      rw [pow_succ', hD4E, mul_smul_comm]
    have hmul_nat : ∀ (X : Matrix (Fin 2) (Fin 2) ℤ) (c : ℕ),
        X * (c : Matrix (Fin 2) (Fin 2) ℤ) = (c : ℤ) • X := fun X c => by
      ext a b
      fin_cases b <;> simp [Matrix.mul_apply, Matrix.natCast_apply, Fin.sum_univ_two, mul_comm]
    have hmul5 : ∀ X : Matrix (Fin 2) (Fin 2) ℤ, X * (5 : Matrix (Fin 2) (Fin 2) ℤ) = (5 : ℤ) • X :=
      fun X => hmul_nat X 5
    have hmul10 : ∀ X : Matrix (Fin 2) (Fin 2) ℤ, X * (10 : Matrix (Fin 2) (Fin 2) ℤ) = (10 : ℤ) • X :=
      fun X => hmul_nat X 10
    simp only [Nat.cast_ofNat, pow_zero, one_mul, mul_one]
    rw [smul_pow, smul_pow, smul_pow, smul_pow]
    rw [hD2E, hD3E, hD4E, hD5E]
    simp only [hmul5, hmul10]
    have hp1 : 1 + ((5 : ℤ) * (5 ^ (m - 1) : ℤ)) • D =
        1 + (5 ^ m : ℤ) • C5 + (5 ^ (m + 1) : ℤ) • R := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
      simp only [D, smul_add, smul_smul, ← pow_succ]
      abel
    have he2 : m + 1 ≤ 2 * (m - 1) + 2 := by omega
    have he3 : m + 1 ≤ 3 * (m - 1) + 2 := by omega
    have he4 : m + 1 ≤ 4 * (m - 1) + 3 := by omega
    have he5 : m + 1 ≤ 5 * (m - 1) + 2 := by omega
    refine ⟨R + (2 * 5 ^ (2 * (m - 1) + 2 - (m + 1)) : ℤ) • E +
        (2 * 5 ^ (3 * (m - 1) + 2 - (m + 1)) : ℤ) • (D * E) +
        (5 ^ (4 * (m - 1) + 3 - (m + 1)) : ℤ) • (E ^ 2) +
        (5 ^ (5 * (m - 1) + 2 - (m + 1)) : ℤ) • (D * E ^ 2), ?_⟩
    have h2 : (10 : ℤ) * ((5 ^ (m - 1) : ℤ) ^ 2 * 5) =
        (5 ^ (m + 1) : ℤ) * (2 * 5 ^ (2 * (m - 1) + 2 - (m + 1))) := by
      rw [← pow_mul, mul_comm (m - 1)]
      calc (10 : ℤ) * ((5 : ℤ) ^ (2 * (m - 1)) * 5)
          = 2 * (5 : ℤ) ^ (2 * (m - 1) + 2) := by
            rw [show (10 : ℤ) = 2 * 5 by norm_num,
                show 2 * (m - 1) + 2 = 2 * (m - 1) + 1 + 1 by omega, pow_succ, pow_succ]
            ring
        _ = (5 : ℤ) ^ (m + 1) * (2 * (5 : ℤ) ^ (2 * (m - 1) + 2 - (m + 1))) := by
          rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' he2]
    have h3 : (10 : ℤ) * ((5 ^ (m - 1) : ℤ) ^ 3 * 5) =
        (5 ^ (m + 1) : ℤ) * (2 * 5 ^ (3 * (m - 1) + 2 - (m + 1))) := by
      rw [← pow_mul, mul_comm (m - 1)]
      calc (10 : ℤ) * ((5 : ℤ) ^ (3 * (m - 1)) * 5)
          = 2 * (5 : ℤ) ^ (3 * (m - 1) + 2) := by
            rw [show (10 : ℤ) = 2 * 5 by norm_num,
                show 3 * (m - 1) + 2 = 3 * (m - 1) + 1 + 1 by omega, pow_succ, pow_succ]
            ring
        _ = (5 : ℤ) ^ (m + 1) * (2 * (5 : ℤ) ^ (3 * (m - 1) + 2 - (m + 1))) := by
          rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' he3]
    have h4 : (5 : ℤ) * ((5 ^ (m - 1) : ℤ) ^ 4 * 25) =
        (5 ^ (m + 1) : ℤ) * (5 ^ (4 * (m - 1) + 3 - (m + 1))) := by
      rw [← pow_mul, mul_comm (m - 1)]
      calc (5 : ℤ) * ((5 : ℤ) ^ (4 * (m - 1)) * 25)
          = (5 : ℤ) ^ (4 * (m - 1) + 3) := by
            rw [show (25 : ℤ) = 5 ^ 2 by norm_num]; ring
        _ = (5 : ℤ) ^ (m + 1) * (5 : ℤ) ^ (4 * (m - 1) + 3 - (m + 1)) := by
          rw [← pow_add, Nat.add_sub_cancel' he4]
    have h5 : (5 ^ (m - 1) : ℤ) ^ 5 * 25 =
        (5 ^ (m + 1) : ℤ) * (5 ^ (5 * (m - 1) + 2 - (m + 1))) := by
      rw [← pow_mul, mul_comm (m - 1)]
      calc (5 : ℤ) ^ (5 * (m - 1)) * 25
          = (5 : ℤ) ^ (5 * (m - 1) + 2) := by
            rw [show (25 : ℤ) = 5 ^ 2 by norm_num, ← pow_add]
        _ = (5 : ℤ) ^ (m + 1) * (5 : ℤ) ^ (5 * (m - 1) + 2 - (m + 1)) := by
          rw [← pow_add, Nat.add_sub_cancel' he5]
    simp only [smul_smul, h2, h3, h4, h5]
    rw [hp1]
    simp only [smul_add, smul_smul, Nat.add_sub_cancel]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

private noncomputable def K5 (k j : ℕ) : Finset (ℕ × ℕ) :=
  (Tlevel 5 k j).filter fun v => (step (5 ^ k))^[4 * 5 ^ (j - 1)] v = v

private lemma K5_invariant {k j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    ∀ v ∈ K5 k j, step (5 ^ k) v ∈ K5 k j := by
  intro v hv
  rw [K5, Finset.mem_filter] at hv ⊢
  refine ⟨Tlevel_invariant (by norm_num) hj hjk v hv.1, ?_⟩
  rw [← Function.iterate_succ_apply (step (5 ^ k)), Function.iterate_succ_apply' (step (5 ^ k)), hv.2]

private lemma K5_diff_invariant {k j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    ∀ v ∈ Tlevel 5 k j \ K5 k j, step (5 ^ k) v ∈ Tlevel 5 k j \ K5 k j := by
  intro v hv
  rw [Finset.mem_sdiff] at hv ⊢
  refine ⟨Tlevel_invariant (by norm_num) hj hjk v hv.1, ?_⟩
  intro hmem
  rw [K5, Finset.mem_filter] at hmem
  have hvS : v ∈ S (5 ^ k) := Tlevel_subset_S 5 k j hv.1
  have h1 : step (5 ^ k) ((step (5 ^ k))^[4 * 5 ^ (j - 1)] v) = step (5 ^ k) v := by
    rw [← Function.iterate_succ_apply' (step (5 ^ k)),
      Function.iterate_succ_apply (step (5 ^ k)), hmem.2]
  have hper := step_injOn (5 ^ k)
    (step_iter_mem_S (pow_pos (by norm_num) k) _ hvS) hvS h1
  exact hv.2 (Finset.mem_filter.mpr ⟨hv.1, hper⟩)

private lemma K5_card {k j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    (K5 k j).card = 4 * 5 ^ (2 * j - 2) := by
  obtain ⟨R, hR⟩ := M_pow_four_five_pow_eq j hj
  let d := 5 ^ (k - j)
  have hd_pos : 0 < d := pow_pos (by norm_num) _
  have hmul_eq : d * 5 ^ j = 5 ^ k := by
    dsimp [d]; rw [← pow_add, Nat.sub_add_cancel hjk]
  let P5j := (Finset.range (5 ^ (j - 1))) ×ˢ
    ((Finset.range (5 ^ j)).filter fun y => ¬ 5 ∣ y)
  have hP5j_card : P5j.card = 4 * 5 ^ (2 * j - 2) := by
    let mult5 := (Finset.range (5 ^ j)).filter fun y => 5 ∣ y
    have hmult_card : mult5.card = 5 ^ (j - 1) := by
      have heq : mult5 = (Finset.range (5 ^ (j - 1))).image (5 * ·) := by
        ext y
        simp only [mult5, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hy, ⟨t, rfl⟩⟩
          refine ⟨t, ?_, rfl⟩
          have h5j : 5 ^ j = 5 * 5 ^ (j - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hj]
          omega
        · rintro ⟨t, ht, rfl⟩
          have h5j : 5 ^ j = 5 * 5 ^ (j - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hj]
          exact ⟨by omega, dvd_mul_right 5 t⟩
      rw [heq, Finset.card_image_of_injOn (fun a _ b _ h => by omega), Finset.card_range]
    have hfilt : ((Finset.range (5 ^ j)).filter fun y => ¬ 5 ∣ y) = Finset.range (5 ^ j) \ mult5 := by
      ext y; simp [mult5, Finset.mem_sdiff, Finset.mem_filter]; tauto
    have hsub_m : mult5 ⊆ Finset.range (5 ^ j) := Finset.filter_subset _ _
    rw [Finset.card_product, Finset.card_range, hfilt, Finset.card_sdiff_of_subset hsub_m,
      Finset.card_range, hmult_card]
    have h5j : 5 ^ j = 5 * 5 ^ (j - 1) := by rw [← pow_succ', Nat.sub_add_cancel hj]
    have h2j : 2 * j - 2 = (j - 1) + (j - 1) := by omega
    rw [h5j]
    have h4sub : 5 * 5 ^ (j - 1) - 5 ^ (j - 1) = 4 * 5 ^ (j - 1) := by omega
    rw [h4sub, h2j, pow_add]
    ring
  have hK_mem : ∀ v ∈ Tlevel 5 k j, v ∈ K5 k j ↔
      5 ∣ (v.1 / d + 3 * (v.2 / d)) := by
    intro v hv
    have hv' := hv
    have hvS := Tlevel_subset_S 5 k j hv
    rw [Tlevel, Finset.mem_sdiff, Mset, Finset.mem_filter] at hv
    have hd1 : d ∣ v.1 := hv.1.2.1
    have hd2 : d ∣ v.2 := hv.1.2.2
    let w1 := v.1 / d
    let w2 := v.2 / d
    have hw1 : v.1 = d * w1 := (Nat.mul_div_cancel' hd1).symm
    have hw2 : v.2 = d * w2 := (Nat.mul_div_cancel' hd2).symm
    have hstep_mod := stepZ_iter_eq (n := 5 ^ k) (4 * 5 ^ (j - 1)) v
    have hmat := M_pow_mulVec_eq (n := 5 ^ k) (4 * 5 ^ (j - 1)) ![(v.1 : ZMod (5 ^ k)), (v.2 : ZMod (5 ^ k))]
    have hL_eq : (Mℤ ^ (4 * 5 ^ (j - 1))).map (Int.castRingHom (ZMod (5 ^ k))) =
        1 + ((5 : ZMod (5 ^ k)) ^ (j - 1)) • C5.map (Int.castRingHom (ZMod (5 ^ k))) +
        ((5 : ZMod (5 ^ k)) ^ j) • R.map (Int.castRingHom (ZMod (5 ^ k))) := by
      ext a b
      have hab := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ => (X a b : ZMod (5 ^ k))) hR
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at hab
      simpa [Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        Int.coe_castRingHom] using hab
    have hn_pos : 0 < 5 ^ k := pow_pos (by norm_num) k
    have hper_iff : (step (5 ^ k))^[4 * 5 ^ (j - 1)] v = v ↔
        (((Mℤ ^ (4 * 5 ^ (j - 1))).map (Int.castRingHom (ZMod (5 ^ k)))).mulVec
          ![(v.1 : ZMod (5 ^ k)), (v.2 : ZMod (5 ^ k))] =
          ![(v.1 : ZMod (5 ^ k)), (v.2 : ZMod (5 ^ k))]) := by
      rw [hmat, hstep_mod]
      constructor
      · intro h; rw [h]
      · intro h
        have hv1 := step_iter_mem_S hn_pos (4 * 5 ^ (j - 1)) hvS
        rw [mem_S_iff] at hvS hv1
        have hI1 := congrArg (fun p : Fin 2 → ZMod (5 ^ k) => (p 0).val) h
        have hI2 := congrArg (fun p : Fin 2 → ZMod (5 ^ k) => (p 1).val) h
        have : NeZero (5 ^ k) := ⟨hn_pos.ne'⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ZMod.val_natCast,
          Nat.mod_eq_of_lt hvS.1, Nat.mod_eq_of_lt hvS.2,
          Nat.mod_eq_of_lt hv1.1, Nat.mod_eq_of_lt hv1.2] at hI1 hI2
        exact Prod.ext hI1 hI2
    have h5j_kill : ((5 : ZMod (5 ^ k)) ^ j) * (v.1 : ZMod (5 ^ k)) = 0 ∧
        ((5 : ZMod (5 ^ k)) ^ j) * (v.2 : ZMod (5 ^ k)) = 0 := by
      have hzk : ((5 ^ k : ℕ) : ZMod (5 ^ k)) = 0 := ZMod.natCast_self _
      constructor
      · rw [hw1]; push_cast
        calc ((5 : ZMod (5 ^ k)) ^ j) * ((d : ZMod (5 ^ k)) * (w1 : ZMod (5 ^ k)))
            = ((d * 5 ^ j : ℕ) : ZMod (5 ^ k)) * (w1 : ZMod (5 ^ k)) := by push_cast; ring
          _ = 0 := by rw [hmul_eq, hzk, zero_mul]
      · rw [hw2]; push_cast
        calc ((5 : ZMod (5 ^ k)) ^ j) * ((d : ZMod (5 ^ k)) * (w2 : ZMod (5 ^ k)))
            = ((d * 5 ^ j : ℕ) : ZMod (5 ^ k)) * (w2 : ZMod (5 ^ k)) := by push_cast; ring
          _ = 0 := by rw [hmul_eq, hzk, zero_mul]
    rw [K5, Finset.mem_filter]
    refine ⟨fun h => ?_, fun h5 => ⟨hv', ?_⟩⟩
    · have hmv := hper_iff.mp h.2
      rw [hL_eq] at hmv
      have hc0 := congrArg (fun p : Fin 2 → ZMod (5 ^ k) => p 0) hmv
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.map_apply, C5, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, Int.coe_castRingHom] at hc0
      norm_num at hc0
      have hr0 : ((5 : ZMod (5 ^ k)) ^ (j - 1)) * ((v.1 : ZMod (5 ^ k)) +
          3 * (v.2 : ZMod (5 ^ k))) = 0 := by
        have hzR : ((5 : ZMod (5 ^ k)) ^ j) * ((R 0 0 : ℤ) * (v.1 : ZMod (5 ^ k)) +
            (R 0 1 : ℤ) * (v.2 : ZMod (5 ^ k))) = 0 := by
          calc ((5 : ZMod (5 ^ k)) ^ j) * ((R 0 0 : ℤ) * (v.1 : ZMod (5 ^ k)) +
              (R 0 1 : ℤ) * (v.2 : ZMod (5 ^ k)))
              = (R 0 0 : ℤ) * (((5 : ZMod (5 ^ k)) ^ j) * (v.1 : ZMod (5 ^ k))) +
                (R 0 1 : ℤ) * (((5 : ZMod (5 ^ k)) ^ j) * (v.2 : ZMod (5 ^ k))) := by ring
            _ = 0 := by rw [h5j_kill.1, h5j_kill.2]; ring
        have hc0' : (v.1 : ZMod (5 ^ k)) +
            ((5 : ZMod (5 ^ k)) ^ (j - 1)) * ((v.1 : ZMod (5 ^ k)) + 3 * (v.2 : ZMod (5 ^ k))) +
            ((5 : ZMod (5 ^ k)) ^ j) * ((R 0 0 : ℤ) * (v.1 : ZMod (5 ^ k)) +
              (R 0 1 : ℤ) * (v.2 : ZMod (5 ^ k))) = (v.1 : ZMod (5 ^ k)) := by
          linear_combination hc0
        rw [hzR, add_zero] at hc0'
        linear_combination hc0'
      rw [hw1, hw2] at hr0
      have hcast_eq : (((5 ^ (j - 1) * d * (w1 + 3 * w2) : ℕ) : ZMod (5 ^ k))) = 0 := by
        push_cast at hr0 ⊢
        linear_combination hr0
      have hdvd_k : 5 ^ k ∣ 5 ^ (j - 1) * d * (w1 + 3 * w2) :=
        (ZMod.natCast_eq_zero_iff _ (5 ^ k)).mp hcast_eq
      have hk_eq : 5 ^ k = 5 ^ (j - 1) * d * 5 := by
        have h5j' : 5 ^ j = 5 ^ (j - 1) * 5 := by rw [← pow_succ, Nat.sub_add_cancel hj]
        calc 5 ^ k = d * 5 ^ j := hmul_eq.symm
          _ = d * (5 ^ (j - 1) * 5) := by rw [h5j']
          _ = 5 ^ (j - 1) * d * 5 := by ring
      rw [hk_eq] at hdvd_k
      exact (Nat.mul_dvd_mul_iff_left (by positivity)).mp hdvd_k
    · apply hper_iff.mpr
      rw [hL_eq]
      rcases h5 with ⟨t, ht⟩
      have hdvd2 : 5 ∣ 3 * w1 + 4 * w2 := by
        have : 3 * w1 + 4 * w2 + 5 * w2 = 3 * (w1 + 3 * w2) := by ring
        rw [ht] at this
        exact ⟨3 * t - w2, by omega⟩
      rcases hdvd2 with ⟨t2, ht2⟩
      have hC0 : ((5 : ZMod (5 ^ k)) ^ (j - 1)) *
          ((v.1 : ZMod (5 ^ k)) + 3 * (v.2 : ZMod (5 ^ k))) = 0 := by
        rw [hw1, hw2]
        have hzk : ((5 ^ k : ℕ) : ZMod (5 ^ k)) = 0 := ZMod.natCast_self _
        have heq_nat : 5 ^ (j - 1) * d * (w1 + 3 * w2) = 5 ^ k * t := by
          rw [ht, show 5 ^ (j - 1) * d * (5 * t) = (d * (5 ^ (j - 1) * 5)) * t by ring,
            ← pow_succ, Nat.sub_add_cancel hj, hmul_eq]
        have hzc := congrArg (Nat.cast : ℕ → ZMod (5 ^ k)) heq_nat
        push_cast at hzc hzk
        rw [hzk, zero_mul] at hzc
        push_cast
        linear_combination hzc
      have hC1 : ((5 : ZMod (5 ^ k)) ^ (j - 1)) *
          ((3 : ZMod (5 ^ k)) * (v.1 : ZMod (5 ^ k)) + 4 * (v.2 : ZMod (5 ^ k))) = 0 := by
        rw [hw1, hw2]
        have hzk : ((5 ^ k : ℕ) : ZMod (5 ^ k)) = 0 := ZMod.natCast_self _
        have heq_nat : 5 ^ (j - 1) * d * (3 * w1 + 4 * w2) = 5 ^ k * t2 := by
          rw [ht2, show 5 ^ (j - 1) * d * (5 * t2) = (d * (5 ^ (j - 1) * 5)) * t2 by ring,
            ← pow_succ, Nat.sub_add_cancel hj, hmul_eq]
        have hzc := congrArg (Nat.cast : ℕ → ZMod (5 ^ k)) heq_nat
        push_cast at hzc hzk
        rw [hzk, zero_mul] at hzc
        push_cast
        linear_combination hzc
      have hR0 : ((5 : ZMod (5 ^ k)) ^ j) * ((R 0 0 : ℤ) * (v.1 : ZMod (5 ^ k)) +
          (R 0 1 : ℤ) * (v.2 : ZMod (5 ^ k))) = 0 := by
        calc _ = (R 0 0 : ℤ) * (((5 : ZMod (5 ^ k)) ^ j) * (v.1 : ZMod (5 ^ k))) +
            (R 0 1 : ℤ) * (((5 : ZMod (5 ^ k)) ^ j) * (v.2 : ZMod (5 ^ k))) := by ring
          _ = 0 := by rw [h5j_kill.1, h5j_kill.2]; ring
      have hR1 : ((5 : ZMod (5 ^ k)) ^ j) * ((R 1 0 : ℤ) * (v.1 : ZMod (5 ^ k)) +
          (R 1 1 : ℤ) * (v.2 : ZMod (5 ^ k))) = 0 := by
        calc _ = (R 1 0 : ℤ) * (((5 : ZMod (5 ^ k)) ^ j) * (v.1 : ZMod (5 ^ k))) +
            (R 1 1 : ℤ) * (((5 : ZMod (5 ^ k)) ^ j) * (v.2 : ZMod (5 ^ k))) := by ring
          _ = 0 := by rw [h5j_kill.1, h5j_kill.2]; ring
      ext a
      fin_cases a
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply,
          Matrix.smul_apply, Matrix.map_apply, C5, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, smul_eq_mul, Int.coe_castRingHom]
        norm_num
        linear_combination hC0 + hR0
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply,
          Matrix.smul_apply, Matrix.map_apply, C5, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, smul_eq_mul, Int.coe_castRingHom]
        norm_num
        linear_combination hC1 + hR1
  have hbij : (K5 k j).card = P5j.card := by
    refine Finset.card_bij (fun v _ => ((v.1 / d) / 5, v.2 / d))
      (fun v hv => ?_) (fun v hv w hw heq => ?_) (fun q hq => ?_)
    · have hvT : v ∈ Tlevel 5 k j := (Finset.mem_filter.mp hv).1
      have h5 := (hK_mem v hvT).mp hv
      rw [Tlevel, Finset.mem_sdiff, Mset, Finset.mem_filter, mem_S_iff] at hvT
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_range]
      have hw1_lt : v.1 / d < 5 ^ j := Nat.div_lt_of_lt_mul (by rw [hmul_eq]; exact hvT.1.1.1)
      have hw2_lt : v.2 / d < 5 ^ j := Nat.div_lt_of_lt_mul (by rw [hmul_eq]; exact hvT.1.1.2)
      have h5j : 5 ^ j = 5 * 5 ^ (j - 1) := by rw [← pow_succ', Nat.sub_add_cancel hj]
      refine ⟨Nat.div_lt_of_lt_mul (by rw [← h5j]; exact hw1_lt), hw2_lt, ?_⟩
      intro hd2
      have hd1 : 5 ∣ v.1 / d := (Nat.dvd_add_left (dvd_mul_of_dvd_right hd2 3)).mp h5
      have hm1 : 5 ^ (k - j + 1) ∣ v.1 := by
        rw [pow_succ, ← Nat.mul_div_cancel' hvT.1.2.1]
        exact mul_dvd_mul_left d hd1
      have hm2 : 5 ^ (k - j + 1) ∣ v.2 := by
        rw [pow_succ, ← Nat.mul_div_cancel' hvT.1.2.2]
        exact mul_dvd_mul_left d hd2
      exact hvT.2 (Finset.mem_filter.mpr ⟨mem_S_iff.mpr hvT.1.1, hm1, hm2⟩)
    · have hvT : v ∈ Tlevel 5 k j := (Finset.mem_filter.mp hv).1
      have hwT : w ∈ Tlevel 5 k j := (Finset.mem_filter.mp hw).1
      have hv5 := (hK_mem v hvT).mp hv
      have hw5 := (hK_mem w hwT).mp hw
      rw [Tlevel, Finset.mem_sdiff, Mset, Finset.mem_filter] at hvT hwT
      have hq1 := congrArg Prod.fst heq
      have hq2 := congrArg Prod.snd heq
      have hy_eq : v.2 / d = w.2 / d := hq2
      have hmod_eq : (v.1 / d) % 5 = (w.1 / d) % 5 := by
        rcases hv5 with ⟨a, ha⟩
        rcases hw5 with ⟨b, hb⟩
        omega
      have hx_eq : v.1 / d = w.1 / d := by
        have := Nat.div_add_mod (v.1 / d) 5
        have := Nat.div_add_mod (w.1 / d) 5
        omega
      ext
      · rw [← Nat.mul_div_cancel' hvT.1.2.1, ← Nat.mul_div_cancel' hwT.1.2.1, hx_eq]
      · rw [← Nat.mul_div_cancel' hvT.1.2.2, ← Nat.mul_div_cancel' hwT.1.2.2, hy_eq]
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_range] at hq
      rcases hq with ⟨ht_lt, hy_lt, hy_nd⟩
      let w1 := 5 * q.1 + (2 * q.2) % 5
      have h5j : 5 ^ j = 5 * 5 ^ (j - 1) := by rw [← pow_succ', Nat.sub_add_cancel hj]
      have hw1_lt : w1 < 5 ^ j := by
        have : (2 * q.2) % 5 < 5 := Nat.mod_lt _ (by norm_num)
        omega
      let v := (d * w1, d * q.2)
      have hvT : v ∈ Tlevel 5 k j := by
        rw [Tlevel, Finset.mem_sdiff, Mset, Finset.mem_filter, mem_S_iff]
        refine ⟨⟨⟨by rw [← hmul_eq]; exact Nat.mul_lt_mul_of_pos_left hw1_lt hd_pos,
          by rw [← hmul_eq]; exact Nat.mul_lt_mul_of_pos_left hy_lt hd_pos⟩,
          dvd_mul_right d w1, dvd_mul_right d q.2⟩, ?_⟩
        intro hmem
        rw [Mset, Finset.mem_filter] at hmem
        have hd_y : d * 5 ∣ d * q.2 := by rw [← pow_succ]; exact hmem.2.2
        exact hy_nd ((Nat.mul_dvd_mul_iff_left hd_pos).mp hd_y)
      have hv5 : 5 ∣ v.1 / d + 3 * (v.2 / d) := by
        change 5 ∣ (d * w1) / d + 3 * ((d * q.2) / d)
        rw [Nat.mul_div_right _ hd_pos, Nat.mul_div_right _ hd_pos]
        have hmod : (w1 + 3 * q.2) % 5 = 0 := by
          dsimp [w1]
          omega
        exact Nat.dvd_of_mod_eq_zero hmod
      refine ⟨v, (hK_mem v hvT).mpr hv5, ?_⟩
      ext
      · change ((d * w1) / d) / 5 = q.1
        rw [Nat.mul_div_right _ hd_pos]
        have : (2 * q.2) % 5 < 5 := Nat.mod_lt _ (by norm_num)
        omega
      · exact Nat.mul_div_right q.2 hd_pos
  rw [hbij, hP5j_card]

private lemma five_no_odd_period {v : ℕ × ℕ} (hv : v ∈ S 5) (hv0 : v ≠ (0, 0))
    {L : ℕ} (hL : 0 < L) (hodd : Odd L) : (step 5)^[L] v ≠ v := by
  intro hper
  have hdvd : (5 : ℤ) ∣ invar ((step 5)^[L] v) - (-1 : ℤ) ^ L * invar v :=
    invar_step_iter (by norm_num) v L
  rw [hper, hodd.neg_one_pow] at hdvd
  have h2 : (5 : ℤ) ∣ 2 * invar v := by convert hdvd using 1; ring
  have h5inv : (5 : ℤ) ∣ invar v := by
    have : invar v = 3 * (2 * invar v) - 5 * invar v := by ring
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right h2 3) (dvd_mul_right 5 _)
  rw [mem_S_iff] at hv
  rcases hv with ⟨h1, h2'⟩
  have h1z : v.1 < 5 := h1
  have h2z : v.2 < 5 := h2'
  have hv_cases : v = (1, 3) ∨ v = (2, 1) ∨ v = (3, 4) ∨ v = (4, 2) := by
    rcases v with ⟨v1, v2⟩
    dsimp at h1z h2z
    interval_cases v1 <;> interval_cases v2 <;> simp_all [invar] <;> norm_num at *
  have hmod4 : L % 4 = 1 ∨ L % 4 = 3 := by
    obtain ⟨t, rfl⟩ := hodd
    omega
  rcases hv_cases with rfl | rfl | rfl | rfl
  · have h4 : (step 5)^[4] (1, 3) = (1, 3) := by decide
    have hmod := step_iter_mod (1, 3) h4 L
    rw [hmod] at hper
    rcases hmod4 with hm | hm <;> rw [hm] at hper <;> revert hper <;> decide
  · have h4 : (step 5)^[4] (2, 1) = (2, 1) := by decide
    have hmod := step_iter_mod (2, 1) h4 L
    rw [hmod] at hper
    rcases hmod4 with hm | hm <;> rw [hm] at hper <;> revert hper <;> decide
  · have h4 : (step 5)^[4] (3, 4) = (3, 4) := by decide
    have hmod := step_iter_mod (3, 4) h4 L
    rw [hmod] at hper
    rcases hmod4 with hm | hm <;> rw [hm] at hper <;> revert hper <;> decide
  · have h4 : (step 5)^[4] (4, 2) = (4, 2) := by decide
    have hmod := step_iter_mod (4, 2) h4 L
    rw [hmod] at hper
    rcases hmod4 with hm | hm <;> rw [hm] at hper <;> revert hper <;> decide

private lemma a_five_pow {k : ℕ} (hk : 1 ≤ k) :
    5 ^ k + 1 ≤ 2 * a (5 ^ k) ∧
      ∀ C ∈ (S (5 ^ k)).image (orbit (5 ^ k)), C ≠ {(0, 0)} → Even C.card := by
  have hpos : 0 < 5 ^ k := pow_pos (by norm_num) k
  have hcnt := count_from_levels hpos (fun j => Tlevel 5 k j) (fun j => 2 * 5 ^ (j - 1))
    (fun j _ => Tlevel_subset_S 5 k j)
    (fun j hj => Tlevel_invariant (by norm_num) (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
    (fun j₁ hj₁ j₂ hj₂ hlt => Tlevel_disjoint hlt (Finset.mem_Icc.mp hj₂).2)
    (fun j hj => Tlevel_disjoint_zero (by norm_num) (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
    (fun j hj => by
      have hj1 := (Finset.mem_Icc.mp hj).1
      have hjk := (Finset.mem_Icc.mp hj).2
      have hK_sub : K5 k j ⊆ Tlevel 5 k j := Finset.filter_subset _ _
      have hK_disj : Disjoint (K5 k j) (Tlevel 5 k j \ K5 k j) := disjoint_sdiff_self_right
      have horb_disj : Disjoint ((K5 k j).image (orbit (5 ^ k)))
          ((Tlevel 5 k j \ K5 k j).image (orbit (5 ^ k))) :=
        orbit_image_disjoint hpos hK_disj (K5_invariant hj1 hjk)
      have hunion_sub : (K5 k j).image (orbit (5 ^ k)) ∪
          (Tlevel 5 k j \ K5 k j).image (orbit (5 ^ k)) ⊆
          (Tlevel 5 k j).image (orbit (5 ^ k)) :=
        Finset.union_subset (Finset.image_subset_image hK_sub)
          (Finset.image_subset_image Finset.sdiff_subset)
      have hc1 : 5 ^ (j - 1) ≤ ((K5 k j).image (orbit (5 ^ k))).card := by
        have hb : ∀ v ∈ K5 k j, (orbit (5 ^ k) v).card ≤ 4 * 5 ^ (j - 1) := by
          intro v hv
          rw [K5, Finset.mem_filter] at hv
          exact orbit_card_le_of_period (by positivity) hv.2
        have horb := orbit_count_lower hpos hb
        rw [K5_card hj1 hjk] at horb
        have h4eq : 4 * 5 ^ (2 * j - 2) = (4 * 5 ^ (j - 1)) * 5 ^ (j - 1) := by
          have h2j : 2 * j - 2 = (j - 1) + (j - 1) := by omega
          rw [h2j, pow_add]; ring
        rw [h4eq] at horb
        exact Nat.le_of_mul_le_mul_left horb (by positivity)
      have hc2 : 5 ^ (j - 1) ≤ ((Tlevel 5 k j \ K5 k j).image (orbit (5 ^ k))).card := by
        have hb : ∀ v ∈ Tlevel 5 k j \ K5 k j, (orbit (5 ^ k) v).card ≤ 20 * 5 ^ (j - 1) := by
          intro v hv
          have hvT := (Finset.mem_sdiff.mp hv).1
          have hvS := Tlevel_subset_S 5 k j hvT
          have hvM := (Finset.mem_sdiff.mp hvT).1
          rw [Mset, Finset.mem_filter] at hvM
          have hper := step_iter_eq_of_matrix_dvd hpos
            (show 5 ^ k = 5 ^ j * 5 ^ (k - j) by rw [← pow_add, Nat.add_sub_cancel' hjk])
            hvS hvM.2.1 hvM.2.2 (M_pow_twenty_five_pow_mod hj1)
          exact orbit_card_le_of_period (mul_pos (by omega) (pow_pos (by omega) _)) hper
        have horb := orbit_count_lower hpos hb
        rw [Finset.card_sdiff_of_subset hK_sub, Tlevel_card (by norm_num) hj1 hjk, K5_card hj1 hjk] at horb
        have h20eq : (5 ^ j) ^ 2 - (5 ^ (j - 1)) ^ 2 - 4 * 5 ^ (2 * j - 2) =
            (20 * 5 ^ (j - 1)) * 5 ^ (j - 1) := by
          have h5j : 5 ^ j = 5 * 5 ^ (j - 1) := by rw [← pow_succ', Nat.sub_add_cancel hj1]
          have h2j : 2 * j - 2 = (j - 1) + (j - 1) := by omega
          rw [h5j, h2j, pow_add]
          ring_nf
          omega
        rw [h20eq] at horb
        exact Nat.le_of_mul_le_mul_left horb (by positivity)
      calc 2 * 5 ^ (j - 1) = 5 ^ (j - 1) + 5 ^ (j - 1) := by ring
        _ ≤ ((K5 k j).image (orbit (5 ^ k))).card +
            ((Tlevel 5 k j \ K5 k j).image (orbit (5 ^ k))).card := Nat.add_le_add hc1 hc2
        _ = ((K5 k j).image (orbit (5 ^ k)) ∪
            (Tlevel 5 k j \ K5 k j).image (orbit (5 ^ k))).card :=
          (Finset.card_union_of_disjoint horb_disj).symm
        _ ≤ ((Tlevel 5 k j).image (orbit (5 ^ k))).card := Finset.card_le_card hunion_sub)
  have hsum : 2 * (1 + ∑ j ∈ Finset.Icc 1 k, 2 * 5 ^ (j - 1)) = 5 ^ k + 1 := by
    clear hcnt hpos
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel, pow_succ]
      linarith
  refine ⟨by omega, ?_⟩
  intro C hC hC0
  rcases Finset.mem_image.mp hC with ⟨v, hvS, rfl⟩
  have hv0 : v ≠ (0, 0) := by
    rintro rfl
    exact hC0 (zero_orbit_eq hpos)
  refine orbit_card_even_of_no_odd_period hpos hvS ?_
  intro L hL hodd hper
  have hvS' := hvS
  rw [mem_S_iff] at hvS'
  have hex : ∃ m : ℕ, m < k ∧ (5 ^ m ∣ v.1 ∧ 5 ^ m ∣ v.2) ∧
      ¬ (5 ^ (m + 1) ∣ v.1 ∧ 5 ^ (m + 1) ∣ v.2) := by
    let P : ℕ → Prop := fun m => 5 ^ m ∣ v.1 ∧ 5 ^ m ∣ v.2
    have h0 : P 0 := ⟨one_dvd _, one_dvd _⟩
    have hnot_k : ¬ P k := by
      rintro ⟨h1, h2⟩
      have h10 : v.1 = 0 := Nat.eq_zero_of_dvd_of_lt h1 hvS'.1
      have h20 : v.2 = 0 := Nat.eq_zero_of_dvd_of_lt h2 hvS'.2
      exact hv0 (Prod.ext h10 h20)
    have hmax := Nat.find_spec (⟨k, hnot_k⟩ : ∃ m, ¬ P m)
    have hm1 : 0 < Nat.find (⟨k, hnot_k⟩ : ∃ m, ¬ P m) := by
      by_contra h0'
      have heq0 : Nat.find (⟨k, hnot_k⟩ : ∃ m, ¬ P m) = 0 := by omega
      rw [heq0] at hmax
      exact hmax h0
    let m := Nat.find (⟨k, hnot_k⟩ : ∃ m, ¬ P m) - 1
    have hmk : m < k := by
      have := Nat.find_min' (⟨k, hnot_k⟩ : ∃ m, ¬ P m) hnot_k
      omega
    have hmP : P m := by
      have hlt : m < Nat.find (⟨k, hnot_k⟩ : ∃ m, ¬ P m) := by omega
      by_contra hnp
      exact absurd hnp (not_not.mpr (by simpa [P] using Nat.find_min _ hlt))
    have hm1P : ¬ P (m + 1) := by
      rw [show m + 1 = Nat.find (⟨k, hnot_k⟩ : ∃ m, ¬ P m) by omega]
      exact hmax
    exact ⟨m, hmk, hmP, hm1P⟩
  rcases hex with ⟨m, hmk, ⟨hd1, hd2⟩, hnd⟩
  let w : ℕ × ℕ := ((v.1 / 5 ^ m) % 5, (v.2 / 5 ^ m) % 5)
  have hwS : w ∈ S 5 := mem_S_iff.mpr ⟨Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num)⟩
  have hw0 : w ≠ (0, 0) := by
    intro hwz
    apply hnd
    have hw1 : (v.1 / 5 ^ m) % 5 = 0 := congrArg Prod.fst hwz
    have hw2 : (v.2 / 5 ^ m) % 5 = 0 := congrArg Prod.snd hwz
    have h5d1 : 5 ∣ v.1 / 5 ^ m := Nat.dvd_of_mod_eq_zero hw1
    have h5d2 : 5 ∣ v.2 / 5 ^ m := Nat.dvd_of_mod_eq_zero hw2
    refine ⟨?_, ?_⟩
    · rw [pow_succ, ← Nat.mul_div_cancel' hd1]; exact mul_dvd_mul_left _ h5d1
    · rw [pow_succ, ← Nat.mul_div_cancel' hd2]; exact mul_dvd_mul_left _ h5d2
  have hproj : ∀ r : ℕ, (step 5)^[r] w =
      ((((step (5 ^ k))^[r] v).1 / 5 ^ m) % 5, (((step (5 ^ k))^[r] v).2 / 5 ^ m) % 5) := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      have huM : (step (5 ^ k))^[r] v ∈ Mset 5 k (5 ^ m) := by
        have hm_dvd : 5 ^ m ∣ 5 ^ k := pow_dvd_pow 5 hmk.le
        have hvM : v ∈ Mset 5 k (5 ^ m) := Finset.mem_filter.mpr ⟨hvS, hd1, hd2⟩
        have hstep_inv : ∀ x ∈ Mset 5 k (5 ^ m), step (5 ^ k) x ∈ Mset 5 k (5 ^ m) :=
          fun x hx => Mset_invariant (by norm_num) hm_dvd hx
        clear ih
        induction r with
        | zero => exact hvM
        | succ r ihr => rw [Function.iterate_succ_apply']; exact hstep_inv _ ihr
      let u := (step (5 ^ k))^[r] v
      change u ∈ Mset 5 k (5 ^ m) at huM
      rw [Mset, Finset.mem_filter] at huM
      have hud1 : 5 ^ m ∣ u.1 := huM.2.1
      have hud2 : 5 ^ m ∣ u.2 := huM.2.2
      have h5m_pos : 0 < 5 ^ m := pow_pos (by norm_num) m
      have hmod_div : (((u.1 + u.2) % 5 ^ k) / 5 ^ m) % 5 =
          ((u.1 / 5 ^ m) % 5 + (u.2 / 5 ^ m) % 5) % 5 := by
        have h1 : 5 ^ m * 5 ∣ 5 ^ k := by
          rw [← pow_succ]; exact pow_dvd_pow 5 (by omega)
        have hsum_dvd : 5 ^ m ∣ u.1 + u.2 := dvd_add hud1 hud2
        have hmod_eq : (u.1 + u.2) % 5 ^ k % (5 ^ m * 5) = (u.1 + u.2) % (5 ^ m * 5) :=
          Nat.mod_mod_of_dvd _ h1
        have hdiv_eq : ((u.1 + u.2) % 5 ^ k) / 5 ^ m % 5 = ((u.1 + u.2) / 5 ^ m) % 5 := by
          have := congrArg (· / 5 ^ m) hmod_eq
          have hL : ((u.1 + u.2) % 5 ^ k % (5 ^ m * 5)) / 5 ^ m =
              ((u.1 + u.2) % 5 ^ k) / 5 ^ m % 5 := by
            rw [Nat.mod_mul_right_div_self]
          have hR : ((u.1 + u.2) % (5 ^ m * 5)) / 5 ^ m = ((u.1 + u.2) / 5 ^ m) % 5 := by
            rw [Nat.mod_mul_right_div_self]
          linarith
        rw [hdiv_eq]
        have hadd_div : (u.1 + u.2) / 5 ^ m = u.1 / 5 ^ m + u.2 / 5 ^ m := by
          rcases hud1 with ⟨a, ha⟩; rcases hud2 with ⟨b, hb⟩
          rw [ha, hb, ← mul_add, Nat.mul_div_right _ h5m_pos,
            Nat.mul_div_right _ h5m_pos, Nat.mul_div_right _ h5m_pos]
        rw [hadd_div, Nat.add_mod]
      ext
      · rfl
      · exact hmod_div.symm
  have hw_per : (step 5)^[L] w = w := by
    rw [hproj L, hper]
  exact five_no_odd_period hwS hw0 hL hodd hw_per

/-! ## Odd primes `p ≠ 5` -/

private lemma Bℤ_sq : (2 • Mℤ - 1) ^ 2 = (5 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  decide

private lemma zmod5_nsq2 : ∀ x : ZMod 5, ((2 : ℕ) : ZMod 5) ≠ x * x := by decide
private lemma zmod5_nsq3 : ∀ x : ZMod 5, ((3 : ℕ) : ZMod 5) ≠ x * x := by decide
private lemma zmod5_sq4 : ((4 : ℕ) : ZMod 5) = 2 * 2 := by decide

private lemma odd_prime_qr_five {p : ℕ} [Fact p.Prime] [Fact (Nat.Prime 5)]
    (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    legendreSym p (5 : ℤ) = legendreSym 5 (p : ℤ) := by
  have hp : p.Prime := Fact.out
  have hqr := legendreSym.quadratic_reciprocity (p := p) (q := 5) hp2 (by norm_num) (by omega)
  have heven : (-1 : ℤ) ^ (p / 2 * (5 / 2)) = 1 := by
    have : p / 2 * (5 / 2) = 2 * (p / 2) := by ring
    rw [this, pow_mul]
    norm_num
  rw [heven] at hqr
  have hmod5 : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by
    have hz : p % 5 ≠ 0 := by
      intro h
      have hd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h
      rcases hp.eq_one_or_self_of_dvd 5 hd with h1 | h5 <;> omega
    omega
  have hsq : legendreSym 5 (p : ℤ) * legendreSym 5 (p : ℤ) = 1 := by
    have hval : legendreSym 5 (p : ℤ) = 1 ∨ legendreSym 5 (p : ℤ) = -1 := by
      have hcast : ((p : ℤ) : ZMod 5) = ((p % 5 : ℕ) : ZMod 5) := by
        rw [Int.cast_natCast, ZMod.natCast_mod]
      have hnz : ((p : ℤ) : ZMod 5) ≠ 0 := by
        intro h0
        have hd : 5 ∣ p := (ZMod.natCast_eq_zero_iff p 5).mp (by simpa using h0)
        rcases hp.eq_one_or_self_of_dvd 5 hd with h1 | h5 <;> omega
      rcases hmod5 with h | h | h | h
      · left
        rw [legendreSym.eq_one_iff 5 hnz, hcast, h]
        exact ⟨1, by norm_num⟩
      · right
        rw [legendreSym.eq_neg_one_iff 5, hcast, h]
        rintro ⟨x, hx⟩
        exact zmod5_nsq2 x hx
      · right
        rw [legendreSym.eq_neg_one_iff 5, hcast, h]
        rintro ⟨x, hx⟩
        exact zmod5_nsq3 x hx
      · left
        rw [legendreSym.eq_one_iff 5 hnz, hcast, h]
        exact ⟨2, zmod5_sq4⟩
    rcases hval with h | h <;> simp [h]
  calc legendreSym p (5 : ℤ) = legendreSym p (5 : ℤ) * (legendreSym 5 (p : ℤ) * legendreSym 5 (p : ℤ)) := by
        rw [hsq, mul_one]
    _ = (legendreSym 5 (p : ℤ) * legendreSym p (5 : ℤ)) * legendreSym 5 (p : ℤ) := by ring
    _ = 1 * legendreSym 5 (p : ℤ) := by simpa using congrArg (· * legendreSym 5 (p : ℤ)) hqr
    _ = legendreSym 5 (p : ℤ) := one_mul _

private lemma M_pow_split_mod_p {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hpm : p % 5 = 1 ∨ p % 5 = 4) :
    ∀ i j : Fin 2, (p : ℤ) ∣ (Mℤ ^ (p - 1) - 1) i j := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5_qr : legendreSym p 5 = 1 := by
    rw [odd_prime_qr_five hp2 hp5, legendreSym.eq_one_iff]
    · have hsq5 : IsSquare ((p : ℕ) : ZMod 5) := by
        rw [← ZMod.natCast_mod p 5]
        rcases hpm with h | h <;> rw [h]
        · exact ⟨1, by decide⟩
        · exact ⟨2, by decide⟩
      simpa using hsq5
    · intro hz
      have hd : 5 ∣ p := (ZMod.natCast_eq_zero_iff p 5).mp (by simpa using hz)
      rcases hp.eq_one_or_self_of_dvd 5 hd with h | h <;> omega
  have hsq : IsSquare (5 : ZMod p) := by
    have hnz5 : ((5 : ℤ) : ZMod p) ≠ 0 := by
      intro hz
      have hd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using hz)
      rcases (by decide : Nat.Prime 5).eq_one_or_self_of_dvd p hd with h1 | h5
      · exact hp.ne_one h1
      · exact hp5 h5
    have := (legendreSym.eq_one_iff p hnz5).mp h5_qr
    simpa using this
  rcases hsq with ⟨s, hs⟩
  have hs_sq : s ^ 2 = 5 := by rw [sq, ← hs]
  let Mp : Matrix (Fin 2) (Fin 2) (ZMod p) := Mℤ.map (Int.castRingHom (ZMod p))
  let B : Matrix (Fin 2) (Fin 2) (ZMod p) := (2 : ZMod p) • Mp - 1
  have hB2 : B ^ 2 = (s ^ 2) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    rw [hs_sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Mp, Mℤ, sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    rcases Nat.prime_two.eq_one_or_self_of_dvd p hd with h1 | h2
    · exact hp.ne_one h1
    · exact hp2 h2
  have hsne : s ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hs_sq
    have hd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp hs_sq.symm
    rcases (by decide : Nat.Prime 5).eq_one_or_self_of_dvd p hd with h1 | h5
    · exact hp.ne_one h1
    · exact hp5 h5
  have h2sne : (2 * s : ZMod p) ≠ 0 := mul_ne_zero h2ne hsne
  let c := (2 * s)⁻¹
  let P1 : Matrix (Fin 2) (Fin 2) (ZMod p) := c • (s • 1 + B)
  let P2 : Matrix (Fin 2) (Fin 2) (ZMod p) := c • (s • 1 - B)
  have hc2s : c * (2 * s) = 1 := inv_mul_cancel₀ h2sne
  have hPsum : P1 + P2 = 1 := by
    dsimp [P1, P2]
    calc c • (s • 1 + B) + c • (s • 1 - B)
        = (c * (2 * s)) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
          ext i j; simp; ring
      _ = 1 := by rw [hc2s, one_smul]
  have hP12 : P1 * P2 = 0 := by
    dsimp [P1, P2]
    rw [smul_mul_smul]
    suffices h0 : (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + B) * (s • 1 - B) = 0 by
      rw [h0, smul_zero]
    ext i j
    have hb := congrArg (fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X i j) hB2
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.one_apply, Fin.sum_univ_two, sq] at hb ⊢ <;>
      ((try linear_combination hb); (try linear_combination -hb))
  have hP21 : P2 * P1 = 0 := by
    dsimp [P1, P2]
    rw [smul_mul_smul]
    suffices h0 : (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) - B) * (s • 1 + B) = 0 by
      rw [h0, smul_zero]
    ext i j
    have hb := congrArg (fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X i j) hB2
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.one_apply, Fin.sum_univ_two, sq] at hb ⊢ <;>
      ((try linear_combination hb); (try linear_combination -hb))
  have hP1sq : P1 * P1 = P1 := by
    calc P1 * P1 = P1 * (P1 + P2) := by rw [mul_add, hP12, add_zero]
      _ = P1 := by rw [hPsum, mul_one]
  have hP2sq : P2 * P2 = P2 := by
    calc P2 * P2 = P2 * (P1 + P2) := by rw [mul_add, hP21, zero_add]
      _ = P2 := by rw [hPsum, mul_one]
  let l1 : ZMod p := (1 + s) * (2 : ZMod p)⁻¹
  let l2 : ZMod p := (1 - s) * (2 : ZMod p)⁻¹
  have hM_decomp : Mp = l1 • P1 + l2 • P2 := by
    have hMp_eq : Mp = (2 : ZMod p)⁻¹ • (1 + B) := by
      have h1B0 : 1 + B = (2 : ZMod p) • Mp := by dsimp [B]; abel
      rw [h1B0, smul_smul, inv_mul_cancel₀ h2ne, one_smul]
    have h1B : 1 + B = (1 + s) • P1 + (1 - s) • P2 := by
      have h1 : P1 + P2 = 1 := hPsum
      have hB : s • P1 - s • P2 = B := by
        dsimp [P1, P2]
        calc s • (c • (s • 1 + B)) - s • (c • (s • 1 - B))
            = (c * (2 * s)) • B := by ext i j; simp; ring
          _ = B := by rw [hc2s, one_smul]
      calc 1 + B = (P1 + P2) + (s • P1 - s • P2) := by rw [h1, hB]
        _ = (1 + s) • P1 + (1 - s) • P2 := by ext i j; simp; ring
    rw [hMp_eq, h1B]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, l1, l2]
    ring
  have hpow_m : ∀ m : ℕ, 1 ≤ m → Mp ^ m = (l1 ^ m) • P1 + (l2 ^ m) • P2 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simpa using hM_decomp
    | succ m _ ih =>
      rw [pow_succ, ih, hM_decomp, add_mul, mul_add, mul_add]
      have a1 : (l1 ^ m • P1) * (l1 • P1) = (l1 ^ (m + 1)) • P1 := by
        rw [smul_mul_smul, hP1sq, pow_succ]
      have a2 : (l1 ^ m • P1) * (l2 • P2) = 0 := by rw [smul_mul_smul, hP12, smul_zero]
      have a3 : (l2 ^ m • P2) * (l1 • P1) = 0 := by rw [smul_mul_smul, hP21, smul_zero]
      have a4 : (l2 ^ m • P2) * (l2 • P2) = (l2 ^ (m + 1)) • P2 := by
        rw [smul_mul_smul, hP2sq, pow_succ]
      rw [a1, a2, a3, a4, add_zero, zero_add]
  have hl1_ne : l1 ≠ 0 := by
    intro h0
    have hprod : l1 * l2 = -1 := by
      dsimp [l1, l2]
      calc (1 + s) * (2 : ZMod p)⁻¹ * ((1 - s) * (2 : ZMod p)⁻¹)
          = (1 - s ^ 2) * ((2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹) := by ring
        _ = (1 - s ^ 2) * ((2 : ZMod p) * 2)⁻¹ := by rw [mul_inv]
        _ = -(((2 : ZMod p) * 2) * ((2 : ZMod p) * 2)⁻¹) := by rw [hs_sq]; ring
        _ = -1 := by rw [mul_inv_cancel₀ (mul_ne_zero h2ne h2ne)]
    rw [h0, zero_mul] at hprod
    exact zero_ne_one (by linear_combination -hprod : (0 : ZMod p) = 1)
  have hl2_ne : l2 ≠ 0 := by
    intro h0
    have hprod : l1 * l2 = -1 := by
      dsimp [l1, l2]
      calc (1 + s) * (2 : ZMod p)⁻¹ * ((1 - s) * (2 : ZMod p)⁻¹)
          = (1 - s ^ 2) * ((2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹) := by ring
        _ = (1 - s ^ 2) * ((2 : ZMod p) * 2)⁻¹ := by rw [mul_inv]
        _ = -(((2 : ZMod p) * 2) * ((2 : ZMod p) * 2)⁻¹) := by rw [hs_sq]; ring
        _ = -1 := by rw [mul_inv_cancel₀ (mul_ne_zero h2ne h2ne)]
    rw [h0, mul_zero] at hprod
    exact zero_ne_one (by linear_combination -hprod : (0 : ZMod p) = 1)
  have hMp_p1 : Mp ^ (p - 1) = 1 := by
    have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
    rw [hpow_m (p - 1) hp1, ZMod.pow_card_sub_one_eq_one hl1_ne,
      ZMod.pow_card_sub_one_eq_one hl2_ne, one_smul, one_smul, hPsum]
  have hpow_map : ∀ k : ℕ, Mp ^ k = (Mℤ ^ k).map (Int.castRingHom (ZMod p)) := by
    intro k
    induction k with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
    | succ k ih => rw [pow_succ, pow_succ, ih, ← Matrix.map_mul]
  intro i j
  have hij := congrArg (fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X i j) (hpow_map (p - 1) ▸ hMp_p1)
  have hcast : (((Mℤ ^ (p - 1) - 1) i j : ℤ) : ZMod p) = 0 := by
    simpa [Matrix.sub_apply, Matrix.one_apply, Matrix.map_apply, Int.coe_castRingHom] using sub_eq_zero.mpr hij
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast

private lemma M_pow_nonsplit_mod_p {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hpm : p % 5 = 2 ∨ p % 5 = 3) :
    ∀ i j : Fin 2, (p : ℤ) ∣ (Mℤ ^ (2 * (p + 1)) - 1) i j := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5_qr : legendreSym p 5 = -1 := by
    rw [odd_prime_qr_five hp2 hp5, legendreSym.eq_neg_one_iff]
    rw [show ((p : ℤ) : ZMod 5) = ((p % 5 : ℕ) : ZMod 5) from by
      rw [Int.cast_natCast, ZMod.natCast_mod]]
    rcases hpm with h | h <;> rw [h] <;> decide
  have h5_pow : (5 : ZMod p) ^ (p / 2) = -1 := by
    have he := legendreSym.eq_pow (p := p) (a := 5)
    rw [h5_qr] at he
    simpa using he.symm
  let Mp : Matrix (Fin 2) (Fin 2) (ZMod p) := Mℤ.map (Int.castRingHom (ZMod p))
  let B : Matrix (Fin 2) (Fin 2) (ZMod p) := (2 : ZMod p) • Mp - 1
  have hB2 : B ^ 2 = (5 : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Mp, Mℤ, sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring
  have hcomm : Commute (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) B := Commute.one_left B
  have h1Bp : (1 + B) ^ p = 1 + B ^ p := by
    rw [hcomm.add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one,
      mul_one, tsub_self, pow_zero, one_pow, mul_one]
    have hrest : ∑ k ∈ Finset.range p, (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ k * B ^ (p - k) *
        (Nat.choose p k : Matrix (Fin 2) (Fin 2) (ZMod p)) = B ^ p := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hkne
        rw [Finset.mem_range] at hk
        have hdvd : p ∣ Nat.choose p k := hp.dvd_choose_self hkne hk
        have hz : (Nat.choose p k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
        have hmat0 : (Nat.choose p k : Matrix (Fin 2) (Fin 2) (ZMod p)) = 0 := by
          ext i j; simp [Matrix.natCast_apply, hz]
        rw [hmat0, mul_zero]
      · intro h0
        exact absurd (Finset.mem_range.mpr hp.pos) h0
    rw [hrest, add_comm]
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hBp : B ^ p = -B := by
    have hp_eq : p = 2 * (p / 2) + 1 := by omega
    have hpow_eq : B ^ p = B ^ (2 * (p / 2) + 1) := congrArg (B ^ ·) hp_eq
    rw [hpow_eq, pow_add, pow_mul, hB2, pow_one, smul_pow, one_pow, h5_pow]
    ext i j; simp
  have h1Bp1 : (1 + B) ^ (p + 1) = (-4 : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    calc (1 + B) ^ (p + 1) = (1 + B) ^ p * (1 + B) := pow_succ _ _
      _ = (1 - B) * (1 + B) := by rw [h1Bp, hBp, sub_eq_add_neg]
      _ = 1 - B ^ 2 := by noncomm_ring
      _ = (-4 : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        rw [hB2]; ext i j; simp; ring
  have h1B_eq : 1 + B = (2 : ZMod p) • Mp := by
    ext i j; simp [B]
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    rcases Nat.prime_two.eq_one_or_self_of_dvd p hd with h1 | h2
    · exact hp.ne_one h1
    · exact hp2 h2
  have h2_fermat : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have h2_pow : (2 : ZMod p) ^ (p + 1) = 4 := by
    calc (2 : ZMod p) ^ (p + 1) = (2 : ZMod p) ^ (p - 1) * (2 : ZMod p) ^ 2 := by
          rw [← pow_add, show p - 1 + 2 = p + 1 by have := hp.two_le; omega]
      _ = 1 * 4 := by rw [h2_fermat]; norm_num
      _ = 4 := one_mul _
  have h4ne : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2ne h2ne
  have hMp_p1 : Mp ^ (p + 1) = -1 := by
    rw [h1B_eq, smul_pow, h2_pow] at h1Bp1
    have hmul := congrArg (fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => (4 : ZMod p)⁻¹ • X) h1Bp1
    rw [smul_smul, inv_mul_cancel₀ h4ne, one_smul, smul_smul] at hmul
    have hneg : (4 : ZMod p)⁻¹ * (-4 : ZMod p) = -1 := by
      calc (4 : ZMod p)⁻¹ * (-4 : ZMod p) = -((4 : ZMod p)⁻¹ * 4) := by ring
        _ = -1 := by rw [inv_mul_cancel₀ h4ne]
    rw [hneg] at hmul
    simpa using hmul
  have hMp_2p1 : Mp ^ (2 * (p + 1)) = 1 := by
    rw [mul_comm, pow_mul, hMp_p1]
    simp
  have hpow_map : ∀ k : ℕ, Mp ^ k = (Mℤ ^ k).map (Int.castRingHom (ZMod p)) := by
    intro k
    induction k with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
    | succ k ih => rw [pow_succ, pow_succ, ih, ← Matrix.map_mul]
  intro i j
  have hij := congrArg (fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X i j)
    (hpow_map (2 * (p + 1)) ▸ hMp_2p1)
  have hcast : (((Mℤ ^ (2 * (p + 1)) - 1) i j : ℤ) : ZMod p) = 0 := by
    simpa [Matrix.sub_apply, Matrix.one_apply, Matrix.map_apply, Int.coe_castRingHom] using sub_eq_zero.mpr hij
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast

private lemma a_split_prime_pow {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hpm : p % 5 = 1 ∨ p % 5 = 4) (hk : 1 ≤ k) : p ^ k ≤ a (p ^ k) := by
  have hpos : 0 < p ^ k := pow_pos hp.pos k
  have hmod : ∀ j : ℕ, 1 ≤ j → ∀ i j' : Fin 2,
      ((p ^ j : ℕ) : ℤ) ∣ (Mℤ ^ ((p - 1) * p ^ (j - 1)) - 1) i j' := by
    intro j hj i j'
    have h := matrix_lift_prime_pow hp (M_pow_split_mod_p hp hp2 hp5 hpm) j hj i j'
    rw [pow_mul]
    simpa using h
  have hcnt := count_from_levels hpos (fun j => Tlevel p k j) (fun j => (p + 1) * p ^ (j - 1))
    (fun j _ => Tlevel_subset_S p k j)
    (fun j hj => Tlevel_invariant hp.pos (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
    (fun j₁ hj₁ j₂ hj₂ hlt => Tlevel_disjoint hlt (Finset.mem_Icc.mp hj₂).2)
    (fun j hj => Tlevel_disjoint_zero hp.pos (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
    (fun j hj => by
      have hj1 := (Finset.mem_Icc.mp hj).1
      have hjk := (Finset.mem_Icc.mp hj).2
      have hcard := Tlevel_card hp.pos hj1 hjk
      have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
      have hbound : ∀ v ∈ Tlevel p k j, (orbit (p ^ k) v).card ≤ (p - 1) * p ^ (j - 1) := by
        intro v hv
        have hvS := Tlevel_subset_S p k j hv
        have hvM := (Finset.mem_sdiff.mp hv).1
        rw [Mset, Finset.mem_filter] at hvM
        have hper := step_iter_eq_of_matrix_dvd hpos
          (show p ^ k = p ^ j * p ^ (k - j) by rw [← pow_add, Nat.add_sub_cancel' hjk])
          hvS hvM.2.1 hvM.2.2 (hmod j hj1)
        exact orbit_card_le_of_period (mul_pos hp1 (pow_pos hp.pos _)) hper
      have horb := orbit_count_lower hpos hbound
      rw [hcard] at horb
      have hT : (p ^ j) ^ 2 - (p ^ (j - 1)) ^ 2 =
          ((p - 1) * p ^ (j - 1)) * ((p + 1) * p ^ (j - 1)) := by
        have hpj : p ^ j = p * p ^ (j - 1) := by rw [← pow_succ', Nat.sub_add_cancel hj1]
        have hpj2 : p ^ ((j - 1) * 2) ≤ p ^ 2 * p ^ ((j - 1) * 2) :=
          Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
        rw [hpj]
        ring_nf
        zify [hpj2, hp.one_lt.le]
        ring
      rw [hT] at horb
      exact Nat.le_of_mul_le_mul_left horb (mul_pos hp1 (pow_pos hp.pos _)))
  have hsum : p ^ k ≤ 1 + ∑ j ∈ Finset.Icc 1 k, (p + 1) * p ^ (j - 1) := by
    have hlow : 1 + ∑ j ∈ Finset.Icc 1 k, (p - 1) * p ^ (j - 1) = p ^ k := by
      clear hcnt hpos
      induction k, hk using Nat.le_induction with
      | base =>
        simp
        omega
      | succ m hm ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ← add_assoc, ih, Nat.add_sub_cancel, pow_succ]
        zify [hp.one_lt.le]
        ring
    refine hlow.symm.le.trans (Nat.add_le_add_left ?_ 1)
    refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (by omega)
  exact hsum.trans hcnt

private lemma a_nonsplit_prime_pow {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hpm : p % 5 = 2 ∨ p % 5 = 3) (hk : 1 ≤ k) :
    p ^ k + 1 ≤ 2 * a (p ^ k) ∧
      ∀ C ∈ (S (p ^ k)).image (orbit (p ^ k)), C ≠ {(0, 0)} → Even C.card := by
  have hpos : 0 < p ^ k := pow_pos hp.pos k
  have hmod : ∀ j : ℕ, 1 ≤ j → ∀ i j' : Fin 2,
      ((p ^ j : ℕ) : ℤ) ∣ (Mℤ ^ (2 * (p + 1) * p ^ (j - 1)) - 1) i j' := by
    intro j hj i j'
    have h := matrix_lift_prime_pow hp (M_pow_nonsplit_mod_p hp hp2 hp5 hpm) j hj i j'
    rw [pow_mul]
    simpa [mul_assoc] using h
  have h_le : p ^ k + 1 ≤ 2 * a (p ^ k) := by
    let g : ℕ → ℕ := fun j => ((Tlevel p k j).image (orbit (p ^ k))).card
    have hcnt := count_from_levels hpos (fun j => Tlevel p k j) g
      (fun j _ => Tlevel_subset_S p k j)
      (fun j hj => Tlevel_invariant hp.pos (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
      (fun j₁ hj₁ j₂ hj₂ hlt => Tlevel_disjoint hlt (Finset.mem_Icc.mp hj₂).2)
      (fun j hj => Tlevel_disjoint_zero hp.pos (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
      (fun _ _ => le_rfl)
    have h2g : ∀ j ∈ Finset.Icc 1 k, (p - 1) * p ^ (j - 1) ≤ 2 * g j := by
      intro j hj
      have hj1 := (Finset.mem_Icc.mp hj).1
      have hjk := (Finset.mem_Icc.mp hj).2
      have hcard := Tlevel_card hp.pos hj1 hjk
      have hbound : ∀ v ∈ Tlevel p k j,
          (orbit (p ^ k) v).card ≤ 2 * (p + 1) * p ^ (j - 1) := by
        intro v hv
        have hvS := Tlevel_subset_S p k j hv
        have hvM := (Finset.mem_sdiff.mp hv).1
        rw [Mset, Finset.mem_filter] at hvM
        have hper := step_iter_eq_of_matrix_dvd hpos
          (show p ^ k = p ^ j * p ^ (k - j) by rw [← pow_add, Nat.add_sub_cancel' hjk])
          hvS hvM.2.1 hvM.2.2 (hmod j hj1)
        exact orbit_card_le_of_period (mul_pos (by omega) (pow_pos (by omega) _)) hper
      have horb := orbit_count_lower hpos hbound
      rw [hcard] at horb
      have hT : (p ^ j) ^ 2 - (p ^ (j - 1)) ^ 2 =
          ((p + 1) * p ^ (j - 1)) * ((p - 1) * p ^ (j - 1)) := by
        have hpj : p ^ j = p * p ^ (j - 1) := by rw [← pow_succ', Nat.sub_add_cancel hj1]
        have hpj2 : p ^ ((j - 1) * 2) ≤ p ^ 2 * p ^ ((j - 1) * 2) :=
          Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
        rw [hpj]
        ring_nf
        zify [hpj2, hp.one_lt.le]
        ring
      have horb2 : ((p + 1) * p ^ (j - 1)) * ((p - 1) * p ^ (j - 1)) ≤
          ((p + 1) * p ^ (j - 1)) * (2 * g j) := by
        calc ((p + 1) * p ^ (j - 1)) * ((p - 1) * p ^ (j - 1))
            = (p ^ j) ^ 2 - (p ^ (j - 1)) ^ 2 := hT.symm
          _ ≤ 2 * (p + 1) * p ^ (j - 1) * g j := horb
          _ = ((p + 1) * p ^ (j - 1)) * (2 * g j) := by ring
      exact Nat.le_of_mul_le_mul_left horb2 (mul_pos (by omega) (pow_pos hp.pos _))
    have hsum : p ^ k + 1 ≤ 2 * (1 + ∑ j ∈ Finset.Icc 1 k, g j) := by
      have hlow : 1 + ∑ j ∈ Finset.Icc 1 k, (p - 1) * p ^ (j - 1) = p ^ k := by
        clear hcnt hpos h2g g
        induction k, hk using Nat.le_induction with
        | base =>
          simp
          have := hp.one_lt.le
          omega
        | succ m hm ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ← add_assoc, ih, Nat.add_sub_cancel, pow_succ]
          zify [hp.one_lt.le]
          ring
      calc p ^ k + 1 = 2 + (p ^ k - 1) := by have : 1 ≤ p ^ k := hpos; omega
        _ = 2 + ∑ j ∈ Finset.Icc 1 k, (p - 1) * p ^ (j - 1) := by
          congr 1; omega
        _ ≤ 2 + ∑ j ∈ Finset.Icc 1 k, 2 * g j :=
          Nat.add_le_add_left (Finset.sum_le_sum fun j hj => h2g j hj) 2
        _ = 2 * (1 + ∑ j ∈ Finset.Icc 1 k, g j) := by
          rw [← Finset.mul_sum]; ring
    exact hsum.trans (Nat.mul_le_mul_left 2 hcnt)
  refine ⟨h_le, ?_⟩
  intro C hC hC0
  rcases Finset.mem_image.mp hC with ⟨v, hvS, rfl⟩
  have hv0 : v ≠ (0, 0) := by
    rintro rfl
    exact hC0 (zero_orbit_eq hpos)
  refine orbit_card_even_of_no_odd_period hpos hvS ?_
  intro L hL hodd hper
  have hvS' := hvS
  rw [mem_S_iff] at hvS'
  have hex : ∃ m : ℕ, m < k ∧ (p ^ m ∣ v.1 ∧ p ^ m ∣ v.2) ∧
      ¬ (p ^ (m + 1) ∣ v.1 ∧ p ^ (m + 1) ∣ v.2) := by
    let P : ℕ → Prop := fun m => p ^ m ∣ v.1 ∧ p ^ m ∣ v.2
    have h0 : P 0 := ⟨one_dvd _, one_dvd _⟩
    have hnot_k : ¬ P k := by
      rintro ⟨h1, h2⟩
      exact hv0 (Prod.ext (Nat.eq_zero_of_dvd_of_lt h1 hvS'.1)
        (Nat.eq_zero_of_dvd_of_lt h2 hvS'.2))
    have hmax := Nat.find_spec (⟨k, hnot_k⟩ : ∃ m, ¬ P m)
    have hm1 : 0 < Nat.find (⟨k, hnot_k⟩ : ∃ m, ¬ P m) := by
      by_contra h0'
      have heq0 : Nat.find (⟨k, hnot_k⟩ : ∃ m, ¬ P m) = 0 := by omega
      rw [heq0] at hmax
      exact hmax h0
    let m := Nat.find (⟨k, hnot_k⟩ : ∃ m, ¬ P m) - 1
    have hmk : m < k := by
      have := Nat.find_min' (⟨k, hnot_k⟩ : ∃ m, ¬ P m) hnot_k
      omega
    have hmP : P m := by
      have hlt : m < Nat.find (⟨k, hnot_k⟩ : ∃ m, ¬ P m) := by omega
      by_contra hnp
      exact absurd hnp (not_not.mpr (by simpa [P] using Nat.find_min _ hlt))
    have hm1P : ¬ P (m + 1) := by
      rw [show m + 1 = Nat.find (⟨k, hnot_k⟩ : ∃ m, ¬ P m) by omega]
      exact hmax
    exact ⟨m, hmk, hmP, hm1P⟩
  rcases hex with ⟨m, hmk, ⟨hd1, hd2⟩, hnd⟩
  let w : ℕ × ℕ := ((v.1 / p ^ m) % p, (v.2 / p ^ m) % p)
  have hw0 : w ≠ (0, 0) := by
    intro hwz
    apply hnd
    have hpd1 : p ∣ v.1 / p ^ m := Nat.dvd_of_mod_eq_zero (congrArg Prod.fst hwz)
    have hpd2 : p ∣ v.2 / p ^ m := Nat.dvd_of_mod_eq_zero (congrArg Prod.snd hwz)
    refine ⟨?_, ?_⟩
    · rw [pow_succ, ← Nat.mul_div_cancel' hd1]; exact mul_dvd_mul_left _ hpd1
    · rw [pow_succ, ← Nat.mul_div_cancel' hd2]; exact mul_dvd_mul_left _ hpd2
  have hproj : ∀ r : ℕ, (step p)^[r] w =
      ((((step (p ^ k))^[r] v).1 / p ^ m) % p, (((step (p ^ k))^[r] v).2 / p ^ m) % p) := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      have huM : (step (p ^ k))^[r] v ∈ Mset p k (p ^ m) := by
        have hm_dvd : p ^ m ∣ p ^ k := pow_dvd_pow p hmk.le
        have hvM : v ∈ Mset p k (p ^ m) := Finset.mem_filter.mpr ⟨hvS, hd1, hd2⟩
        have hstep_inv : ∀ x ∈ Mset p k (p ^ m), step (p ^ k) x ∈ Mset p k (p ^ m) :=
          fun x hx => Mset_invariant hp.pos hm_dvd hx
        clear ih
        induction r with
        | zero => exact hvM
        | succ r ihr => rw [Function.iterate_succ_apply']; exact hstep_inv _ ihr
      let u := (step (p ^ k))^[r] v
      change u ∈ Mset p k (p ^ m) at huM
      rw [Mset, Finset.mem_filter] at huM
      have hud1 : p ^ m ∣ u.1 := huM.2.1
      have hud2 : p ^ m ∣ u.2 := huM.2.2
      have hpm_pos : 0 < p ^ m := pow_pos hp.pos m
      have hmod_div : (((u.1 + u.2) % p ^ k) / p ^ m) % p =
          ((u.1 / p ^ m) % p + (u.2 / p ^ m) % p) % p := by
        have h1 : p ^ m * p ∣ p ^ k := by
          rw [← pow_succ]; exact pow_dvd_pow p (by omega)
        have hmod_eq : (u.1 + u.2) % p ^ k % (p ^ m * p) = (u.1 + u.2) % (p ^ m * p) :=
          Nat.mod_mod_of_dvd _ h1
        have hdiv_eq : ((u.1 + u.2) % p ^ k) / p ^ m % p = ((u.1 + u.2) / p ^ m) % p := by
          have := congrArg (· / p ^ m) hmod_eq
          rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self] at this
          exact this
        rw [hdiv_eq]
        have hadd_div : (u.1 + u.2) / p ^ m = u.1 / p ^ m + u.2 / p ^ m := by
          rcases hud1 with ⟨a, ha⟩; rcases hud2 with ⟨b, hb⟩
          rw [ha, hb, ← mul_add, Nat.mul_div_right _ hpm_pos,
            Nat.mul_div_right _ hpm_pos, Nat.mul_div_right _ hpm_pos]
        rw [hadd_div, Nat.add_mod]
      ext
      · rfl
      · exact hmod_div.symm
  have hw_per : (step p)^[L] w = w := by rw [hproj L, hper]
  have hdvd : (p : ℤ) ∣ invar ((step p)^[L] w) - (-1 : ℤ) ^ L * invar w :=
    invar_step_iter hp.pos w L
  rw [hw_per, hodd.neg_one_pow] at hdvd
  have h2 : (p : ℤ) ∣ 2 * invar w := by convert hdvd using 1; ring
  have hpinv : (p : ℤ) ∣ invar w := by
    have hcop : IsCoprime (p : ℤ) (2 : ℤ) := by
      have hp2z : ¬ p ∣ 2 := fun hd => hp2 (Nat.le_antisymm (Nat.le_of_dvd (by norm_num) hd) hp.two_le)
      exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hp2z).isCoprime
    exact hcop.dvd_of_dvd_mul_left h2
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5_qr : legendreSym p 5 = -1 := by
    rw [odd_prime_qr_five hp2 hp5, legendreSym.eq_neg_one_iff]
    rw [Int.cast_natCast, ← ZMod.natCast_mod p 5]
    have h2nsq : ∀ x : ZMod 5, ((2 : ℕ) : ZMod 5) ≠ x * x := by decide
    have h3nsq : ∀ x : ZMod 5, ((3 : ℕ) : ZMod 5) ≠ x * x := by decide
    rintro ⟨x, hx⟩
    rcases hpm with h | h <;> rw [h] at hx
    · exact h2nsq x hx
    · exact h3nsq x hx
  have hnz5 : ((5 : ℤ) : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using hz)
    rcases (by decide : Nat.Prime 5).eq_one_or_self_of_dvd p hd with h1 | h5
    · exact hp.ne_one h1
    · exact hp5 h5
  have hnsq : ¬ IsSquare (5 : ZMod p) := by
    intro hs
    have heq1 := (legendreSym.eq_one_iff p hnz5).mpr
      (by rw [show ((5 : ℤ) : ZMod p) = 5 from by norm_num]; exact hs)
    rw [h5_qr] at heq1
    norm_num at heq1
  have hz_inv : ((2 * (w.1 : ZMod p) + (w.2 : ZMod p)) ^ 2) = 5 * (w.2 : ZMod p) ^ 2 := by
    have h4 : (4 : ℤ) * invar w = (2 * (w.1 : ℤ) + (w.2 : ℤ)) ^ 2 - 5 * (w.2 : ℤ) ^ 2 := by
      unfold invar; ring
    have hd4 : (p : ℤ) ∣ (2 * (w.1 : ℤ) + (w.2 : ℤ)) ^ 2 - 5 * (w.2 : ℤ) ^ 2 := by
      rw [← h4]; exact dvd_mul_of_dvd_right hpinv 4
    have hz : (((2 * (w.1 : ℤ) + (w.2 : ℤ)) ^ 2 - 5 * (w.2 : ℤ) ^ 2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd4
    push_cast at hz
    linear_combination hz
  have hw2z : (w.2 : ZMod p) = 0 := by
    by_contra hne
    apply hnsq
    refine ⟨(2 * (w.1 : ZMod p) + (w.2 : ZMod p)) * (w.2 : ZMod p)⁻¹, Eq.symm ?_⟩
    calc ((2 * (w.1 : ZMod p) + (w.2 : ZMod p)) * (w.2 : ZMod p)⁻¹) *
          ((2 * (w.1 : ZMod p) + (w.2 : ZMod p)) * (w.2 : ZMod p)⁻¹)
        = (2 * (w.1 : ZMod p) + (w.2 : ZMod p)) ^ 2 * ((w.2 : ZMod p)⁻¹) ^ 2 := by ring
      _ = (5 * (w.2 : ZMod p) ^ 2) * ((w.2 : ZMod p)⁻¹) ^ 2 := by rw [hz_inv]
      _ = 5 * ((w.2 : ZMod p) * (w.2 : ZMod p)⁻¹) ^ 2 := by ring
      _ = 5 := by rw [mul_inv_cancel₀ hne]; ring
  have hw1z : (w.1 : ZMod p) = 0 := by
    rw [hw2z, zero_pow (by norm_num), mul_zero, add_zero] at hz_inv
    have h2w : (2 : ZMod p) * (w.1 : ZMod p) = 0 := sq_eq_zero_iff.mp hz_inv
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
      rcases Nat.prime_two.eq_one_or_self_of_dvd p hd with h1 | h2
      · exact hp.ne_one h1
      · exact hp2 h2
    exact (mul_eq_zero.mp h2w).resolve_left h2ne
  have hw1_0 : w.1 = 0 := by
    have hd : p ∣ w.1 := (ZMod.natCast_eq_zero_iff w.1 p).mp hw1z
    exact Nat.eq_zero_of_dvd_of_lt hd (Nat.mod_lt _ hp.pos)
  have hw2_0 : w.2 = 0 := by
    have hd : p ∣ w.2 := (ZMod.natCast_eq_zero_iff w.2 p).mp hw2z
    exact Nat.eq_zero_of_dvd_of_lt hd (Nat.mod_lt _ hp.pos)
  exact hw0 (Prod.ext hw1_0 hw2_0)

/-! ## Chinese Remainder Theorem combination -/

private def proj (m : ℕ) (v : ℕ × ℕ) : ℕ × ℕ :=
  (v.1 % m, v.2 % m)

private lemma proj_mem_S {m : ℕ} (hm : 0 < m) (v : ℕ × ℕ) : proj m v ∈ S m :=
  mem_S_iff.mpr ⟨Nat.mod_lt _ hm, Nat.mod_lt _ hm⟩

private lemma proj_eq_self {m : ℕ} {v : ℕ × ℕ} (hv : v ∈ S m) : proj m v = v := by
  rw [mem_S_iff] at hv
  ext <;> simp [proj, Nat.mod_eq_of_lt hv.1, Nat.mod_eq_of_lt hv.2]

private lemma proj_step {m n : ℕ} (hd : m ∣ n) (v : ℕ × ℕ) :
    proj m (step n v) = step m (proj m v) := by
  ext
  · rfl
  · simp [proj, step, Nat.mod_mod_of_dvd _ hd, Nat.add_mod]

private lemma proj_step_iter {m n : ℕ} (hd : m ∣ n) (k : ℕ) (v : ℕ × ℕ) :
    proj m ((step n)^[k] v) = (step m)^[k] (proj m v) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', proj_step hd, ih, Function.iterate_succ_apply']

private lemma proj_orbit_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hd : m ∣ n) (v : ℕ × ℕ) :
    (orbit n v).image (proj m) = orbit m (proj m v) := by
  have hmle : m * m ≤ n * n := Nat.mul_le_mul (Nat.le_of_dvd hn hd) (Nat.le_of_dvd hn hd)
  apply Finset.Subset.antisymm
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
    rw [proj_step_iter hd k v]
    exact step_iter_mem_orbit hm (proj_mem_S hm v) k
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    rw [← proj_step_iter hd k v]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (hk.trans_le hmle)))

private noncomputable def crtPair {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂)
    (u₁ u₂ : ℕ × ℕ) : ℕ × ℕ :=
  ((Nat.chineseRemainder hcop u₁.1 u₂.1).val % (m₁ * m₂),
   (Nat.chineseRemainder hcop u₁.2 u₂.2).val % (m₁ * m₂))

private lemma crtPair_mem_S {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hcop : m₁.Coprime m₂)
    (u₁ u₂ : ℕ × ℕ) : crtPair hcop u₁ u₂ ∈ S (m₁ * m₂) :=
  mem_S_iff.mpr ⟨Nat.mod_lt _ (Nat.mul_pos hm₁ hm₂), Nat.mod_lt _ (Nat.mul_pos hm₁ hm₂)⟩

private lemma proj_crtPair_left {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂) {u₁ u₂ : ℕ × ℕ}
    (hu₁ : u₁ ∈ S m₁) : proj m₁ (crtPair hcop u₁ u₂) = u₁ := by
  have h1 := (Nat.chineseRemainder hcop u₁.1 u₂.1).prop.1
  have h2 := (Nat.chineseRemainder hcop u₁.2 u₂.2).prop.1
  rw [mem_S_iff] at hu₁
  ext
  · change ((Nat.chineseRemainder hcop u₁.1 u₂.1).val % (m₁ * m₂)) % m₁ = u₁.1
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right m₁ m₂)]
    rw [Nat.ModEq] at h1
    exact h1.trans (Nat.mod_eq_of_lt hu₁.1)
  · change ((Nat.chineseRemainder hcop u₁.2 u₂.2).val % (m₁ * m₂)) % m₁ = u₁.2
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right m₁ m₂)]
    rw [Nat.ModEq] at h2
    exact h2.trans (Nat.mod_eq_of_lt hu₁.2)

private lemma proj_crtPair_right {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂) {u₁ u₂ : ℕ × ℕ}
    (hu₂ : u₂ ∈ S m₂) : proj m₂ (crtPair hcop u₁ u₂) = u₂ := by
  have h1 := (Nat.chineseRemainder hcop u₁.1 u₂.1).prop.2
  have h2 := (Nat.chineseRemainder hcop u₁.2 u₂.2).prop.2
  rw [mem_S_iff] at hu₂
  ext
  · change ((Nat.chineseRemainder hcop u₁.1 u₂.1).val % (m₁ * m₂)) % m₂ = u₂.1
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left m₂ m₁)]
    rw [Nat.ModEq] at h1
    exact h1.trans (Nat.mod_eq_of_lt hu₂.1)
  · change ((Nat.chineseRemainder hcop u₁.2 u₂.2).val % (m₁ * m₂)) % m₂ = u₂.2
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left m₂ m₁)]
    rw [Nat.ModEq] at h2
    exact h2.trans (Nat.mod_eq_of_lt hu₂.2)

private lemma crt_mul_le {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hcop : m₁.Coprime m₂) :
    a m₁ * a m₂ ≤ a (m₁ * m₂) := by
  let P := ((S m₁).image (orbit m₁)) ×ˢ ((S m₂).image (orbit m₂))
  have hPcard : P.card = a m₁ * a m₂ := by
    rw [Finset.card_product]
    rfl
  rw [← hPcard]
  have hmn : 0 < m₁ * m₂ := Nat.mul_pos hm₁ hm₂
  have hex : ∀ C ∈ (S m₁).image (orbit m₁), ∃ u ∈ S m₁, orbit m₁ u = C := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨u, hu, rfl⟩
    exact ⟨u, hu, rfl⟩
  let pick₁ : Finset (ℕ × ℕ) → ℕ × ℕ := fun C =>
    if h : C ∈ (S m₁).image (orbit m₁) then (hex C h).choose else (0, 0)
  have hex₂ : ∀ C ∈ (S m₂).image (orbit m₂), ∃ u ∈ S m₂, orbit m₂ u = C := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨u, hu, rfl⟩
    exact ⟨u, hu, rfl⟩
  let pick₂ : Finset (ℕ × ℕ) → ℕ × ℕ := fun C =>
    if h : C ∈ (S m₂).image (orbit m₂) then (hex₂ C h).choose else (0, 0)
  let F : Finset (ℕ × ℕ) × Finset (ℕ × ℕ) → Finset (ℕ × ℕ) :=
    fun p => orbit (m₁ * m₂) (crtPair hcop (pick₁ p.1) (pick₂ p.2))
  refine Finset.card_le_card_of_injOn F ?_ ?_
  · rintro ⟨C₁, C₂⟩ hmem
    rw [Finset.mem_coe, Finset.mem_product] at hmem
    exact Finset.mem_image_of_mem _ (crtPair_mem_S hm₁ hm₂ hcop _ _)
  · rintro ⟨C₁, C₂⟩ h1 ⟨D₁, D₂⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_product] at h1 h2
    have h1_pick : pick₁ C₁ ∈ S m₁ ∧ orbit m₁ (pick₁ C₁) = C₁ := by
      dsimp [pick₁]; rw [dif_pos h1.1]; exact (hex C₁ h1.1).choose_spec
    have h2_pick : pick₂ C₂ ∈ S m₂ ∧ orbit m₂ (pick₂ C₂) = C₂ := by
      dsimp [pick₂]; rw [dif_pos h1.2]; exact (hex₂ C₂ h1.2).choose_spec
    have h1'_pick : pick₁ D₁ ∈ S m₁ ∧ orbit m₁ (pick₁ D₁) = D₁ := by
      dsimp [pick₁]; rw [dif_pos h2.1]; exact (hex D₁ h2.1).choose_spec
    have h2'_pick : pick₂ D₂ ∈ S m₂ ∧ orbit m₂ (pick₂ D₂) = D₂ := by
      dsimp [pick₂]; rw [dif_pos h2.2]; exact (hex₂ D₂ h2.2).choose_spec
    have hp1 := congrArg (Finset.image (proj m₁)) heq
    have hp2 := congrArg (Finset.image (proj m₂)) heq
    dsimp [F] at hp1 hp2
    rw [proj_orbit_eq hm₁ hmn (dvd_mul_right m₁ m₂), proj_crtPair_left hcop h1_pick.1, h1_pick.2,
      proj_orbit_eq hm₁ hmn (dvd_mul_right m₁ m₂), proj_crtPair_left hcop h1'_pick.1, h1'_pick.2] at hp1
    rw [proj_orbit_eq hm₂ hmn (dvd_mul_left m₂ m₁), proj_crtPair_right hcop h2_pick.1, h2_pick.2,
      proj_orbit_eq hm₂ hmn (dvd_mul_left m₂ m₁), proj_crtPair_right hcop h2'_pick.1, h2'_pick.2] at hp2
    exact Prod.ext hp1 hp2

private lemma crt_even_mul {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hcop : m₁.Coprime m₂)
    (he₁ : ∀ C ∈ (S m₁).image (orbit m₁), C ≠ {(0, 0)} → Even C.card)
    (he₂ : ∀ C ∈ (S m₂).image (orbit m₂), C ≠ {(0, 0)} → Even C.card) :
    1 + (a m₁ - 1) + (a m₂ - 1) + 2 * (a m₁ - 1) * (a m₂ - 1) ≤ a (m₁ * m₂) ∧
      ∀ C ∈ (S (m₁ * m₂)).image (orbit (m₁ * m₂)), C ≠ {(0, 0)} → Even C.card := by
  have hmn : 0 < m₁ * m₂ := Nat.mul_pos hm₁ hm₂
  let O₁ := (S m₁).image (orbit m₁)
  let O₂ := (S m₂).image (orbit m₂)
  let Z : Finset (ℕ × ℕ) := {(0, 0)}
  have hZ₁ : Z ∈ O₁ := Finset.mem_image.mpr ⟨(0, 0), mem_S_iff.mpr ⟨hm₁, hm₁⟩, zero_orbit_eq hm₁⟩
  have hZ₂ : Z ∈ O₂ := Finset.mem_image.mpr ⟨(0, 0), mem_S_iff.mpr ⟨hm₂, hm₂⟩, zero_orbit_eq hm₂⟩
  let N₁ := O₁.erase Z
  let N₂ := O₂.erase Z
  have hN₁_card : N₁.card = a m₁ - 1 := Finset.card_erase_of_mem hZ₁
  have hN₂_card : N₂.card = a m₂ - 1 := Finset.card_erase_of_mem hZ₂
  have hex₁ : ∀ C ∈ O₁, ∃ u ∈ S m₁, orbit m₁ u = C := fun C hC =>
    let ⟨u, hu, heq⟩ := Finset.mem_image.mp hC; ⟨u, hu, heq⟩
  have hex₂ : ∀ C ∈ O₂, ∃ u ∈ S m₂, orbit m₂ u = C := fun C hC =>
    let ⟨u, hu, heq⟩ := Finset.mem_image.mp hC; ⟨u, hu, heq⟩
  let pick₁ : Finset (ℕ × ℕ) → ℕ × ℕ := fun C =>
    if h : C ∈ O₁ then (hex₁ C h).choose else (0, 0)
  let pick₂ : Finset (ℕ × ℕ) → ℕ × ℕ := fun C =>
    if h : C ∈ O₂ then (hex₂ C h).choose else (0, 0)
  let G00 : Finset (Finset (ℕ × ℕ)) := {Z}
  let G10 : Finset (Finset (ℕ × ℕ)) :=
    N₁.image fun C => orbit (m₁ * m₂) (crtPair hcop (pick₁ C) (0, 0))
  let G01 : Finset (Finset (ℕ × ℕ)) :=
    N₂.image fun C => orbit (m₁ * m₂) (crtPair hcop (0, 0) (pick₂ C))
  let G11 : Finset (Finset (ℕ × ℕ)) :=
    (N₁ ×ˢ N₂ ×ˢ ({false, true} : Finset Bool)).image fun p =>
      orbit (m₁ * m₂) (crtPair hcop (if p.2.2 then step m₁ (pick₁ p.1) else pick₁ p.1) (pick₂ p.2.1))
  have hp1_spec : ∀ C ∈ O₁, pick₁ C ∈ S m₁ ∧ orbit m₁ (pick₁ C) = C := fun C hC => by
    dsimp [pick₁]; rw [dif_pos hC]; exact (hex₁ C hC).choose_spec
  have hp2_spec : ∀ C ∈ O₂, pick₂ C ∈ S m₂ ∧ orbit m₂ (pick₂ C) = C := fun C hC => by
    dsimp [pick₂]; rw [dif_pos hC]; exact (hex₂ C hC).choose_spec
  have hZ_orb : Z = orbit (m₁ * m₂) (0, 0) := (zero_orbit_eq hmn).symm
  have hproj_G : ∀ D ∈ G00 ∪ G10 ∪ G01 ∪ G11,
      D ∈ (S (m₁ * m₂)).image (orbit (m₁ * m₂)) := by
    intro D hD
    simp only [Finset.mem_union, G00, G10, G01, G11, Finset.mem_singleton, Finset.mem_image] at hD
    rcases hD with ((rfl | ⟨C, _, rfl⟩) | ⟨C, _, rfl⟩) | ⟨p, _, rfl⟩
    · rw [hZ_orb]; exact Finset.mem_image_of_mem _ (mem_S_iff.mpr ⟨hmn, hmn⟩)
    · exact Finset.mem_image_of_mem _ (crtPair_mem_S hm₁ hm₂ hcop _ _)
    · exact Finset.mem_image_of_mem _ (crtPair_mem_S hm₁ hm₂ hcop _ _)
    · exact Finset.mem_image_of_mem _ (crtPair_mem_S hm₁ hm₂ hcop _ _)
  have hG10_proj : ∀ C ∈ N₁,
      (orbit (m₁ * m₂) (crtPair hcop (pick₁ C) (0, 0))).image (proj m₁) = C ∧
      (orbit (m₁ * m₂) (crtPair hcop (pick₁ C) (0, 0))).image (proj m₂) = Z := by
    intro C hC
    have hCO := Finset.mem_of_mem_erase hC
    have hsp := hp1_spec C hCO
    constructor
    · rw [proj_orbit_eq hm₁ hmn (dvd_mul_right m₁ m₂), proj_crtPair_left hcop hsp.1, hsp.2]
    · rw [proj_orbit_eq hm₂ hmn (dvd_mul_left m₂ m₁), proj_crtPair_right hcop (mem_S_iff.mpr ⟨hm₂, hm₂⟩)]
      exact zero_orbit_eq hm₂
  have hG01_proj : ∀ C ∈ N₂,
      (orbit (m₁ * m₂) (crtPair hcop (0, 0) (pick₂ C))).image (proj m₁) = Z ∧
      (orbit (m₁ * m₂) (crtPair hcop (0, 0) (pick₂ C))).image (proj m₂) = C := by
    intro C hC
    have hCO := Finset.mem_of_mem_erase hC
    have hsp := hp2_spec C hCO
    constructor
    · rw [proj_orbit_eq hm₁ hmn (dvd_mul_right m₁ m₂), proj_crtPair_left hcop (mem_S_iff.mpr ⟨hm₁, hm₁⟩)]
      exact zero_orbit_eq hm₁
    · rw [proj_orbit_eq hm₂ hmn (dvd_mul_left m₂ m₁), proj_crtPair_right hcop hsp.1, hsp.2]
  have hG11_proj : ∀ p ∈ N₁ ×ˢ N₂ ×ˢ ({false, true} : Finset Bool),
      (orbit (m₁ * m₂) (crtPair hcop (if p.2.2 then step m₁ (pick₁ p.1) else pick₁ p.1) (pick₂ p.2.1))).image (proj m₁) = p.1 ∧
      (orbit (m₁ * m₂) (crtPair hcop (if p.2.2 then step m₁ (pick₁ p.1) else pick₁ p.1) (pick₂ p.2.1))).image (proj m₂) = p.2.1 := by
    intro p hp
    rw [Finset.mem_product] at hp
    have hp1 := Finset.mem_of_mem_erase hp.1
    have hp2 := Finset.mem_of_mem_erase (Finset.mem_product.mp hp.2).1
    have hsp1 := hp1_spec p.1 hp1
    have hsp2 := hp2_spec p.2.1 hp2
    have hstepS : (if p.2.2 then step m₁ (pick₁ p.1) else pick₁ p.1) ∈ S m₁ := by
      split_ifs
      · exact step_mem_S hm₁ hsp1.1
      · exact hsp1.1
    have horb_eq : orbit m₁ (if p.2.2 then step m₁ (pick₁ p.1) else pick₁ p.1) = p.1 := by
      split_ifs
      · have hmem : step m₁ (pick₁ p.1) ∈ orbit m₁ (pick₁ p.1) := step_iter_mem_orbit hm₁ hsp1.1 1
        rw [orbit_eq_of_mem hm₁ hsp1.1 hmem, hsp1.2]
      · exact hsp1.2
    constructor
    · rw [proj_orbit_eq hm₁ hmn (dvd_mul_right m₁ m₂), proj_crtPair_left hcop hstepS, horb_eq]
    · rw [proj_orbit_eq hm₂ hmn (dvd_mul_left m₂ m₁), proj_crtPair_right hcop hsp2.1, hsp2.2]
  have hZ_proj : Z.image (proj m₁) = Z ∧ Z.image (proj m₂) = Z := by
    simp [Z, proj, Nat.zero_mod]
  have hG10_card : G10.card = N₁.card := by
    refine Finset.card_image_of_injOn fun C₁ hC₁ C₂ hC₂ heq => ?_
    have hp1 := (hG10_proj C₁ hC₁).1
    have hp2 := (hG10_proj C₂ hC₂).1
    rw [← hp1, ← hp2, heq]
  have hG01_card : G01.card = N₂.card := by
    refine Finset.card_image_of_injOn fun C₁ hC₁ C₂ hC₂ heq => ?_
    have hp1 := (hG01_proj C₁ hC₁).2
    have hp2 := (hG01_proj C₂ hC₂).2
    rw [← hp1, ← hp2, heq]
  have hG11_card : G11.card = 2 * N₁.card * N₂.card := by
    have hinj : Set.InjOn (fun p : Finset (ℕ × ℕ) × Finset (ℕ × ℕ) × Bool =>
        orbit (m₁ * m₂) (crtPair hcop (if p.2.2 then step m₁ (pick₁ p.1) else pick₁ p.1) (pick₂ p.2.1)))
        ↑(N₁ ×ˢ N₂ ×ˢ ({false, true} : Finset Bool)) := by
      intro p hp q hq heq
      have hp' := Finset.mem_coe.mp hp
      have hq' := Finset.mem_coe.mp hq
      dsimp only at heq
      have hp_pr := hG11_proj p hp'
      have hq_pr := hG11_proj q hq'
      have h1 : p.1 = q.1 := by rw [← hp_pr.1, ← hq_pr.1, heq]
      have h2 : p.2.1 = q.2.1 := by rw [← hp_pr.2, ← hq_pr.2, heq]
      rcases p with ⟨C₁, C₂, b₁⟩
      rcases q with ⟨D₁, D₂, b₂⟩
      dsimp at h1 h2 heq
      subst h1 h2
      suffices b₁ = b₂ by simp [this]
      by_contra hne
      have hbool : (b₁ = false ∧ b₂ = true) ∨ (b₁ = true ∧ b₂ = false) := by
        cases b₁ <;> cases b₂ <;> simp_all
      have hv_in : crtPair hcop (if b₂ then step m₁ (pick₁ C₁) else pick₁ C₁) (pick₂ C₂) ∈
          orbit (m₁ * m₂) (crtPair hcop (if b₁ then step m₁ (pick₁ C₁) else pick₁ C₁) (pick₂ C₂)) := by
        rw [heq]
        exact mem_orbit_self hmn _
      rcases Finset.mem_image.mp hv_in with ⟨k, _, hk⟩
      have hp_mem := Finset.mem_product.mp hp'
      have hC₁O := Finset.mem_of_mem_erase hp_mem.1
      have hC₂O := Finset.mem_of_mem_erase (Finset.mem_product.mp hp_mem.2).1
      have hC₁Z : C₁ ≠ Z := Finset.ne_of_mem_erase hp_mem.1
      have hC₂Z : C₂ ≠ Z := Finset.ne_of_mem_erase (Finset.mem_product.mp hp_mem.2).1
      have heven₁ : Even C₁.card := he₁ C₁ hC₁O hC₁Z
      have heven₂ : Even C₂.card := he₂ C₂ hC₂O hC₂Z
      have hsp1 := hp1_spec C₁ hC₁O
      have hsp2 := hp2_spec C₂ hC₂O
      have hstepS1 : step m₁ (pick₁ C₁) ∈ S m₁ := step_mem_S hm₁ hsp1.1
      have hk1 := congrArg (proj m₁) hk
      have hk2 := congrArg (proj m₂) hk
      rw [proj_step_iter (dvd_mul_right m₁ m₂)] at hk1
      rw [proj_step_iter (dvd_mul_left m₂ m₁)] at hk2
      rw [proj_crtPair_right hcop hsp2.1, proj_crtPair_right hcop hsp2.1] at hk2
      have hk_even : Even k := by
        have hdvd := minPeriod_dvd_of_iter_eq hm₂ hsp2.1 hk2
        rw [← orbit_card_eq_minPeriod hm₂ hsp2.1, hsp2.2] at hdvd
        exact even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp heven₂) hdvd)
      have hodd_k : Odd k := by
        rcases hbool with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [Bool.false_eq_true, ↓reduceIte] at hk1
          rw [proj_crtPair_left hcop hsp1.1, proj_crtPair_left hcop hstepS1] at hk1
          have hkpos : 1 ≤ k := by
            by_contra hk0
            have : k = 0 := by omega
            rw [this] at hk1
            simp only [Function.iterate_zero, id_eq] at hk1
            have hc1 : C₁.card = 1 := by
              rw [← hsp1.2, orbit_card_eq_minPeriod hm₁ hsp1.1]
              exact Nat.dvd_one.mp (minPeriod_dvd_of_iter_eq hm₁ hsp1.1 hk1.symm)
            rw [hc1] at heven₁
            exact absurd heven₁ (by decide)
          have hk1' : (step m₁)^[k - 1] (step m₁ (pick₁ C₁)) = step m₁ (pick₁ C₁) := by
            rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hkpos]
            exact hk1
          have hdvd := minPeriod_dvd_of_iter_eq hm₁ hstepS1 hk1'
          have hmem : step m₁ (pick₁ C₁) ∈ orbit m₁ (pick₁ C₁) := step_iter_mem_orbit hm₁ hsp1.1 1
          rw [← orbit_card_eq_minPeriod hm₁ hstepS1, orbit_eq_of_mem hm₁ hsp1.1 hmem, hsp1.2] at hdvd
          have hk1_even : Even (k - 1) :=
            even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp heven₁) hdvd)
          obtain ⟨t, ht⟩ := hk1_even
          exact ⟨t, by omega⟩
        · simp only [Bool.false_eq_true, ↓reduceIte] at hk1
          rw [proj_crtPair_left hcop hstepS1, proj_crtPair_left hcop hsp1.1] at hk1
          have hkpos : 1 ≤ k := by
            by_contra hk0
            have : k = 0 := by omega
            rw [this] at hk1
            simp only [Function.iterate_zero, id_eq] at hk1
            have hc1 : C₁.card = 1 := by
              rw [← hsp1.2, orbit_card_eq_minPeriod hm₁ hsp1.1]
              exact Nat.dvd_one.mp (minPeriod_dvd_of_iter_eq hm₁ hsp1.1 hk1)
            rw [hc1] at heven₁
            exact absurd heven₁ (by decide)
          have hk1' : (step m₁)^[k + 1] (pick₁ C₁) = pick₁ C₁ := by
            rw [Function.iterate_succ_apply]
            exact hk1
          have hdvd := minPeriod_dvd_of_iter_eq hm₁ hsp1.1 hk1'
          rw [← orbit_card_eq_minPeriod hm₁ hsp1.1, hsp1.2] at hdvd
          have hk1_even : Even (k + 1) :=
            even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp heven₁) hdvd)
          obtain ⟨t, ht⟩ := hk1_even
          exact ⟨t - 1, by omega⟩
      exact absurd hodd_k (Nat.not_odd_iff_even.mpr hk_even)
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_product]
    have h2 : ({false, true} : Finset Bool).card = 2 := by decide
    rw [h2]
    ring
  have hd_0_10 : Disjoint G00 G10 := by
    rw [Finset.disjoint_left]
    intro D h0 h1
    rw [Finset.mem_singleton] at h0; subst h0
    rcases Finset.mem_image.mp h1 with ⟨C, hC, heq⟩
    have := (hG10_proj C hC).1
    rw [heq, hZ_proj.1] at this
    exact (Finset.ne_of_mem_erase hC) this.symm
  have hd_0_01 : Disjoint G00 G01 := by
    rw [Finset.disjoint_left]
    intro D h0 h1
    rw [Finset.mem_singleton] at h0; subst h0
    rcases Finset.mem_image.mp h1 with ⟨C, hC, heq⟩
    have := (hG01_proj C hC).2
    rw [heq, hZ_proj.2] at this
    exact (Finset.ne_of_mem_erase hC) this.symm
  have hd_0_11 : Disjoint G00 G11 := by
    rw [Finset.disjoint_left]
    intro D h0 h1
    rw [Finset.mem_singleton] at h0; subst h0
    rcases Finset.mem_image.mp h1 with ⟨p, hp, heq⟩
    have := (hG11_proj p hp).1
    rw [heq, hZ_proj.1] at this
    exact (Finset.ne_of_mem_erase (Finset.mem_product.mp hp).1) this.symm
  have hd_10_01 : Disjoint G10 G01 := by
    rw [Finset.disjoint_left]
    intro D h1 h2
    rcases Finset.mem_image.mp h1 with ⟨C, hC, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨E, hE, heq⟩
    have := (hG10_proj C hC).1
    rw [← heq, (hG01_proj E hE).1] at this
    exact (Finset.ne_of_mem_erase hC) this.symm
  have hd_10_11 : Disjoint G10 G11 := by
    rw [Finset.disjoint_left]
    intro D h1 h2
    rcases Finset.mem_image.mp h1 with ⟨C, hC, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨p, hp, heq⟩
    have := (hG10_proj C hC).2
    rw [← heq, (hG11_proj p hp).2] at this
    exact (Finset.ne_of_mem_erase (Finset.mem_product.mp (Finset.mem_product.mp hp).2).1) this
  have hd_01_11 : Disjoint G01 G11 := by
    rw [Finset.disjoint_left]
    intro D h1 h2
    rcases Finset.mem_image.mp h1 with ⟨E, hE, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨p, hp, heq⟩
    have := (hG01_proj E hE).1
    rw [← heq, (hG11_proj p hp).1] at this
    exact (Finset.ne_of_mem_erase (Finset.mem_product.mp hp).1) this
  have h_le : 1 + (a m₁ - 1) + (a m₂ - 1) + 2 * (a m₁ - 1) * (a m₂ - 1) ≤ a (m₁ * m₂) := by
    have hcard := Finset.card_le_card (Finset.subset_iff.mpr hproj_G)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hd_0_11, hd_10_11⟩, hd_01_11⟩)] at hcard
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_0_01, hd_10_01⟩)] at hcard
    rw [Finset.card_union_of_disjoint hd_0_10] at hcard
    rw [Finset.card_singleton, hG10_card, hG01_card, hG11_card, hN₁_card, hN₂_card] at hcard
    exact hcard
  refine ⟨h_le, ?_⟩
  intro C hC hCZ
  rcases Finset.mem_image.mp hC with ⟨v, hvS, rfl⟩
  have hv0 : v ≠ (0, 0) := by
    rintro rfl
    exact hCZ hZ_orb.symm
  have hv12 : proj m₁ v ≠ (0, 0) ∨ proj m₂ v ≠ (0, 0) := by
    by_contra hboth
    rw [not_or, not_ne_iff, not_ne_iff] at hboth
    have hd1 : m₁ ∣ v.1 ∧ m₁ ∣ v.2 :=
      ⟨Nat.dvd_of_mod_eq_zero (congrArg Prod.fst hboth.1),
       Nat.dvd_of_mod_eq_zero (congrArg Prod.snd hboth.1)⟩
    have hd2 : m₂ ∣ v.1 ∧ m₂ ∣ v.2 :=
      ⟨Nat.dvd_of_mod_eq_zero (congrArg Prod.fst hboth.2),
       Nat.dvd_of_mod_eq_zero (congrArg Prod.snd hboth.2)⟩
    have hmn1 : m₁ * m₂ ∣ v.1 := hcop.mul_dvd_of_dvd_of_dvd hd1.1 hd2.1
    have hmn2 : m₁ * m₂ ∣ v.2 := hcop.mul_dvd_of_dvd_of_dvd hd1.2 hd2.2
    rw [mem_S_iff] at hvS
    exact hv0 (Prod.ext (Nat.eq_zero_of_dvd_of_lt hmn1 hvS.1)
      (Nat.eq_zero_of_dvd_of_lt hmn2 hvS.2))
  rcases hv12 with hv1 | hv2
  · have hper := step_iter_minPeriod hmn hvS
    have hper1 := congrArg (proj m₁) hper
    rw [proj_step_iter (dvd_mul_right m₁ m₂)] at hper1
    have hdvd := minPeriod_dvd_of_iter_eq hm₁ (proj_mem_S hm₁ v) hper1
    rw [← orbit_card_eq_minPeriod hm₁ (proj_mem_S hm₁ v)] at hdvd
    rw [orbit_card_eq_minPeriod hmn hvS]
    have hneZ : orbit m₁ (proj m₁ v) ≠ Z := by
      intro hz
      have hmem := mem_orbit_self hm₁ (proj m₁ v)
      rw [hz, Finset.mem_singleton] at hmem
      exact hv1 hmem
    exact even_iff_two_dvd.mpr
      (dvd_trans (even_iff_two_dvd.mp (he₁ _ (Finset.mem_image_of_mem _ (proj_mem_S hm₁ v)) hneZ)) hdvd)
  · have hper := step_iter_minPeriod hmn hvS
    have hper2 := congrArg (proj m₂) hper
    rw [proj_step_iter (dvd_mul_left m₂ m₁)] at hper2
    have hdvd := minPeriod_dvd_of_iter_eq hm₂ (proj_mem_S hm₂ v) hper2
    rw [← orbit_card_eq_minPeriod hm₂ (proj_mem_S hm₂ v)] at hdvd
    rw [orbit_card_eq_minPeriod hmn hvS]
    have hneZ : orbit m₂ (proj m₂ v) ≠ Z := by
      intro hz
      have hmem := mem_orbit_self hm₂ (proj m₂ v)
      rw [hz, Finset.mem_singleton] at hmem
      exact hv2 hmem
    exact even_iff_two_dvd.mpr
      (dvd_trans (even_iff_two_dvd.mp (he₂ _ (Finset.mem_image_of_mem _ (proj_mem_S hm₂ v)) hneZ)) hdvd)

/-! ## General `n ≥ 1` bound -/

private lemma a_one : a 1 = 1 := by decide

private lemma good_prod_bound {n : ℕ} (hn : 1 ≤ n)
    (hgood : ∀ p ∈ n.primeFactors, p = 2 ∨ p % 5 = 1 ∨ p % 5 = 4) :
    n ≤ a n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn1
    · rw [a_one]
    · obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      let e := n.factorization p
      have he : 1 ≤ e := (hp.factorization_pos_of_dvd (by omega) hdvd)
      let r := n / p ^ e
      have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)) (pow_pos hp.pos e)
      have hnr : n = p ^ e * r := (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
      have hcop : (p ^ e).Coprime r :=
        (Nat.coprime_ordCompl hp (by omega : n ≠ 0)).pow_left e
      have hpe : p ^ e ≤ a (p ^ e) := by
        have hpm : p = 2 ∨ p % 5 = 1 ∨ p % 5 = 4 :=
          hgood p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩)
        rcases hpm with rfl | hpm
        · exact a_two_pow he
        · have hp2 : p ≠ 2 := by omega
          have hp5 : p ≠ 5 := by omega
          exact a_split_prime_pow hp hp2 hp5 hpm he
      have hr_le : r ≤ a r := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr_pos) with hr1 | hr1
        · rw [← hr1, a_one]
        · have hr_lt : r < n := by
            have hpe1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
            calc r < p ^ e * r := lt_mul_of_one_lt_left hr_pos hpe1
              _ = n := hnr.symm
          refine ih r hr_lt hr_pos fun q hq => hgood q ?_
          have hq_pr := (Nat.mem_primeFactors.mp hq).1
          have hq_dvd := (Nat.mem_primeFactors.mp hq).2.1
          exact Nat.mem_primeFactors.mpr ⟨hq_pr, dvd_trans hq_dvd ⟨p ^ e, by rw [hnr, mul_comm]⟩, by omega⟩
      have hcrt := crt_mul_le (pow_pos hp.pos e) hr_pos hcop
      rw [← hnr] at hcrt
      calc n = p ^ e * r := hnr
        _ ≤ a (p ^ e) * a r := Nat.mul_le_mul hpe hr_le
        _ ≤ a n := hcrt

private lemma bad_prod_bound {n : ℕ} (hn : 1 ≤ n)
    (hbad : ∀ p ∈ n.primeFactors, p ≠ 2 ∧ (p = 5 ∨ p % 5 = 2 ∨ p % 5 = 3)) :
    n + 1 ≤ 2 * a n ∧ ∀ C ∈ (S n).image (orbit n), C ≠ {(0, 0)} → Even C.card := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn1
    · refine ⟨by rw [a_one], ?_⟩
      intro C hC hC0
      exfalso
      apply hC0
      rcases Finset.mem_image.mp hC with ⟨v, hv, rfl⟩
      rw [show S 1 = {(0, 0)} by decide, Finset.mem_singleton] at hv
      subst hv
      exact zero_orbit_eq one_pos
    · obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      let e := n.factorization p
      have he : 1 ≤ e := hp.factorization_pos_of_dvd (by omega) hdvd
      let r := n / p ^ e
      have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)) (pow_pos hp.pos e)
      have hnr : n = p ^ e * r := (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
      have hcop : (p ^ e).Coprime r :=
        (Nat.coprime_ordCompl hp (by omega : n ≠ 0)).pow_left e
      have hpe : p ^ e + 1 ≤ 2 * a (p ^ e) ∧
          ∀ C ∈ (S (p ^ e)).image (orbit (p ^ e)), C ≠ {(0, 0)} → Even C.card := by
        have hpm := hbad p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩)
        rcases hpm with ⟨hp2, rfl | hpm⟩
        · exact a_five_pow he
        · have hp5 : p ≠ 5 := by omega
          exact a_nonsplit_prime_pow hp hp2 hp5 hpm he
      have hr : r + 1 ≤ 2 * a r ∧
          ∀ C ∈ (S r).image (orbit r), C ≠ {(0, 0)} → Even C.card := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr_pos) with hr1 | hr1
        · rw [← hr1]
          refine ⟨by rw [a_one], ?_⟩
          intro C hC hC0
          exfalso; apply hC0
          rcases Finset.mem_image.mp hC with ⟨v, hv, rfl⟩
          rw [show S 1 = {(0, 0)} by decide, Finset.mem_singleton] at hv
          subst hv; exact zero_orbit_eq one_pos
        · have hr_lt : r < n := by
            have hpe1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
            calc r < p ^ e * r := lt_mul_of_one_lt_left hr_pos hpe1
              _ = n := hnr.symm
          refine ih r hr_lt hr_pos fun q hq => hbad q ?_
          have hq_pr := (Nat.mem_primeFactors.mp hq).1
          have hq_dvd := (Nat.mem_primeFactors.mp hq).2.1
          exact Nat.mem_primeFactors.mpr ⟨hq_pr, dvd_trans hq_dvd ⟨p ^ e, by rw [hnr, mul_comm]⟩, by omega⟩
      have hcrt := crt_even_mul (pow_pos hp.pos e) hr_pos hcop hpe.2 hr.2
      rw [← hnr] at hcrt
      refine ⟨?_, hcrt.2⟩
      have hpe_pos : 1 ≤ p ^ e := pow_pos hp.pos e
      have ha_pe : 1 ≤ a (p ^ e) := by linarith [hpe.1, hpe_pos]
      have ha_r : 1 ≤ a r := by linarith [hr.1, hr_pos]
      have hmul_ineq : n + 1 ≤ 2 * (1 + (a (p ^ e) - 1) + (a r - 1) + 2 * (a (p ^ e) - 1) * (a r - 1)) := by
        zify [ha_pe, ha_r]
        have h1 : (p ^ e : ℤ) ≤ 2 * (a (p ^ e) : ℤ) - 1 := by
          have : (p ^ e : ℤ) + 1 ≤ 2 * (a (p ^ e) : ℤ) := by exact_mod_cast hpe.1
          omega
        have h2 : (r : ℤ) ≤ 2 * (a r : ℤ) - 1 := by
          have : (r : ℤ) + 1 ≤ 2 * (a r : ℤ) := by exact_mod_cast hr.1
          omega
        have hnrZ : (n : ℤ) = (p ^ e : ℤ) * (r : ℤ) := by exact_mod_cast hnr
        rw [hnrZ]
        nlinarith [show (0 : ℤ) ≤ (2 * (a (p ^ e) : ℤ) - 1) - (p ^ e : ℤ) by omega,
          show (0 : ℤ) ≤ (2 * (a r : ℤ) - 1) - (r : ℤ) by omega]
      exact hmul_ineq.trans (Nat.mul_le_mul_left 2 hcrt.1)

theorem main_proof : OMA.R_oeis_a015134_R1.H3 := by
  intro n hn
  let P_good := n.primeFactors.filter fun p => p = 2 ∨ p % 5 = 1 ∨ p % 5 = 4
  let P_bad := n.primeFactors.filter fun p => ¬ (p = 2 ∨ p % 5 = 1 ∨ p % 5 = 4)
  let m_good := ∏ p ∈ P_good, p ^ n.factorization p
  let m_bad := ∏ p ∈ P_bad, p ^ n.factorization p
  have hsplit : m_good * m_bad = n := by
    calc m_good * m_bad = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
          Finset.prod_filter_mul_prod_filter_not _ _ _
      _ = n := Nat.prod_factorization_pow_eq_self (by omega)
  have hgood_pos : 0 < m_good := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
  have hbad_pos : 0 < m_bad := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
  have hcop : m_good.Coprime m_bad := by
    refine Nat.coprime_prod_left_iff.mpr fun p hp => Nat.coprime_prod_right_iff.mpr fun q hq => ?_
    have hp_mem := Finset.mem_filter.mp hp
    have hq_mem := Finset.mem_filter.mp hq
    have hp_prime := Nat.prime_of_mem_primeFactors hp_mem.1
    have hq_prime := Nat.prime_of_mem_primeFactors hq_mem.1
    have hne : p ≠ q := by
      intro heq
      subst heq
      exact hq_mem.2 hp_mem.2
    exact (hp_prime.coprime_iff_not_dvd.mpr (fun hd =>
      hne ((Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hd))).pow _ _
  have hgood_pf : ∀ p ∈ m_good.primeFactors, p = 2 ∨ p % 5 = 1 ∨ p % 5 = 4 := by
    intro p hp
    have hmem := Nat.mem_primeFactors.mp hp
    have hp_dvd : p ∣ ∏ q ∈ P_good, q ^ n.factorization q := hmem.2.1
    obtain ⟨q, hq, hdvd⟩ := (Prime.dvd_finsetProd_iff hmem.1.prime _).mp hp_dvd
    have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hmem.1
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)).mp (hmem.1.dvd_of_dvd_pow hdvd)
    subst hqp
    exact (Finset.mem_filter.mp hq).2
  have hbad_pf : ∀ p ∈ m_bad.primeFactors, p ≠ 2 ∧ (p = 5 ∨ p % 5 = 2 ∨ p % 5 = 3) := by
    intro p hp
    have hmem := Nat.mem_primeFactors.mp hp
    have hp_dvd : p ∣ ∏ q ∈ P_bad, q ^ n.factorization q := hmem.2.1
    obtain ⟨q, hq, hdvd⟩ := (Prime.dvd_finsetProd_iff hmem.1.prime _).mp hp_dvd
    have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hmem.1
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)).mp (hmem.1.dvd_of_dvd_pow hdvd)
    subst hqp
    have hnot := (Finset.mem_filter.mp hq).2
    refine ⟨fun h2 => hnot (Or.inl h2), ?_⟩
    by_cases h5 : p = 5
    · exact Or.inl h5
    · have hpmod : p % 5 ≠ 0 := by
        intro hz
        have : 5 ∣ p := Nat.dvd_of_mod_eq_zero hz
        rcases hmem.1.eq_one_or_self_of_dvd 5 this with h | h <;> omega
      omega
  have hg := good_prod_bound hgood_pos hgood_pf
  have hb := (bad_prod_bound hbad_pos hbad_pf).1
  have hcrt := crt_mul_le hgood_pos hbad_pos hcop
  rw [hsplit] at hcrt
  have hnat : n + 1 ≤ 2 * a n := by
    calc n + 1 = m_good * m_bad + 1 := by rw [hsplit]
      _ ≤ m_good * (m_bad + 1) := by nlinarith
      _ ≤ a m_good * (2 * a m_bad) := Nat.mul_le_mul hg hb
      _ = 2 * (a m_good * a m_bad) := by ring
      _ ≤ 2 * a n := Nat.mul_le_mul_left 2 hcrt
  have hq : (n : ℚ) + 1 ≤ 2 * (a n : ℚ) := by exact_mod_cast hnat
  linarith

end OMA.P_oeis_a015134_R1_H3

theorem OMA.solution : OMA.R_oeis_a015134_R1.H3 :=
  OMA.P_oeis_a015134_R1_H3.main_proof
