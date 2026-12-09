import OMAReductions.R_mo_363012_R1
open OMA.S_mo_363012 Finset

private def twin (n : ℕ) : Prop := n.Prime ∧ (n+2).Prime
private instance (n : ℕ) : Decidable (twin n) := inferInstanceAs (Decidable (n.Prime ∧ (n+2).Prime))

private def wheel (ps : List ℕ) (k : ℕ) : Prop :=
  ps.all (fun p => decide ((6*k+5)%p ≠ 0 ∧ (6*k+7)%p ≠ 0)) = true
private instance (ps : List ℕ) (k : ℕ) : Decidable (wheel ps k) :=
  inferInstanceAs (Decidable (_ = true))

private def span (ps : List ℕ) (a n : ℕ) : ℕ := Nat.count (fun i => wheel ps (a+i)) n

private theorem span_le_span (ps : List ℕ) {a b n m : ℕ}
    (hab : a ≤ b) (hend : b+n ≤ a+m) : span ps b n ≤ span ps a m := by
  have e : a + (b-a) = b := by omega
  have e' : (b-a)+n ≤ m := by omega
  have h := Nat.count_monotone (fun i => wheel ps (a+i)) e'
  rw [Nat.count_add] at h
  simp only [← Nat.add_assoc, e] at h
  unfold span
  omega

private def valid (ps : List ℕ) (n b : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | a, d::ds => decide (span ps a (d+n-1) ≤ b) && valid ps n b (a+d) ds

private theorem valid_implies (ps : List ℕ) (n b : ℕ) (ds : List ℕ)
    (a x : ℕ) (h : valid ps n b a ds = true) (hlo : a ≤ x) (hhi : x < a+ds.sum) :
    span ps x n ≤ b := by
  induction ds generalizing a with
  | nil => simp at hhi; omega
  | cons d ds ih =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hx : x < a+d
    · exact (span_le_span ps hlo (by omega)).trans h.1
    · apply ih (a+d) h.2 (by omega)
      simp only [List.sum_cons] at hhi
      omega

private theorem period (ps : List ℕ) (W a n : ℕ) (hp : ∀ p ∈ ps, p ∣ W) :
    span ps a n = span ps (a%W) n := by
  have hw (i : ℕ) : wheel ps (a+i) ↔ wheel ps ((a%W)+i) := by
    simp only [wheel,List.all_eq_true,decide_eq_true_eq]
    apply forall_congr' (fun p => ?_)
    apply imp_congr_right
    intro hmem
    have hm : a%W ≡ a [MOD p] := Nat.mod_mod_of_dvd _ (hp p hmem)
    have he := ((hm.add_right i).mul_left 6)
    rw [(he.add_right 5 : _ % p = _ % p), (he.add_right 7 : _ % p = _ % p)]
  unfold span
  exact Nat.le_antisymm (Nat.count_mono_left (fun i _ => (hw i).mp))
    (Nat.count_mono_left (fun i _ => (hw i).mpr))

private theorem forbid {p z : ℕ} (p1 : p ≠ 1) (hz : z.Prime) (hp : p < z) : z % p ≠ 0 := by
  intro h
  have := (hz.dvd_iff_eq p1).mp (Nat.dvd_iff_mod_eq_zero.mpr h)
  omega

private theorem residue (z : ℕ) (hz : 17 < z) (ht : twin z) : z % 6 = 5 := by
  have a := forbid (p:=2) (by decide) ht.1 (by omega)
  have b := forbid (p:=3) (by decide) ht.1 (by omega)
  have c := forbid (p:=3) (by decide) ht.2 (by omega)
  have lt : z%6 < 6 := Nat.mod_lt _ (by decide)
  have e : (z%6)%2 = z%2 := Nat.mod_mod_of_dvd _ (by decide)
  have e' : (z%6)%3 = z%3 := Nat.mod_mod_of_dvd _ (by decide)
  have e'' : (z%6+2)%3 = (z+2)%3 := by
    simpa [Nat.ModEq] using (show z%6 ≡ z [MOD 3] from e').add_right 2
  have ar : (z%6)%2 ≠ 0 := by simpa only [e] using a
  have br : (z%6)%3 ≠ 0 := by simpa only [e'] using b
  have cr : (z%6+2)%3 ≠ 0 := by simpa only [e''] using c
  generalize z % 6 = r at ar br cr lt ⊢
  interval_cases r <;> simp_all

private def twins (x : ℕ) : Finset ℕ := (range (x+1)).filter twin

private theorem count_le (ps : List ℕ) (hp : ∀ p ∈ ps, 2 ≤ p ∧ p ≤ 17)
    (x y : ℕ) (hx : 17 < x) : pi2 (x+y) ≤ pi2 x + span ps ((x+1)/6) ((y+5)/6) := by
  let a := (x+1)/6
  let n := (y+5)/6
  have hsub : twins x ⊆ twins (x+y) := by
    intro z hz
    simp only [twins, mem_filter, mem_range] at hz ⊢
    exact ⟨by omega, hz.2⟩
  have bound : ((twins (x+y)) \ twins x).card ≤ ((range n).filter (fun j => wheel ps (a+j))).card := by
    apply card_le_card_of_injOn (fun z : ℕ => z/6-a)
    · intro z hz
      change z ∈ twins (x+y) \ twins x at hz
      simp only [mem_sdiff, twins, mem_filter, mem_range] at hz
      obtain ⟨⟨hzy, ht⟩, hzx⟩ := hz
      have hxz : x < z := by by_contra! h; exact hzx ⟨by omega,ht⟩
      have hr := residue z (by omega) ht
      have ha : a ≤ z/6 := by dsimp [a]; omega
      have hi : z/6 < a+n := by dsimp [a,n]; omega
      have e : 6 * (a + (z/6-a)) + 5 = z := by omega
      have e' : 6 * (a + (z/6-a)) + 7 = z+2 := by omega
      change z/6-a ∈ (range n).filter (fun j => wheel ps (a+j))
      simp only [mem_filter, mem_range, wheel, List.all_eq_true, decide_eq_true_eq]
      refine ⟨by omega, ?_⟩
      intro p hmem
      obtain ⟨hl,hu⟩ := hp p hmem
      rw [e,e']
      exact ⟨forbid (by omega) ht.1 (by omega), forbid (by omega) ht.2 (by omega)⟩
    · intro z hz t ht he
      change z ∈ twins (x+y) \ twins x at hz
      change t ∈ twins (x+y) \ twins x at ht
      simp only [mem_sdiff, twins, mem_filter, mem_range] at hz ht
      have hz1 : x < z := by by_contra! h; exact hz.2 ⟨by omega,hz.1.2⟩
      have ht1 : x < t := by by_contra! h; exact ht.2 ⟨by omega,ht.1.2⟩
      have rz := residue z (by omega) hz.1.2
      have rt := residue t (by omega) ht.1.2
      change z/6-a = t/6-a at he
      dsimp [a] at he
      omega
  rw [← Nat.count_eq_card_filter_range] at bound
  have split := card_sdiff_add_card_eq_card hsub
  change (twins (x+y)).card ≤ (twins x).card + span ps a n
  unfold span
  omega

private theorem pi2_mono : Monotone pi2 := by
  have e (x : ℕ) : pi2 x = Nat.count twin (x+1) := (Nat.count_eq_card_filter_range twin (x+1)).symm
  intro x y h
  rw [e,e]
  exact Nat.count_monotone twin (by omega)

private def trial (p d : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => if p < d*d then true else decide (p % d ≠ 0) && trial p (d+1) k

private theorem trial_ok (p d k : ℕ) : trial p d k = true ↔
    ∀ m : ℕ, d ≤ m → m < d+k → m*m ≤ p → p % m ≠ 0 := by
  induction k generalizing d with
  | zero =>
    simp only [trial, Nat.add_zero, true_iff]
    intro m hm hn
    omega
  | succ k ih =>
    simp only [trial]
    split
    · rename_i h
      constructor
      · intro _ m hm _ hs
        exact False.elim ((not_le_of_gt h) (le_trans (Nat.mul_le_mul hm hm) hs))
      · intro _
        rfl
    · rename_i h
      rw [Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ⟨hd, hr⟩ m hm hk hs
        by_cases he : m = d
        · simpa only [he] using hd
        · exact hr m (by omega) (by omega) hs
      · intro ha
        exact ⟨ha d (by omega) (by omega) (by omega),
          fun m hm hk hs => ha m (by omega) (by omega) hs⟩

private def fp (p : ℕ) : Prop := 2 ≤ p ∧ trial p 2 178 = true
private instance (p : ℕ) : Decidable (fp p) :=
  inferInstanceAs (Decidable (2 ≤ p ∧ trial p 2 178 = true))

private theorem fp_ok {p : ℕ} (h : p < 32400) : fp p ↔ p.Prime := by
  unfold fp
  rw [Nat.prime_def_le_sqrt, trial_ok]
  constructor
  · rintro ⟨hp, ht⟩
    refine ⟨hp, fun m hm hs hd => ?_⟩
    have he : m*m ≤ p := Nat.le_sqrt.mp hs
    have hb : m < 2+178 := by
      by_contra hn
      have hh := Nat.mul_le_mul (show 180 ≤ m by omega) (show 180 ≤ m by omega)
      omega
    exact ht m hm hb he (Nat.dvd_iff_mod_eq_zero.mp hd)
  · rintro ⟨hp, ht⟩
    exact ⟨hp, fun m hm _ hs hd => ht m hm (Nat.le_sqrt.mpr hs) (Nat.dvd_iff_mod_eq_zero.mpr hd)⟩

private def twinFast (z : ℕ) : Prop := fp z ∧ fp (z+2)
private instance (z : ℕ) : Decidable (twinFast z) := inferInstanceAs (Decidable (fp z ∧ fp (z+2)))
private def piFast (x : ℕ) : ℕ := Nat.count twinFast (x+1)
private theorem piFast_eq (x : ℕ) (hx : x ≤ 407) : piFast x = pi2 x := by
  change Nat.count twinFast (x+1) = ((Finset.range (x+1)).filter twin).card
  rw [← Nat.count_eq_card_filter_range]
  refine Nat.le_antisymm (Nat.count_mono_left fun z hz => ?_) (Nat.count_mono_left fun z hz => ?_)
  · exact (and_congr (fp_ok (by omega)) (fp_ok (by omega))).mp
  · exact (and_congr (fp_ok (by omega)) (fp_ok (by omega))).mpr

private theorem small_transfer (y : ℕ) (hy : y ≤ 390)
    (h : ∀ i : Fin 18, piFast (i.val+y) ≤ piFast i.val + piFast y + 1)
    (x : ℕ) (hx : x < 18) : pi2 (x+y) ≤ pi2 x + pi2 y + 1 := by
  have j := h ⟨x,hx⟩
  change piFast (x+y) ≤ piFast x + piFast y + 1 at j
  simpa only [piFast_eq (x+y) (by omega), piFast_eq x (by omega), piFast_eq y (by omega)] using j

private theorem noChange (l y h : ℕ) (hy : h ≤ 390) (hle : l ≤ y) (hge : y ≤ h)
    (he : piFast l = piFast h) : pi2 y = pi2 h := by
  rw [piFast_eq l (by omega), piFast_eq h (by omega)] at he
  exact Nat.le_antisymm (pi2_mono hge) (he ▸ pi2_mono hle)

private theorem wheelMod (ps : List ℕ) (W a j : ℕ) (hp : ∀ p ∈ ps, p ∣ W) :
    wheel ps (a+j) ↔ wheel ps ((a%W)+j) := by
  simp only [wheel,List.all_eq_true,decide_eq_true_eq]
  apply forall_congr' (fun p => ?_)
  apply imp_congr_right
  intro hmem
  have hm : a%W ≡ a [MOD p] := Nat.mod_mod_of_dvd _ (hp p hmem)
  have he := ((hm.add_right j).mul_left 6)
  rw [(he.add_right 5 : _ % p = _ % p), (he.add_right 7 : _ % p = _ % p)]

private theorem wheel_conjoin (ps : List ℕ) (a : ℕ) :
    wheel (17::ps) a ↔ wheel [17] a ∧ wheel ps a := by
  simp [wheel, Bool.and_eq_true, decide_eq_true_eq]

private theorem strip (ps : List ℕ) (a n : ℕ) :
    span (17::ps) a n ≤ span ps a n :=
  Nat.count_mono_left (fun j _ h => ((wheel_conjoin ps (a+j)).mp h).2)

private theorem strip_strict (ps : List ℕ) (a n j b : ℕ) (hb : span ps a n ≤ b+1)
    (hj : j < n) (hp : wheel ps (a+j)) (hq : ¬wheel [17] (a+j)) : span (17::ps) a n ≤ b := by
  let S := (Finset.range n).filter fun k => wheel ps (a+k)
  let T := (Finset.range n).filter fun k => wheel (17::ps) (a+k)
  have hm : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hp⟩
  have hsub : T ⊆ S.erase j := by
    intro k hk
    have hk0 := Finset.mem_filter.mp hk
    have hk1 := (wheel_conjoin ps (a+k)).mp hk0.2
    apply Finset.mem_erase.mpr
    exact ⟨fun h => hq (h ▸ hk1.1), Finset.mem_filter.mpr ⟨hk0.1,hk1.2⟩⟩
  have he : T.card ≤ (S.erase j).card := Finset.card_le_card hsub
  have hf : span (17::ps) a n = T.card := Nat.count_eq_card_filter_range _ _
  have hg : span ps a n = S.card := Nat.count_eq_card_filter_range _ _
  rw [Finset.card_erase_of_mem hm, ←hf, ←hg] at he
  omega

private inductive Cell where
  | keep (width : ℕ)
  | cut (offsets : List ℕ)

private def width : Cell → ℕ
  | .keep d => d
  | .cut _ => 1

private def lossCert (ps : List ℕ) (n r : ℕ) (xs : List ℕ) : Prop :=
  ∀ t : Fin 17, let j := xs.getD t.val n
    j < n ∧ wheel ps (r+j) ∧ ¬wheel [17] (t.val+j)
private instance (ps : List ℕ) (n r : ℕ) (xs : List ℕ) : Decidable (lossCert ps n r xs) :=
  inferInstanceAs (Decidable (∀ t : Fin 17, let j := xs.getD t.val n
    j < n ∧ wheel ps (r+j) ∧ ¬wheel [17] (t.val+j)))

private def refineOk (ps : List ℕ) (n cap : ℕ) : ℕ → List Cell → Bool
  | _, [] => true
  | a, .keep d :: rest => decide (span ps a (d+n-1) ≤ cap) && refineOk ps n cap (a+d) rest
  | a, .cut js :: rest => decide (span ps a n ≤ cap+1 ∧ lossCert ps n a js) && refineOk ps n cap (a+1) rest

private theorem refine_bound (ps : List ℕ) (W n cap : ℕ) (pdiv : ∀ p ∈ ps, p ∣ W)
    (cells : List Cell) (r a : ℕ) (h : refineOk ps n cap r cells = true)
    (hlo : r ≤ a%W) (hhi : a%W < r+(cells.map width).sum) : span (17::ps) a n ≤ cap := by
  have hp := period ps W a n pdiv
  induction cells generalizing r with
  | nil => simp at hhi; omega
  | cons c cs ih =>
    cases c with
    | keep d =>
      simp only [refineOk, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [List.map_cons, List.sum_cons, width] at hhi
      by_cases hk : a%W < r+d
      · have hb := span_le_span ps hlo (by omega : a%W+n ≤ r+(d+n-1))
        exact (strip ps a n).trans (hp.symm ▸ (hb.trans h.1))
      · exact ih (r+d) h.2 (by omega) (by omega)
    | cut js =>
      simp only [refineOk, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [List.map_cons, List.sum_cons, width] at hhi
      by_cases hk : a%W = r
      · let t : Fin 17 := ⟨a%17, Nat.mod_lt _ (by decide)⟩
        obtain ⟨hj,hj0,hj1⟩ := h.1.2 t
        let j := js.getD t.val n
        have hspan : span ps a n ≤ cap+1 := by rw [hp,hk]; exact h.1.1
        apply strip_strict ps a n j cap hspan hj
        · apply (wheelMod ps W a j pdiv).mpr
          rw [hk]
          exact hj0
        · exact fun hz => hj1 ((wheelMod [17] 17 a j (by simp)).mp hz)
      · exact ih (r+1) h.2 (by omega) (by omega)

private def covers_2_0 : List ℕ := [1]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_2_0 : valid [] 1 1 0 covers_2_0 = true := by decide +kernel
private theorem length_2_0 : 0 + covers_2_0.sum = 1 := by decide +kernel

private theorem case_2 (a : ℕ) (ha : a < 1) : span [] a 1 ≤ 1 := by
  exact valid_implies [] 1 1 covers_2_0 0 a check_2_0 (by omega) (by rw [length_2_0]; omega)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
private theorem small_2 : ∀ i : Fin 18, piFast (i.val+2) ≤ piFast i.val + piFast 2+1 := by
  decide +kernel
private theorem upper_2 (x : ℕ) : pi2 (x+2) ≤ pi2 x + pi2 2+1 := by
  by_cases hx : x < 18
  · exact small_transfer 2 (by decide) small_2 x hx
  · have hb := count_le [] (by simp <;> omega) x 2 (by omega)
    change pi2 (x+2) ≤ pi2 x + span [] ((x+1)/6) 1 at hb
    have hp : ∀ p ∈ ([] : List ℕ), p ∣ 1 := by simp <;> omega
    have he := period [] 1 ((x+1)/6) 1 hp
    rw [he] at hb
    have hc := case_2 (((x+1)/6)%1) (Nat.mod_lt _ (by decide))
    have hd : piFast 2+1 = 1 := by decide +kernel
    rw [piFast_eq 2 (by decide)] at hd
    omega

private def covers_4_0 : List ℕ := [1]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_4_0 : valid [] 1 2 0 covers_4_0 = true := by decide +kernel
private theorem length_4_0 : 0 + covers_4_0.sum = 1 := by decide +kernel

private theorem case_4 (a : ℕ) (ha : a < 1) : span [] a 1 ≤ 2 := by
  exact valid_implies [] 1 2 covers_4_0 0 a check_4_0 (by omega) (by rw [length_4_0]; omega)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
private theorem small_4 : ∀ i : Fin 18, piFast (i.val+4) ≤ piFast i.val + piFast 4+1 := by
  decide +kernel
private theorem upper_4 (x : ℕ) : pi2 (x+4) ≤ pi2 x + pi2 4+1 := by
  by_cases hx : x < 18
  · exact small_transfer 4 (by decide) small_4 x hx
  · have hb := count_le [] (by simp <;> omega) x 4 (by omega)
    change pi2 (x+4) ≤ pi2 x + span [] ((x+1)/6) 1 at hb
    have hp : ∀ p ∈ ([] : List ℕ), p ∣ 1 := by simp <;> omega
    have he := period [] 1 ((x+1)/6) 1 hp
    rw [he] at hb
    have hc := case_4 (((x+1)/6)%1) (Nat.mod_lt _ (by decide))
    have hd : piFast 4+1 = 2 := by decide +kernel
    rw [piFast_eq 4 (by decide)] at hd
    omega

private def covers_10_0 : List ℕ := [1]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_10_0 : valid [] 2 3 0 covers_10_0 = true := by decide +kernel
private theorem length_10_0 : 0 + covers_10_0.sum = 1 := by decide +kernel

private theorem case_10 (a : ℕ) (ha : a < 1) : span [] a 2 ≤ 3 := by
  exact valid_implies [] 2 3 covers_10_0 0 a check_10_0 (by omega) (by rw [length_10_0]; omega)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
private theorem small_10 : ∀ i : Fin 18, piFast (i.val+10) ≤ piFast i.val + piFast 10+1 := by
  decide +kernel
private theorem upper_10 (x : ℕ) : pi2 (x+10) ≤ pi2 x + pi2 10+1 := by
  by_cases hx : x < 18
  · exact small_transfer 10 (by decide) small_10 x hx
  · have hb := count_le [] (by simp <;> omega) x 10 (by omega)
    change pi2 (x+10) ≤ pi2 x + span [] ((x+1)/6) 2 at hb
    have hp : ∀ p ∈ ([] : List ℕ), p ∣ 1 := by simp <;> omega
    have he := period [] 1 ((x+1)/6) 2 hp
    rw [he] at hb
    have hc := case_10 (((x+1)/6)%1) (Nat.mod_lt _ (by decide))
    have hd : piFast 10+1 = 3 := by decide +kernel
    rw [piFast_eq 10 (by decide)] at hd
    omega

private def covers_16_0 : List ℕ := [1]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_16_0 : valid [] 3 4 0 covers_16_0 = true := by decide +kernel
private theorem length_16_0 : 0 + covers_16_0.sum = 1 := by decide +kernel

private theorem case_16 (a : ℕ) (ha : a < 1) : span [] a 3 ≤ 4 := by
  exact valid_implies [] 3 4 covers_16_0 0 a check_16_0 (by omega) (by rw [length_16_0]; omega)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
private theorem small_16 : ∀ i : Fin 18, piFast (i.val+16) ≤ piFast i.val + piFast 16+1 := by
  decide +kernel
private theorem upper_16 (x : ℕ) : pi2 (x+16) ≤ pi2 x + pi2 16+1 := by
  by_cases hx : x < 18
  · exact small_transfer 16 (by decide) small_16 x hx
  · have hb := count_le [] (by simp <;> omega) x 16 (by omega)
    change pi2 (x+16) ≤ pi2 x + span [] ((x+1)/6) 3 at hb
    have hp : ∀ p ∈ ([] : List ℕ), p ∣ 1 := by simp <;> omega
    have he := period [] 1 ((x+1)/6) 3 hp
    rw [he] at hb
    have hc := case_16 (((x+1)/6)%1) (Nat.mod_lt _ (by decide))
    have hd : piFast 16+1 = 4 := by decide +kernel
    rw [piFast_eq 16 (by decide)] at hd
    omega

private def covers_28_0 : List ℕ := [1]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_28_0 : valid [] 5 5 0 covers_28_0 = true := by decide +kernel
private theorem length_28_0 : 0 + covers_28_0.sum = 1 := by decide +kernel

private theorem case_28 (a : ℕ) (ha : a < 1) : span [] a 5 ≤ 5 := by
  exact valid_implies [] 5 5 covers_28_0 0 a check_28_0 (by omega) (by rw [length_28_0]; omega)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
private theorem small_28 : ∀ i : Fin 18, piFast (i.val+28) ≤ piFast i.val + piFast 28+1 := by
  decide +kernel
private theorem upper_28 (x : ℕ) : pi2 (x+28) ≤ pi2 x + pi2 28+1 := by
  by_cases hx : x < 18
  · exact small_transfer 28 (by decide) small_28 x hx
  · have hb := count_le [] (by simp <;> omega) x 28 (by omega)
    change pi2 (x+28) ≤ pi2 x + span [] ((x+1)/6) 5 at hb
    have hp : ∀ p ∈ ([] : List ℕ), p ∣ 1 := by simp <;> omega
    have he := period [] 1 ((x+1)/6) 5 hp
    rw [he] at hb
    have hc := case_28 (((x+1)/6)%1) (Nat.mod_lt _ (by decide))
    have hd : piFast 28+1 = 5 := by decide +kernel
    rw [piFast_eq 28 (by decide)] at hd
    omega

private def covers_40_0 : List ℕ := [5]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_40_0 : valid [5] 7 6 0 covers_40_0 = true := by decide +kernel
private theorem length_40_0 : 0 + covers_40_0.sum = 5 := by decide +kernel

private theorem case_40 (a : ℕ) (ha : a < 5) : span [5] a 7 ≤ 6 := by
  exact valid_implies [5] 7 6 covers_40_0 0 a check_40_0 (by omega) (by rw [length_40_0]; omega)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
private theorem small_40 : ∀ i : Fin 18, piFast (i.val+40) ≤ piFast i.val + piFast 40+1 := by
  decide +kernel
private theorem upper_40 (x : ℕ) : pi2 (x+40) ≤ pi2 x + pi2 40+1 := by
  by_cases hx : x < 18
  · exact small_transfer 40 (by decide) small_40 x hx
  · have hb := count_le [5] (by simp <;> omega) x 40 (by omega)
    change pi2 (x+40) ≤ pi2 x + span [5] ((x+1)/6) 7 at hb
    have hp : ∀ p ∈ ([5] : List ℕ), p ∣ 5 := by simp <;> omega
    have he := period [5] 5 ((x+1)/6) 7 hp
    rw [he] at hb
    have hc := case_40 (((x+1)/6)%5) (Nat.mod_lt _ (by decide))
    have hd : piFast 40+1 = 6 := by decide +kernel
    rw [piFast_eq 40 (by decide)] at hd
    omega

private def covers_58_0 : List ℕ := [3, 2]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_58_0 : valid [5] 10 7 0 covers_58_0 = true := by decide +kernel
private theorem length_58_0 : 0 + covers_58_0.sum = 5 := by decide +kernel

private theorem case_58 (a : ℕ) (ha : a < 5) : span [5] a 10 ≤ 7 := by
  exact valid_implies [5] 10 7 covers_58_0 0 a check_58_0 (by omega) (by rw [length_58_0]; omega)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
private theorem small_58 : ∀ i : Fin 18, piFast (i.val+58) ≤ piFast i.val + piFast 58+1 := by
  decide +kernel
private theorem upper_58 (x : ℕ) : pi2 (x+58) ≤ pi2 x + pi2 58+1 := by
  by_cases hx : x < 18
  · exact small_transfer 58 (by decide) small_58 x hx
  · have hb := count_le [5] (by simp <;> omega) x 58 (by omega)
    change pi2 (x+58) ≤ pi2 x + span [5] ((x+1)/6) 10 at hb
    have hp : ∀ p ∈ ([5] : List ℕ), p ∣ 5 := by simp <;> omega
    have he := period [5] 5 ((x+1)/6) 10 hp
    rw [he] at hb
    have hc := case_58 (((x+1)/6)%5) (Nat.mod_lt _ (by decide))
    have hd : piFast 58+1 = 7 := by decide +kernel
    rw [piFast_eq 58 (by decide)] at hd
    omega

private def covers_70_0 : List ℕ := [3, 2]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_70_0 : valid [5] 12 8 0 covers_70_0 = true := by decide +kernel
private theorem length_70_0 : 0 + covers_70_0.sum = 5 := by decide +kernel

private theorem case_70 (a : ℕ) (ha : a < 5) : span [5] a 12 ≤ 8 := by
  exact valid_implies [5] 12 8 covers_70_0 0 a check_70_0 (by omega) (by rw [length_70_0]; omega)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
private theorem small_70 : ∀ i : Fin 18, piFast (i.val+70) ≤ piFast i.val + piFast 70+1 := by
  decide +kernel
private theorem upper_70 (x : ℕ) : pi2 (x+70) ≤ pi2 x + pi2 70+1 := by
  by_cases hx : x < 18
  · exact small_transfer 70 (by decide) small_70 x hx
  · have hb := count_le [5] (by simp <;> omega) x 70 (by omega)
    change pi2 (x+70) ≤ pi2 x + span [5] ((x+1)/6) 12 at hb
    have hp : ∀ p ∈ ([5] : List ℕ), p ∣ 5 := by simp <;> omega
    have he := period [5] 5 ((x+1)/6) 12 hp
    rw [he] at hb
    have hc := case_70 (((x+1)/6)%5) (Nat.mod_lt _ (by decide))
    have hd : piFast 70+1 = 8 := by decide +kernel
    rw [piFast_eq 70 (by decide)] at hd
    omega

private def covers_100_0 : List ℕ := [8, 8, 4, 3, 2, 3, 2, 5]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_100_0 : valid [5, 7] 17 9 0 covers_100_0 = true := by decide +kernel
private theorem length_100_0 : 0 + covers_100_0.sum = 35 := by decide +kernel

private theorem case_100 (a : ℕ) (ha : a < 35) : span [5, 7] a 17 ≤ 9 := by
  exact valid_implies [5, 7] 17 9 covers_100_0 0 a check_100_0 (by omega) (by rw [length_100_0]; omega)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
private theorem small_100 : ∀ i : Fin 18, piFast (i.val+100) ≤ piFast i.val + piFast 100+1 := by
  decide +kernel
private theorem upper_100 (x : ℕ) : pi2 (x+100) ≤ pi2 x + pi2 100+1 := by
  by_cases hx : x < 18
  · exact small_transfer 100 (by decide) small_100 x hx
  · have hb := count_le [5, 7] (by simp <;> omega) x 100 (by omega)
    change pi2 (x+100) ≤ pi2 x + span [5, 7] ((x+1)/6) 17 at hb
    have hp : ∀ p ∈ ([5, 7] : List ℕ), p ∣ 35 := by simp <;> omega
    have he := period [5, 7] 35 ((x+1)/6) 17 hp
    rw [he] at hb
    have hc := case_100 (((x+1)/6)%35) (Nat.mod_lt _ (by decide))
    have hd : piFast 100+1 = 9 := by decide +kernel
    rw [piFast_eq 100 (by decide)] at hd
    omega

private def covers_106_0 : List ℕ := [10, 9, 5, 3, 2, 5, 1]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_106_0 : valid [5, 7] 18 10 0 covers_106_0 = true := by decide +kernel
private theorem length_106_0 : 0 + covers_106_0.sum = 35 := by decide +kernel

private theorem case_106 (a : ℕ) (ha : a < 35) : span [5, 7] a 18 ≤ 10 := by
  exact valid_implies [5, 7] 18 10 covers_106_0 0 a check_106_0 (by omega) (by rw [length_106_0]; omega)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
private theorem small_106 : ∀ i : Fin 18, piFast (i.val+106) ≤ piFast i.val + piFast 106+1 := by
  decide +kernel
private theorem upper_106 (x : ℕ) : pi2 (x+106) ≤ pi2 x + pi2 106+1 := by
  by_cases hx : x < 18
  · exact small_transfer 106 (by decide) small_106 x hx
  · have hb := count_le [5, 7] (by simp <;> omega) x 106 (by omega)
    change pi2 (x+106) ≤ pi2 x + span [5, 7] ((x+1)/6) 18 at hb
    have hp : ∀ p ∈ ([5, 7] : List ℕ), p ∣ 35 := by simp <;> omega
    have he := period [5, 7] 35 ((x+1)/6) 18 hp
    rw [he] at hb
    have hc := case_106 (((x+1)/6)%35) (Nat.mod_lt _ (by decide))
    have hd : piFast 106+1 = 10 := by decide +kernel
    rw [piFast_eq 106 (by decide)] at hd
    omega

private def covers_136_0 : List ℕ := [9, 6, 7, 7, 11, 14, 10, 8, 8, 7, 7, 11, 14, 15, 11, 12, 12, 11, 12, 12, 11, 12, 13, 12, 15, 7, 6, 9, 8, 7, 11, 14, 10, 6, 7, 7, 8, 7, 6, 5]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_136_0 : valid [5, 7, 11] 23 11 0 covers_136_0 = true := by decide +kernel
private theorem length_136_0 : 0 + covers_136_0.sum = 385 := by decide +kernel

private theorem case_136 (a : ℕ) (ha : a < 385) : span [5, 7, 11] a 23 ≤ 11 := by
  exact valid_implies [5, 7, 11] 23 11 covers_136_0 0 a check_136_0 (by omega) (by rw [length_136_0]; omega)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
private theorem small_136 : ∀ i : Fin 18, piFast (i.val+136) ≤ piFast i.val + piFast 136+1 := by
  decide +kernel
private theorem upper_136 (x : ℕ) : pi2 (x+136) ≤ pi2 x + pi2 136+1 := by
  by_cases hx : x < 18
  · exact small_transfer 136 (by decide) small_136 x hx
  · have hb := count_le [5, 7, 11] (by simp <;> omega) x 136 (by omega)
    change pi2 (x+136) ≤ pi2 x + span [5, 7, 11] ((x+1)/6) 23 at hb
    have hp : ∀ p ∈ ([5, 7, 11] : List ℕ), p ∣ 385 := by simp <;> omega
    have he := period [5, 7, 11] 385 ((x+1)/6) 23 hp
    rw [he] at hb
    have hc := case_136 (((x+1)/6)%385) (Nat.mod_lt _ (by decide))
    have hd : piFast 136+1 = 11 := by decide +kernel
    rw [piFast_eq 136 (by decide)] at hd
    omega

private def covers_148_0 : List ℕ := [8, 7, 7, 11, 14, 15, 8, 8, 7, 7, 11, 14, 16, 12, 12, 11, 12, 12, 11, 14, 15, 13, 13, 14, 8, 8, 9, 11, 14, 13, 8, 7, 7, 10, 10, 8]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_148_0 : valid [5, 7, 11] 25 12 0 covers_148_0 = true := by decide +kernel
private theorem length_148_0 : 0 + covers_148_0.sum = 385 := by decide +kernel

private theorem case_148 (a : ℕ) (ha : a < 385) : span [5, 7, 11] a 25 ≤ 12 := by
  exact valid_implies [5, 7, 11] 25 12 covers_148_0 0 a check_148_0 (by omega) (by rw [length_148_0]; omega)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
private theorem small_148 : ∀ i : Fin 18, piFast (i.val+148) ≤ piFast i.val + piFast 148+1 := by
  decide +kernel
private theorem upper_148 (x : ℕ) : pi2 (x+148) ≤ pi2 x + pi2 148+1 := by
  by_cases hx : x < 18
  · exact small_transfer 148 (by decide) small_148 x hx
  · have hb := count_le [5, 7, 11] (by simp <;> omega) x 148 (by omega)
    change pi2 (x+148) ≤ pi2 x + span [5, 7, 11] ((x+1)/6) 25 at hb
    have hp : ∀ p ∈ ([5, 7, 11] : List ℕ), p ∣ 385 := by simp <;> omega
    have he := period [5, 7, 11] 385 ((x+1)/6) 25 hp
    rw [he] at hb
    have hc := case_148 (((x+1)/6)%385) (Nat.mod_lt _ (by decide))
    have hd : piFast 148+1 = 12 := by decide +kernel
    rw [piFast_eq 148 (by decide)] at hd
    omega

private def covers_178_0 : List ℕ := [7, 8, 7, 8, 10, 12, 11, 7, 5, 5, 7, 11, 10, 12, 15, 8, 14, 11, 10, 9, 11, 14, 8, 18, 12, 12, 6, 7, 7, 6, 7, 8, 12, 10, 12, 6, 5, 7, 7, 10, 6, 7]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_178_0 : valid [5, 7, 11] 30 13 0 covers_178_0 = true := by decide +kernel
private theorem length_178_0 : 0 + covers_178_0.sum = 385 := by decide +kernel

private theorem case_178 (a : ℕ) (ha : a < 385) : span [5, 7, 11] a 30 ≤ 13 := by
  exact valid_implies [5, 7, 11] 30 13 covers_178_0 0 a check_178_0 (by omega) (by rw [length_178_0]; omega)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
private theorem small_178 : ∀ i : Fin 18, piFast (i.val+178) ≤ piFast i.val + piFast 178+1 := by
  decide +kernel
private theorem upper_178 (x : ℕ) : pi2 (x+178) ≤ pi2 x + pi2 178+1 := by
  by_cases hx : x < 18
  · exact small_transfer 178 (by decide) small_178 x hx
  · have hb := count_le [5, 7, 11] (by simp <;> omega) x 178 (by omega)
    change pi2 (x+178) ≤ pi2 x + span [5, 7, 11] ((x+1)/6) 30 at hb
    have hp : ∀ p ∈ ([5, 7, 11] : List ℕ), p ∣ 385 := by simp <;> omega
    have he := period [5, 7, 11] 385 ((x+1)/6) 30 hp
    rw [he] at hb
    have hc := case_178 (((x+1)/6)%385) (Nat.mod_lt _ (by decide))
    have hd : piFast 178+1 = 13 := by decide +kernel
    rw [piFast_eq 178 (by decide)] at hd
    omega

private def covers_190_0 : List ℕ := [6, 7, 13, 9, 10, 11, 7, 7, 5, 8, 13, 10, 12, 18, 7, 17, 13, 10, 13, 14, 8, 18, 12, 12, 11, 9, 6, 7, 13, 10, 9, 11, 7, 5, 8, 7, 8, 7, 7]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_190_0 : valid [5, 7, 11] 32 14 0 covers_190_0 = true := by decide +kernel
private theorem length_190_0 : 0 + covers_190_0.sum = 385 := by decide +kernel

private theorem case_190 (a : ℕ) (ha : a < 385) : span [5, 7, 11] a 32 ≤ 14 := by
  exact valid_implies [5, 7, 11] 32 14 covers_190_0 0 a check_190_0 (by omega) (by rw [length_190_0]; omega)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
private theorem small_190 : ∀ i : Fin 18, piFast (i.val+190) ≤ piFast i.val + piFast 190+1 := by
  decide +kernel
private theorem upper_190 (x : ℕ) : pi2 (x+190) ≤ pi2 x + pi2 190+1 := by
  by_cases hx : x < 18
  · exact small_transfer 190 (by decide) small_190 x hx
  · have hb := count_le [5, 7, 11] (by simp <;> omega) x 190 (by omega)
    change pi2 (x+190) ≤ pi2 x + span [5, 7, 11] ((x+1)/6) 32 at hb
    have hp : ∀ p ∈ ([5, 7, 11] : List ℕ), p ∣ 385 := by simp <;> omega
    have he := period [5, 7, 11] 385 ((x+1)/6) 32 hp
    rw [he] at hb
    have hc := case_190 (((x+1)/6)%385) (Nat.mod_lt _ (by decide))
    have hd : piFast 190+1 = 14 := by decide +kernel
    rw [piFast_eq 190 (by decide)] at hd
    omega

private def covers_196_0 : List ℕ := [4, 3, 5, 7, 6, 5, 4, 1]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_196_0 : valid [5, 7] 33 15 0 covers_196_0 = true := by decide +kernel
private theorem length_196_0 : 0 + covers_196_0.sum = 35 := by decide +kernel

private theorem case_196 (a : ℕ) (ha : a < 35) : span [5, 7] a 33 ≤ 15 := by
  exact valid_implies [5, 7] 33 15 covers_196_0 0 a check_196_0 (by omega) (by rw [length_196_0]; omega)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
private theorem small_196 : ∀ i : Fin 18, piFast (i.val+196) ≤ piFast i.val + piFast 196+1 := by
  decide +kernel
private theorem upper_196 (x : ℕ) : pi2 (x+196) ≤ pi2 x + pi2 196+1 := by
  by_cases hx : x < 18
  · exact small_transfer 196 (by decide) small_196 x hx
  · have hb := count_le [5, 7] (by simp <;> omega) x 196 (by omega)
    change pi2 (x+196) ≤ pi2 x + span [5, 7] ((x+1)/6) 33 at hb
    have hp : ∀ p ∈ ([5, 7] : List ℕ), p ∣ 35 := by simp <;> omega
    have he := period [5, 7] 35 ((x+1)/6) 33 hp
    rw [he] at hb
    have hc := case_196 (((x+1)/6)%35) (Nat.mod_lt _ (by decide))
    have hd : piFast 196+1 = 15 := by decide +kernel
    rw [piFast_eq 196 (by decide)] at hd
    omega

private def covers_226_0 : List ℕ := [7, 13, 9, 6, 9, 11, 7, 3, 4, 3, 7, 11, 10, 9, 18, 8, 7, 13, 12, 7, 8, 18, 9, 5, 16, 14, 8, 15, 7, 3, 3, 4, 5, 11, 10, 7, 7, 11, 7, 5, 5, 5, 8, 7, 5, 3, 5]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_226_0 : valid [5, 7, 11] 38 16 0 covers_226_0 = true := by decide +kernel
private theorem length_226_0 : 0 + covers_226_0.sum = 385 := by decide +kernel

private theorem case_226 (a : ℕ) (ha : a < 385) : span [5, 7, 11] a 38 ≤ 16 := by
  exact valid_implies [5, 7, 11] 38 16 covers_226_0 0 a check_226_0 (by omega) (by rw [length_226_0]; omega)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
private theorem small_226 : ∀ i : Fin 18, piFast (i.val+226) ≤ piFast i.val + piFast 226+1 := by
  decide +kernel
private theorem upper_226 (x : ℕ) : pi2 (x+226) ≤ pi2 x + pi2 226+1 := by
  by_cases hx : x < 18
  · exact small_transfer 226 (by decide) small_226 x hx
  · have hb := count_le [5, 7, 11] (by simp <;> omega) x 226 (by omega)
    change pi2 (x+226) ≤ pi2 x + span [5, 7, 11] ((x+1)/6) 38 at hb
    have hp : ∀ p ∈ ([5, 7, 11] : List ℕ), p ∣ 385 := by simp <;> omega
    have he := period [5, 7, 11] 385 ((x+1)/6) 38 hp
    rw [he] at hb
    have hc := case_226 (((x+1)/6)%385) (Nat.mod_lt _ (by decide))
    have hd : piFast 226+1 = 16 := by decide +kernel
    rw [piFast_eq 226 (by decide)] at hd
    omega

private def covers_238_0 : List ℕ := [7, 13, 10, 10, 15, 7, 3, 5, 7, 16, 9, 15, 16, 7, 13, 15, 7, 13, 15, 7, 13, 17, 7, 11, 14, 6, 4, 5, 13, 12, 8, 13, 9, 6, 7, 8, 10, 5, 5, 2]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_238_0 : valid [5, 7, 11] 40 17 0 covers_238_0 = true := by decide +kernel
private theorem length_238_0 : 0 + covers_238_0.sum = 385 := by decide +kernel

private theorem case_238 (a : ℕ) (ha : a < 385) : span [5, 7, 11] a 40 ≤ 17 := by
  exact valid_implies [5, 7, 11] 40 17 covers_238_0 0 a check_238_0 (by omega) (by rw [length_238_0]; omega)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
private theorem small_238 : ∀ i : Fin 18, piFast (i.val+238) ≤ piFast i.val + piFast 238+1 := by
  decide +kernel
private theorem upper_238 (x : ℕ) : pi2 (x+238) ≤ pi2 x + pi2 238+1 := by
  by_cases hx : x < 18
  · exact small_transfer 238 (by decide) small_238 x hx
  · have hb := count_le [5, 7, 11] (by simp <;> omega) x 238 (by omega)
    change pi2 (x+238) ≤ pi2 x + span [5, 7, 11] ((x+1)/6) 40 at hb
    have hp : ∀ p ∈ ([5, 7, 11] : List ℕ), p ∣ 385 := by simp <;> omega
    have he := period [5, 7, 11] 385 ((x+1)/6) 40 hp
    rw [he] at hb
    have hc := case_238 (((x+1)/6)%385) (Nat.mod_lt _ (by decide))
    have hd : piFast 238+1 = 17 := by decide +kernel
    rw [piFast_eq 238 (by decide)] at hd
    omega

private def covers_268_0 : List ℕ := [15, 17, 23, 22, 21, 25, 19, 25, 15, 21, 15, 20, 15, 17, 10, 13, 19, 21, 24, 20, 10, 16, 14, 16, 12, 12, 21, 27, 22, 23, 17, 21, 22, 20, 18, 12, 7, 11, 15, 15, 17, 17, 16, 19, 28, 22, 13, 20, 15, 23, 20, 20, 15, 20, 15, 24, 16, 19, 16, 17, 12, 13, 8, 4, 5, 11, 14, 10, 16, 17, 20, 10, 18, 14, 16, 22, 23, 24, 23, 25, 17, 16, 14, 18, 20, 20, 15, 15, 12, 8, 15, 12, 8, 15, 12, 10, 21, 19, 20, 15, 20, 15, 23, 25, 22, 21, 9, 11, 15, 14, 21, 15, 19, 15, 18, 10, 15, 8, 7, 12, 16, 12, 23, 20, 22, 13, 22, 25]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_268_0 : valid [5, 7, 11, 13] 45 18 0 covers_268_0 = true := by decide +kernel
private theorem length_268_0 : 0 + covers_268_0.sum = 2155 := by decide +kernel
private def covers_268_1 : List ℕ := [28, 22, 20, 17, 18, 12, 11, 12, 10, 20, 22, 21, 14, 20, 10, 21, 14, 16, 17, 20, 13, 15, 20, 14, 23, 18, 24, 20, 13, 13, 9, 8, 18, 19, 23, 17, 23, 30, 22, 21, 22, 17, 18, 17, 16, 15, 7, 8, 15, 9, 11, 17, 18, 19, 15, 18, 12, 16, 12, 18, 19, 28, 18, 20, 15, 19, 10, 23, 17, 23, 13, 15, 9, 11, 14, 8, 7, 13, 13, 20, 22, 22, 13, 20, 15, 22, 20, 23, 28, 27, 17, 11, 20, 9, 20, 15, 18, 12, 11, 12, 7, 3, 7, 11, 14, 10, 20, 8, 18, 19, 23, 17, 25, 15, 23, 25, 17, 13, 15, 20, 22, 20, 15, 16, 17, 18, 14, 16]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_268_1 : valid [5, 7, 11, 13] 45 18 2155 covers_268_1 = true := by decide +kernel
private theorem length_268_1 : 2155 + covers_268_1.sum = 4283 := by decide +kernel
private def covers_268_2 : List ℕ := [10, 7, 18, 15, 25, 24, 23, 13, 22, 25, 23, 20, 9, 13, 13, 14, 18, 17, 20, 26, 19, 18, 7, 8, 18, 14, 21, 14, 21, 17, 23, 20, 24, 21, 25, 22, 18, 15, 7, 7, 8, 7, 6, 7]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_268_2 : valid [5, 7, 11, 13] 45 18 4283 covers_268_2 = true := by decide +kernel
private theorem length_268_2 : 4283 + covers_268_2.sum = 5005 := by decide +kernel

private theorem case_268 (a : ℕ) (ha : a < 5005) : span [5, 7, 11, 13] a 45 ≤ 18 := by
  by_cases cut2155 : a < 2155
  ·
    exact valid_implies [5, 7, 11, 13] 45 18 covers_268_0 0 a check_268_0 (by omega) (by rw [length_268_0]; omega)
  ·
    by_cases cut4283 : a < 4283
    ·
      exact valid_implies [5, 7, 11, 13] 45 18 covers_268_1 2155 a check_268_1 (by omega) (by rw [length_268_1]; omega)
    ·
      exact valid_implies [5, 7, 11, 13] 45 18 covers_268_2 4283 a check_268_2 (by omega) (by rw [length_268_2]; omega)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
private theorem small_268 : ∀ i : Fin 18, piFast (i.val+268) ≤ piFast i.val + piFast 268+1 := by
  decide +kernel
private theorem upper_268 (x : ℕ) : pi2 (x+268) ≤ pi2 x + pi2 268+1 := by
  by_cases hx : x < 18
  · exact small_transfer 268 (by decide) small_268 x hx
  · have hb := count_le [5, 7, 11, 13] (by simp <;> omega) x 268 (by omega)
    change pi2 (x+268) ≤ pi2 x + span [5, 7, 11, 13] ((x+1)/6) 45 at hb
    have hp : ∀ p ∈ ([5, 7, 11, 13] : List ℕ), p ∣ 5005 := by simp <;> omega
    have he := period [5, 7, 11, 13] 5005 ((x+1)/6) 45 hp
    rw [he] at hb
    have hc := case_268 (((x+1)/6)%5005) (Nat.mod_lt _ (by decide))
    have hd : piFast 268+1 = 18 := by decide +kernel
    rw [piFast_eq 268 (by decide)] at hd
    omega

private def covers_280_0 : List ℕ := [11, 9, 6, 7, 13, 9, 3, 2, 3, 5, 7, 13, 8, 7, 18, 9, 5, 10, 16, 7, 5, 15, 12, 5, 11, 17, 7, 5, 11, 10, 5, 4, 3, 2, 6, 12, 10, 7, 11, 9, 6, 4, 3, 7, 8, 7, 5, 3, 5, 2]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_280_0 : valid [5, 7, 11] 47 19 0 covers_280_0 = true := by decide +kernel
private theorem length_280_0 : 0 + covers_280_0.sum = 385 := by decide +kernel

private theorem case_280 (a : ℕ) (ha : a < 385) : span [5, 7, 11] a 47 ≤ 19 := by
  exact valid_implies [5, 7, 11] 47 19 covers_280_0 0 a check_280_0 (by omega) (by rw [length_280_0]; omega)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
private theorem small_280 : ∀ i : Fin 18, piFast (i.val+280) ≤ piFast i.val + piFast 280+1 := by
  decide +kernel
private theorem upper_280 (x : ℕ) : pi2 (x+280) ≤ pi2 x + pi2 280+1 := by
  by_cases hx : x < 18
  · exact small_transfer 280 (by decide) small_280 x hx
  · have hb := count_le [5, 7, 11] (by simp <;> omega) x 280 (by omega)
    change pi2 (x+280) ≤ pi2 x + span [5, 7, 11] ((x+1)/6) 47 at hb
    have hp : ∀ p ∈ ([5, 7, 11] : List ℕ), p ∣ 385 := by simp <;> omega
    have he := period [5, 7, 11] 385 ((x+1)/6) 47 hp
    rw [he] at hb
    have hc := case_280 (((x+1)/6)%385) (Nat.mod_lt _ (by decide))
    have hd : piFast 280+1 = 19 := by decide +kernel
    rw [piFast_eq 280 (by decide)] at hd
    omega

private def covers_310_0 : List ℕ := [18, 25, 22, 23, 28, 19, 18, 22, 21, 15, 17, 18, 14, 10, 16, 17, 18, 24, 16, 17, 15, 10, 12, 13, 10, 12, 21, 20, 24, 23, 15, 22, 26, 22, 15, 17, 11, 7, 13, 9, 13, 15, 13, 12, 22, 20, 23, 20, 18, 14, 23, 23, 20, 22, 17, 23, 17, 16, 17, 15, 15, 12, 13, 12, 5, 6, 7, 12, 10, 20, 20, 16, 19, 16, 19, 23, 23, 24, 23, 25, 17, 13, 17, 23, 22, 18, 17, 13, 10, 7, 13, 12, 8, 13, 14, 10, 21, 19, 20, 16, 17, 25, 28, 24, 18, 17, 16, 14, 15, 18, 18, 14, 15, 18, 12, 10, 13, 10, 7, 16, 14, 21, 19, 23, 18, 19, 28, 28]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_310_0 : valid [5, 7, 11, 13] 52 20 0 covers_310_0 = true := by decide +kernel
private theorem length_310_0 : 0 + covers_310_0.sum = 2176 := by decide +kernel
private def covers_310_1 : List ℕ := [24, 18, 17, 18, 15, 8, 7, 12, 15, 20, 26, 19, 20, 10, 18, 15, 13, 19, 16, 17, 18, 17, 17, 16, 20, 19, 23, 20, 8, 10, 10, 9, 18, 17, 21, 19, 21, 27, 28, 19, 21, 19, 21, 14, 13, 15, 7, 11, 14, 8, 13, 17, 18, 17, 20, 13, 14, 13, 15, 20, 22, 25, 23, 22, 18, 25, 22, 16, 17, 13, 14, 8, 13, 12, 10, 8, 10, 12, 18, 19, 23, 17, 18, 15, 18, 24, 23, 20, 22, 23, 25, 20, 15, 20, 18, 17, 8, 10, 9, 3, 5, 13, 12, 12, 16, 17, 20, 22, 20, 16, 20, 22, 22, 23, 18, 17, 18, 20, 25, 19, 16, 10, 14, 15, 13, 13, 10, 7]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_310_1 : valid [5, 7, 11, 13] 52 20 2176 covers_310_1 = true := by decide +kernel
private theorem length_310_1 : 2176 + covers_310_1.sum = 4293 := by decide +kernel
private def covers_310_2 : List ℕ := [7, 20, 13, 23, 25, 19, 21, 25, 22, 20, 17, 16, 15, 9, 11, 15, 14, 16, 19, 20, 21, 14, 10, 16, 14, 18, 15, 18, 17, 20, 17, 23, 23, 22, 25, 22, 18, 10, 7, 6, 9, 6, 7, 7]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_310_2 : valid [5, 7, 11, 13] 52 20 4293 covers_310_2 = true := by decide +kernel
private theorem length_310_2 : 4293 + covers_310_2.sum = 5005 := by decide +kernel

private theorem case_310 (a : ℕ) (ha : a < 5005) : span [5, 7, 11, 13] a 52 ≤ 20 := by
  by_cases cut2176 : a < 2176
  ·
    exact valid_implies [5, 7, 11, 13] 52 20 covers_310_0 0 a check_310_0 (by omega) (by rw [length_310_0]; omega)
  ·
    by_cases cut4293 : a < 4293
    ·
      exact valid_implies [5, 7, 11, 13] 52 20 covers_310_1 2176 a check_310_1 (by omega) (by rw [length_310_1]; omega)
    ·
      exact valid_implies [5, 7, 11, 13] 52 20 covers_310_2 4293 a check_310_2 (by omega) (by rw [length_310_2]; omega)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
private theorem small_310 : ∀ i : Fin 18, piFast (i.val+310) ≤ piFast i.val + piFast 310+1 := by
  decide +kernel
private theorem upper_310 (x : ℕ) : pi2 (x+310) ≤ pi2 x + pi2 310+1 := by
  by_cases hx : x < 18
  · exact small_transfer 310 (by decide) small_310 x hx
  · have hb := count_le [5, 7, 11, 13] (by simp <;> omega) x 310 (by omega)
    change pi2 (x+310) ≤ pi2 x + span [5, 7, 11, 13] ((x+1)/6) 52 at hb
    have hp : ∀ p ∈ ([5, 7, 11, 13] : List ℕ), p ∣ 5005 := by simp <;> omega
    have he := period [5, 7, 11, 13] 5005 ((x+1)/6) 52 hp
    rw [he] at hb
    have hc := case_310 (((x+1)/6)%5005) (Nat.mod_lt _ (by decide))
    have hd : piFast 310+1 = 20 := by decide +kernel
    rw [piFast_eq 310 (by decide)] at hd
    omega

private def covers_346_0 : List Cell := [.keep 14, .keep 16, .keep 17, .keep 30, .keep 22, .keep 16, .keep 19, .keep 13, .keep 22, .keep 15, .keep 15, .keep 13, .keep 13, .keep 9, .keep 11, .keep 10, .keep 9, .keep 11, .keep 12, .keep 15, .keep 13, .keep 22, .keep 15, .keep 13, .keep 9, .keep 13, .keep 10, .keep 10, .keep 7, .keep 8, .keep 8, .keep 12, .keep 7, .keep 16, .keep 20, .keep 19, .keep 26, .keep 17, .keep 18, .keep 19, .keep 21, .keep 20, .keep 10, .keep 14, .keep 5, .keep 6, .keep 7, .keep 8, .keep 9, .keep 11, .keep 10, .keep 12, .keep 12, .keep 11, .keep 12, .keep 18, .keep 22, .keep 18, .keep 19, .keep 16, .keep 14, .keep 18, .keep 22, .keep 21, .keep 20, .keep 17, .keep 18, .keep 17, .keep 17, .keep 15, .keep 15, .keep 13, .keep 13, .keep 9, .keep 6, .keep 7, .keep 7, .keep 8, .keep 5, .cut [2, 29, 0, 10, 9, 14, 7, 29, 22, 10, 9, 2, 7, 0, 22, 15, 14], .keep 1, .cut [13, 12, 0, 27, 15, 8, 7, 12, 5, 27, 20, 8, 7, 0, 5, 15, 20], .keep 5, .keep 5, .keep 5, .keep 9, .keep 8, .keep 13, .keep 14, .keep 16, .keep 14, .keep 13, .keep 13, .keep 12, .keep 18, .keep 17, .keep 23, .keep 22, .keep 22, .keep 21, .keep 19, .keep 15, .keep 11, .keep 14, .keep 18, .keep 17, .keep 21, .keep 17, .keep 13, .keep 9, .keep 6, .keep 7, .keep 2, .keep 5, .keep 8, .keep 7, .keep 6, .keep 7, .keep 2, .keep 6, .keep 10, .keep 12, .keep 18, .keep 14, .keep 16, .keep 15, .keep 20, .keep 12]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_346_0 : refineOk [5, 7, 11, 13] 58 21 0 covers_346_0 = true := by decide +kernel
private theorem length_346_0 : 0 + (covers_346_0.map width).sum = 1687 := by decide +kernel
private def covers_346_1 : List Cell := [.keep 22, .keep 15, .keep 26, .keep 22, .keep 15, .keep 15, .keep 7, .keep 11, .keep 10, .keep 9, .keep 11, .keep 10, .keep 14, .keep 18, .keep 12, .keep 15, .keep 13, .keep 12, .keep 10, .keep 8, .keep 8, .keep 7, .keep 7, .keep 5, .keep 11, .keep 10, .keep 15, .keep 17, .keep 23, .keep 17, .keep 13, .keep 15, .keep 25, .keep 22, .keep 22, .keep 26, .keep 17, .keep 13, .keep 14, .keep 10, .keep 10, .keep 6, .keep 7, .keep 8, .keep 9, .keep 16, .keep 19, .keep 20, .keep 20, .keep 15, .keep 10, .keep 18, .keep 17, .keep 11, .keep 12, .keep 15, .keep 15, .keep 13, .keep 9, .keep 13, .keep 13, .keep 14, .keep 11, .keep 17, .keep 20, .keep 23, .keep 14, .keep 15, .keep 11, .keep 7, .keep 8, .keep 7, .keep 7, .keep 13, .keep 15, .keep 13, .keep 14, .keep 26, .keep 24, .keep 18, .keep 28, .keep 17, .keep 18, .keep 19, .keep 18, .keep 17, .keep 11, .keep 10, .keep 9, .keep 5, .keep 6, .keep 7, .keep 8, .keep 9, .keep 10, .keep 11, .keep 14, .keep 16, .keep 10, .keep 19, .keep 13, .keep 15, .keep 8, .keep 10, .keep 12, .keep 12, .keep 15, .keep 13, .keep 20, .keep 22, .keep 16, .keep 20, .keep 15, .keep 14, .keep 18, .keep 22, .keep 15, .keep 15, .keep 11, .keep 10, .keep 9, .keep 5, .keep 6, .keep 7, .keep 7, .keep 8, .keep 5, .keep 2]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_346_1 : refineOk [5, 7, 11, 13] 58 21 1687 covers_346_1 = true := by decide +kernel
private theorem length_346_1 : 1687 + (covers_346_1.map width).sum = 3419 := by decide +kernel
private def covers_346_2 : List Cell := [.keep 6, .keep 7, .keep 8, .keep 12, .keep 13, .keep 14, .keep 21, .keep 14, .keep 15, .keep 13, .keep 15, .keep 15, .keep 22, .keep 21, .keep 20, .keep 20, .keep 22, .keep 15, .keep 20, .keep 13, .keep 20, .keep 14, .keep 15, .keep 13, .keep 15, .keep 7, .keep 6, .keep 7, .keep 7, .keep 3, .keep 5, .cut [2, 29, 0, 44, 9, 42, 7, 29, 5, 44, 9, 2, 7, 0, 5, 15, 37], .keep 1, .cut [13, 35, 0, 27, 15, 42, 7, 40, 5, 27, 3, 42, 7, 0, 5, 15, 3], .keep 10, .keep 9, .keep 6, .keep 7, .keep 8, .keep 14, .keep 13, .keep 13, .keep 12, .keep 18, .keep 15, .keep 20, .keep 17, .keep 18, .keep 17, .keep 23, .keep 17, .keep 13, .keep 15, .keep 14, .keep 18, .keep 22, .keep 18, .keep 23, .keep 9, .keep 13, .keep 13, .keep 14, .keep 10, .keep 6, .keep 10, .keep 9, .keep 8, .keep 2, .keep 11, .keep 12, .keep 18, .keep 19, .keep 26, .keep 17, .keep 18, .keep 25, .keep 20, .keep 20, .keep 17, .keep 7, .keep 11, .keep 9, .keep 8, .keep 7, .keep 6, .keep 7, .keep 10, .keep 17, .keep 11, .keep 12, .keep 23, .keep 17, .keep 15, .keep 10, .keep 12, .keep 5, .keep 11, .keep 10, .keep 14, .keep 13, .keep 12, .keep 16, .keep 15, .keep 15, .keep 17, .keep 23, .keep 17, .keep 18, .keep 22, .keep 20, .keep 22, .keep 13, .keep 10, .keep 5, .keep 2, .keep 5, .keep 1, .keep 5, .keep 2, .keep 5, .keep 3, .keep 5, .keep 2, .keep 5, .keep 2, .keep 5, .keep 6]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_346_2 : refineOk [5, 7, 11, 13] 58 21 3419 covers_346_2 = true := by decide +kernel
private theorem length_346_2 : 3419 + (covers_346_2.map width).sum = 5005 := by decide +kernel

private theorem case_346 (a : ℕ) : span [17, 5, 7, 11, 13] a 58 ≤ 21 := by
  have ha := Nat.mod_lt a (by decide : 0 < 5005)
  have hp : ∀ p ∈ ([5, 7, 11, 13] : List ℕ), p ∣ 5005 := by simp <;> omega
  by_cases cut1687 : a%5005 < 1687
  ·
    exact refine_bound [5, 7, 11, 13] 5005 58 21 hp covers_346_0 0 a check_346_0 (by omega) (by rw [length_346_0]; omega)
  ·
    by_cases cut3419 : a%5005 < 3419
    ·
      exact refine_bound [5, 7, 11, 13] 5005 58 21 hp covers_346_1 1687 a check_346_1 (by omega) (by rw [length_346_1]; omega)
    ·
      exact refine_bound [5, 7, 11, 13] 5005 58 21 hp covers_346_2 3419 a check_346_2 (by omega) (by rw [length_346_2]; omega)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
private theorem small_346 : ∀ i : Fin 18, piFast (i.val+346) ≤ piFast i.val + piFast 346+1 := by
  decide +kernel
private theorem upper_346 (x : ℕ) : pi2 (x+346) ≤ pi2 x + pi2 346+1 := by
  by_cases hx : x < 18
  · exact small_transfer 346 (by decide) small_346 x hx
  · have hb := count_le [17, 5, 7, 11, 13] (by simp <;> omega) x 346 (by omega)
    change pi2 (x+346) ≤ pi2 x + span [17, 5, 7, 11, 13] ((x+1)/6) 58 at hb
    have hc := case_346 ((x+1)/6)
    have hd : piFast 346+1 = 21 := by decide +kernel
    rw [piFast_eq 346 (by decide)] at hd
    omega

private def covers_390_0 : List Cell := [.keep 8, .keep 14, .keep 13, .keep 17, .keep 21, .keep 19, .keep 15, .keep 20, .keep 13, .keep 12, .keep 18, .keep 12, .keep 16, .keep 15, .keep 9, .keep 11, .keep 7, .keep 7, .keep 6, .keep 7, .keep 8, .keep 12, .keep 7, .keep 15, .keep 11, .keep 17, .keep 15, .keep 7, .keep 8, .keep 12, .keep 8, .keep 7, .keep 6, .keep 4, .keep 5, .keep 5, .keep 1, .keep 5, .keep 7, .keep 3, .keep 7, .keep 7, .keep 11, .keep 12, .keep 17, .keep 16, .keep 19, .keep 16, .keep 19, .keep 15, .keep 15, .keep 21, .keep 19, .keep 8, .keep 7, .keep 10, .keep 11, .keep 5, .keep 2, .keep 7, .keep 5, .keep 5, .keep 5, .keep 6, .keep 7, .keep 7, .keep 6, .keep 7, .keep 8, .keep 10, .keep 5, .keep 7, .keep 18, .keep 14, .keep 21, .keep 12, .keep 17, .keep 11, .keep 10, .keep 7, .keep 8, .keep 14, .keep 20, .keep 16, .keep 19, .keep 16, .keep 9, .keep 18, .keep 12, .keep 21, .keep 10, .keep 12, .keep 15, .keep 8, .keep 9, .keep 10, .keep 1, .keep 5, .keep 5, .keep 4, .keep 6, .keep 4, .keep 5, .cut [19, 12, 34, 27, 15, 14, 7, 12, 5, 27, 20, 19, 7, 34, 5, 15, 14], .cut [13, 18, 11, 33, 26, 14, 13, 6, 11, 4, 26, 19, 18, 6, 33, 4, 14], .cut [13, 12, 17, 10, 32, 25, 13, 12, 5, 10, 3, 25, 18, 17, 5, 32, 3], .cut [2, 12, 11, 16, 9, 31, 24, 12, 11, 4, 9, 2, 24, 17, 16, 4, 31], .cut [30, 1, 11, 10, 15, 8, 30, 23, 11, 10, 3, 8, 1, 23, 16, 15, 3], .cut [2, 29, 0, 10, 9, 14, 7, 29, 22, 10, 9, 2, 7, 0, 22, 15, 14], .cut [13, 1, 28, 16, 9, 8, 13, 6, 28, 21, 9, 8, 1, 6, 16, 21, 14], .cut [13, 12, 0, 27, 15, 8, 7, 12, 5, 27, 20, 8, 7, 0, 5, 15, 20], .keep 3, .cut [13, 1, 11, 16, 9, 8, 13, 23, 11, 4, 3, 8, 1, 23, 16, 4, 3], .cut [2, 12, 0, 10, 15, 8, 7, 12, 22, 10, 3, 2, 7, 0, 22, 15, 3], .cut [2, 1, 11, 16, 9, 14, 7, 6, 11, 21, 9, 2, 1, 6, 16, 21, 14], .cut [13, 1, 0, 10, 15, 8, 13, 6, 5, 10, 20, 8, 1, 0, 5, 15, 20], .keep 1, .keep 4, .keep 1, .keep 4, .keep 3, .keep 5, .keep 2, .keep 11, .keep 12, .keep 10, .keep 13, .keep 10]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_390_0 : refineOk [5, 7, 11, 13] 65 22 0 covers_390_0 = true := by decide +kernel
private theorem length_390_0 : 0 + (covers_390_0.map width).sum = 1193 := by decide +kernel
private def covers_390_1 : List Cell := [.keep 12, .keep 18, .keep 7, .keep 17, .keep 13, .keep 22, .keep 13, .keep 22, .keep 16, .keep 20, .keep 17, .keep 12, .keep 13, .keep 8, .keep 9, .keep 18, .keep 12, .keep 21, .keep 12, .keep 12, .keep 11, .keep 5, .keep 5, .keep 5, .keep 2, .keep 5, .keep 2, .keep 5, .cut [2, 12, 0, 44, 9, 42, 7, 12, 5, 44, 9, 2, 7, 0, 5, 15, 37], .keep 5, .keep 5, .keep 4, .keep 5, .keep 5, .keep 5, .keep 6, .keep 5, .keep 5, .keep 7, .keep 10, .keep 13, .keep 12, .keep 10, .keep 18, .keep 12, .keep 18, .keep 10, .keep 19, .keep 15, .keep 21, .keep 20, .keep 15, .keep 14, .keep 10, .keep 11, .keep 7, .keep 8, .keep 5, .keep 4, .keep 10, .keep 8, .keep 5, .keep 10, .keep 13, .keep 12, .keep 7, .keep 15, .keep 11, .keep 7, .keep 7, .keep 5, .keep 5, .keep 6, .keep 5, .keep 5, .keep 7, .keep 5, .keep 2, .keep 5, .cut [2, 12, 0, 44, 9, 14, 7, 12, 5, 44, 9, 2, 7, 0, 5, 15, 14], .keep 5, .keep 7, .keep 7, .keep 8, .keep 15, .keep 12, .keep 16, .keep 17, .keep 17, .keep 15, .keep 21, .keep 19, .keep 23, .keep 13, .keep 22, .keep 13, .keep 9, .keep 11, .keep 12, .keep 10, .keep 7, .keep 1, .keep 5, .keep 2, .keep 5, .keep 3, .keep 4, .keep 3, .keep 7, .keep 13, .keep 12, .keep 16, .keep 15, .keep 19, .keep 13, .keep 7, .keep 8, .keep 7, .keep 11, .keep 12, .keep 12, .keep 6, .keep 7, .keep 10, .keep 20, .keep 10, .keep 7, .keep 11]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_390_1 : refineOk [5, 7, 11, 13] 65 22 1193 covers_390_1 = true := by decide +kernel
private theorem length_390_1 : 1193 + (covers_390_1.map width).sum = 2508 := by decide +kernel
private def covers_390_2 : List Cell := [.keep 15, .keep 9, .keep 11, .keep 5, .keep 9, .keep 10, .keep 23, .keep 15, .keep 15, .keep 10, .keep 12, .keep 6, .keep 7, .keep 3, .keep 4, .keep 6, .keep 2, .keep 5, .keep 2, .keep 5, .keep 6, .keep 9, .keep 10, .keep 11, .keep 12, .keep 10, .keep 23, .keep 14, .keep 23, .keep 22, .keep 16, .keep 19, .keep 15, .keep 21, .keep 15, .keep 14, .keep 13, .keep 7, .keep 6, .keep 7, .keep 2, .cut [19, 12, 0, 27, 15, 42, 7, 12, 5, 27, 20, 19, 7, 0, 5, 15, 20], .keep 5, .keep 5, .keep 2, .keep 7, .keep 5, .keep 5, .keep 10, .keep 1, .keep 5, .keep 7, .keep 10, .keep 13, .keep 12, .keep 7, .keep 15, .keep 11, .keep 9, .keep 10, .keep 6, .keep 7, .keep 5, .keep 5, .keep 10, .keep 7, .keep 6, .keep 10, .keep 19, .keep 16, .keep 19, .keep 16, .keep 19, .keep 15, .keep 10, .keep 18, .keep 12, .keep 21, .keep 10, .keep 14, .keep 11, .keep 7, .keep 7, .keep 5, .keep 5, .keep 6, .keep 5, .keep 5, .keep 7, .keep 5, .keep 5, .keep 2, .cut [19, 12, 0, 27, 15, 14, 7, 12, 5, 27, 20, 19, 7, 0, 5, 15, 14], .keep 5, .keep 5, .keep 2, .keep 3, .keep 5, .keep 5, .keep 7, .keep 13, .keep 12, .keep 17, .keep 13, .keep 10, .keep 18, .keep 9, .keep 13, .keep 8, .keep 12, .keep 17, .keep 21, .keep 20, .keep 17, .keep 18, .keep 19, .keep 16, .keep 14, .keep 10, .keep 18, .keep 8, .keep 12, .keep 13, .keep 9, .keep 10, .keep 11, .keep 5, .keep 2]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_390_2 : refineOk [5, 7, 11, 13] 65 22 2508 covers_390_2 = true := by decide +kernel
private theorem length_390_2 : 2508 + (covers_390_2.map width).sum = 3810 := by decide +kernel
private def covers_390_3 : List Cell := [.keep 3, .keep 4, .keep 1, .keep 4, .keep 1, .cut [19, 1, 51, 16, 43, 8, 58, 23, 56, 21, 3, 8, 1, 23, 16, 21, 3], .cut [2, 18, 0, 50, 15, 42, 7, 57, 22, 55, 20, 2, 7, 0, 22, 15, 20], .cut [19, 1, 17, 27, 49, 14, 41, 6, 56, 21, 54, 19, 1, 6, 56, 21, 14], .cut [13, 18, 0, 16, 26, 48, 13, 40, 5, 55, 20, 53, 18, 0, 5, 55, 20], .keep 3, .cut [36, 1, 51, 16, 9, 14, 7, 12, 22, 44, 9, 36, 1, 51, 16, 49, 14], .cut [13, 35, 0, 50, 15, 8, 13, 6, 11, 21, 43, 8, 35, 0, 50, 15, 48], .cut [47, 12, 34, 10, 49, 14, 7, 12, 5, 10, 20, 42, 7, 34, 5, 49, 14], .cut [13, 46, 11, 33, 9, 48, 13, 6, 11, 4, 9, 19, 41, 6, 33, 4, 48], .cut [47, 12, 45, 10, 32, 8, 47, 12, 5, 10, 3, 8, 18, 40, 5, 32, 3], .cut [2, 46, 11, 44, 9, 31, 7, 46, 11, 4, 9, 2, 7, 17, 39, 4, 31], .cut [30, 1, 45, 10, 43, 8, 30, 6, 45, 10, 3, 8, 1, 6, 16, 38, 3], .cut [2, 29, 0, 44, 9, 42, 7, 29, 5, 44, 9, 2, 7, 0, 5, 15, 37], .keep 5, .keep 5, .keep 7, .keep 3, .keep 4, .keep 5, .keep 6, .keep 7, .keep 8, .keep 12, .keep 18, .keep 7, .keep 10, .keep 18, .keep 12, .keep 18, .keep 12, .keep 17, .keep 15, .keep 21, .keep 17, .keep 17, .keep 8, .keep 10, .keep 12, .keep 13, .keep 13, .keep 15, .keep 17, .keep 17, .keep 11, .keep 5, .keep 5, .keep 9, .keep 11, .keep 7, .keep 8, .keep 7, .keep 7, .keep 1, .keep 5, .keep 5, .keep 5, .keep 7, .keep 5, .keep 2, .keep 11, .keep 10, .keep 9, .keep 18, .keep 15, .keep 23, .keep 12, .keep 23, .keep 12, .keep 20, .keep 15, .keep 20, .keep 10, .keep 12, .keep 6, .keep 7, .keep 7, .keep 6, .keep 4, .keep 5, .keep 5, .keep 1, .keep 5, .keep 7, .keep 8, .keep 9, .keep 6, .keep 10, .keep 10, .keep 14, .keep 15, .keep 10, .keep 16, .keep 9, .keep 5, .keep 10, .keep 11, .keep 7, .keep 7, .keep 8, .keep 8, .keep 10, .keep 12, .keep 13, .keep 15, .keep 12, .keep 15, .keep 12, .keep 21, .keep 14, .keep 21, .keep 12, .keep 25, .keep 13, .keep 15, .keep 12, .keep 10, .keep 5, .keep 2, .cut [19, 12, 0, 27, 49, 14, 7, 12, 5, 27, 20, 19, 7, 0, 5, 49, 14], .keep 4, .cut [2, 29, 0, 44, 9, 14, 7, 29, 22, 44, 9, 2, 7, 0, 22, 15, 14], .cut [13, 1, 28, 16, 43, 8, 13, 6, 28, 21, 43, 8, 1, 6, 16, 21, 14], .cut [13, 12, 0, 27, 15, 42, 7, 12, 5, 27, 20, 42, 7, 0, 5, 15, 20]]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_390_3 : refineOk [5, 7, 11, 13] 65 22 3810 covers_390_3 = true := by decide +kernel
private theorem length_390_3 : 3810 + (covers_390_3.map width).sum = 4960 := by decide +kernel
private def covers_390_4 : List Cell := [.keep 3, .cut [36, 1, 11, 16, 9, 8, 24, 23, 11, 38, 3, 8, 1, 23, 16, 38, 3], .cut [2, 35, 0, 10, 15, 8, 7, 23, 22, 10, 37, 2, 7, 0, 22, 15, 37], .cut [36, 1, 34, 16, 9, 14, 7, 6, 22, 21, 9, 36, 1, 6, 16, 21, 14], .cut [13, 35, 0, 33, 15, 8, 13, 6, 5, 21, 20, 8, 35, 0, 5, 15, 20], .keep 3, .cut [2, 1, 11, 16, 9, 31, 24, 29, 11, 4, 9, 2, 1, 17, 16, 4, 31], .cut [30, 1, 0, 10, 15, 8, 30, 23, 28, 10, 3, 8, 1, 0, 16, 15, 3], .cut [2, 29, 0, 27, 9, 14, 7, 29, 22, 27, 9, 2, 7, 0, 22, 15, 14], .cut [13, 1, 28, 61, 26, 8, 13, 6, 28, 21, 26, 8, 1, 6, 56, 21, 14], .cut [13, 12, 0, 27, 60, 25, 7, 12, 5, 27, 20, 25, 7, 0, 5, 55, 20], .keep 3, .cut [19, 1, 51, 16, 9, 8, 58, 23, 56, 21, 3, 8, 1, 23, 16, 21, 3], .cut [2, 18, 0, 50, 15, 8, 7, 57, 22, 55, 20, 2, 7, 0, 22, 15, 20], .cut [19, 1, 17, 27, 49, 14, 7, 6, 56, 21, 54, 19, 1, 6, 56, 21, 14], .cut [13, 18, 0, 16, 26, 48, 13, 6, 5, 55, 20, 53, 18, 0, 5, 55, 20], .keep 3, .cut [2, 1, 51, 16, 9, 14, 7, 12, 22, 44, 9, 2, 1, 51, 16, 49, 14], .cut [13, 1, 0, 50, 15, 8, 13, 6, 11, 21, 43, 8, 1, 0, 50, 15, 48], .cut [47, 12, 0, 10, 49, 14, 7, 12, 5, 10, 20, 42, 7, 0, 5, 49, 14], .keep 4, .cut [2, 12, 0, 44, 9, 42, 7, 12, 5, 44, 9, 2, 7, 0, 5, 15, 37], .keep 5, .keep 7]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
private theorem check_390_4 : refineOk [5, 7, 11, 13] 65 22 4960 covers_390_4 = true := by decide +kernel
private theorem length_390_4 : 4960 + (covers_390_4.map width).sum = 5005 := by decide +kernel

private theorem case_390 (a : ℕ) : span [17, 5, 7, 11, 13] a 65 ≤ 22 := by
  have ha := Nat.mod_lt a (by decide : 0 < 5005)
  have hp : ∀ p ∈ ([5, 7, 11, 13] : List ℕ), p ∣ 5005 := by simp <;> omega
  by_cases cut2508 : a%5005 < 2508
  ·
    by_cases cut1193 : a%5005 < 1193
    ·
      exact refine_bound [5, 7, 11, 13] 5005 65 22 hp covers_390_0 0 a check_390_0 (by omega) (by rw [length_390_0]; omega)
    ·
      exact refine_bound [5, 7, 11, 13] 5005 65 22 hp covers_390_1 1193 a check_390_1 (by omega) (by rw [length_390_1]; omega)
  ·
    by_cases cut3810 : a%5005 < 3810
    ·
      exact refine_bound [5, 7, 11, 13] 5005 65 22 hp covers_390_2 2508 a check_390_2 (by omega) (by rw [length_390_2]; omega)
    ·
      by_cases cut4960 : a%5005 < 4960
      ·
        exact refine_bound [5, 7, 11, 13] 5005 65 22 hp covers_390_3 3810 a check_390_3 (by omega) (by rw [length_390_3]; omega)
      ·
        exact refine_bound [5, 7, 11, 13] 5005 65 22 hp covers_390_4 4960 a check_390_4 (by omega) (by rw [length_390_4]; omega)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
private theorem small_390 : ∀ i : Fin 18, piFast (i.val+390) ≤ piFast i.val + piFast 390+1 := by
  decide +kernel
private theorem upper_390 (x : ℕ) : pi2 (x+390) ≤ pi2 x + pi2 390+1 := by
  by_cases hx : x < 18
  · exact small_transfer 390 (by decide) small_390 x hx
  · have hb := count_le [17, 5, 7, 11, 13] (by simp <;> omega) x 390 (by omega)
    change pi2 (x+390) ≤ pi2 x + span [17, 5, 7, 11, 13] ((x+1)/6) 65 at hb
    have hc := case_390 ((x+1)/6)
    have hd : piFast 390+1 = 22 := by decide +kernel
    rw [piFast_eq 390 (by decide)] at hd
    omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private theorem critical (x y : ℕ) (hy : y ≤ 390) : pi2 (x+y) ≤ pi2 x + pi2 y + 1 := by
  by_cases cut137 : y < 137
  ·
    by_cases cut29 : y < 29
    ·
      by_cases cut5 : y < 5
      ·
        by_cases cut3 : y < 3
        ·
          have hpi := noChange 0 y 2 (by decide) (by omega) (by omega) (by decide +kernel)
          have hm := pi2_mono (show x+y ≤ x+2 by omega)
          have hu := upper_2 x
          omega
        ·
          have hpi := noChange 3 y 4 (by decide) (by omega) (by omega) (by decide +kernel)
          have hm := pi2_mono (show x+y ≤ x+4 by omega)
          have hu := upper_4 x
          omega
      ·
        by_cases cut11 : y < 11
        ·
          have hpi := noChange 5 y 10 (by decide) (by omega) (by omega) (by decide +kernel)
          have hm := pi2_mono (show x+y ≤ x+10 by omega)
          have hu := upper_10 x
          omega
        ·
          by_cases cut17 : y < 17
          ·
            have hpi := noChange 11 y 16 (by decide) (by omega) (by omega) (by decide +kernel)
            have hm := pi2_mono (show x+y ≤ x+16 by omega)
            have hu := upper_16 x
            omega
          ·
            have hpi := noChange 17 y 28 (by decide) (by omega) (by omega) (by decide +kernel)
            have hm := pi2_mono (show x+y ≤ x+28 by omega)
            have hu := upper_28 x
            omega
    ·
      by_cases cut71 : y < 71
      ·
        by_cases cut41 : y < 41
        ·
          have hpi := noChange 29 y 40 (by decide) (by omega) (by omega) (by decide +kernel)
          have hm := pi2_mono (show x+y ≤ x+40 by omega)
          have hu := upper_40 x
          omega
        ·
          by_cases cut59 : y < 59
          ·
            have hpi := noChange 41 y 58 (by decide) (by omega) (by omega) (by decide +kernel)
            have hm := pi2_mono (show x+y ≤ x+58 by omega)
            have hu := upper_58 x
            omega
          ·
            have hpi := noChange 59 y 70 (by decide) (by omega) (by omega) (by decide +kernel)
            have hm := pi2_mono (show x+y ≤ x+70 by omega)
            have hu := upper_70 x
            omega
      ·
        by_cases cut101 : y < 101
        ·
          have hpi := noChange 71 y 100 (by decide) (by omega) (by omega) (by decide +kernel)
          have hm := pi2_mono (show x+y ≤ x+100 by omega)
          have hu := upper_100 x
          omega
        ·
          by_cases cut107 : y < 107
          ·
            have hpi := noChange 101 y 106 (by decide) (by omega) (by omega) (by decide +kernel)
            have hm := pi2_mono (show x+y ≤ x+106 by omega)
            have hu := upper_106 x
            omega
          ·
            have hpi := noChange 107 y 136 (by decide) (by omega) (by omega) (by decide +kernel)
            have hm := pi2_mono (show x+y ≤ x+136 by omega)
            have hu := upper_136 x
            omega
  ·
    by_cases cut227 : y < 227
    ·
      by_cases cut179 : y < 179
      ·
        by_cases cut149 : y < 149
        ·
          have hpi := noChange 137 y 148 (by decide) (by omega) (by omega) (by decide +kernel)
          have hm := pi2_mono (show x+y ≤ x+148 by omega)
          have hu := upper_148 x
          omega
        ·
          have hpi := noChange 149 y 178 (by decide) (by omega) (by omega) (by decide +kernel)
          have hm := pi2_mono (show x+y ≤ x+178 by omega)
          have hu := upper_178 x
          omega
      ·
        by_cases cut191 : y < 191
        ·
          have hpi := noChange 179 y 190 (by decide) (by omega) (by omega) (by decide +kernel)
          have hm := pi2_mono (show x+y ≤ x+190 by omega)
          have hu := upper_190 x
          omega
        ·
          by_cases cut197 : y < 197
          ·
            have hpi := noChange 191 y 196 (by decide) (by omega) (by omega) (by decide +kernel)
            have hm := pi2_mono (show x+y ≤ x+196 by omega)
            have hu := upper_196 x
            omega
          ·
            have hpi := noChange 197 y 226 (by decide) (by omega) (by omega) (by decide +kernel)
            have hm := pi2_mono (show x+y ≤ x+226 by omega)
            have hu := upper_226 x
            omega
    ·
      by_cases cut281 : y < 281
      ·
        by_cases cut239 : y < 239
        ·
          have hpi := noChange 227 y 238 (by decide) (by omega) (by omega) (by decide +kernel)
          have hm := pi2_mono (show x+y ≤ x+238 by omega)
          have hu := upper_238 x
          omega
        ·
          by_cases cut269 : y < 269
          ·
            have hpi := noChange 239 y 268 (by decide) (by omega) (by omega) (by decide +kernel)
            have hm := pi2_mono (show x+y ≤ x+268 by omega)
            have hu := upper_268 x
            omega
          ·
            have hpi := noChange 269 y 280 (by decide) (by omega) (by omega) (by decide +kernel)
            have hm := pi2_mono (show x+y ≤ x+280 by omega)
            have hu := upper_280 x
            omega
      ·
        by_cases cut311 : y < 311
        ·
          have hpi := noChange 281 y 310 (by decide) (by omega) (by omega) (by decide +kernel)
          have hm := pi2_mono (show x+y ≤ x+310 by omega)
          have hu := upper_310 x
          omega
        ·
          by_cases cut347 : y < 347
          ·
            have hpi := noChange 311 y 346 (by decide) (by omega) (by omega) (by decide +kernel)
            have hm := pi2_mono (show x+y ≤ x+346 by omega)
            have hu := upper_346 x
            omega
          ·
            have hpi := noChange 347 y 390 (by decide) (by omega) (by omega) (by decide +kernel)
            have hm := pi2_mono (show x+y ≤ x+390 by omega)
            have hu := upper_390 x
            omega
theorem OMA.solution : OMA.R_mo_363012_R1.H1 := by
  intro x y _ _ hy
  exact critical x y hy
/- Finite wheel sizes and number of conjoined blocks; each block is checked by reduction. -/
-- (2, 1, 1, 1)
-- (4, 1, 1, 1)
-- (10, 1, 1, 2)
-- (16, 1, 1, 3)
-- (28, 1, 1, 5)
-- (40, 5, 1, 11)
-- (58, 5, 2, 23)
-- (70, 5, 2, 27)
-- (100, 35, 8, 163)
-- (106, 35, 7, 154)
-- (136, 385, 40, 1265)
-- (148, 385, 36, 1249)
-- (178, 385, 42, 1603)
-- (190, 385, 39, 1594)
-- (196, 35, 8, 291)
-- (226, 385, 47, 2124)
-- (238, 385, 40, 1945)
-- (268, 5005, 300, 18205)
-- (280, 385, 50, 2685)
-- (310, 5005, 300, 20305)
-- (346, 5005, 383, 26836)
-- (390, 5005, 536, 39309)
