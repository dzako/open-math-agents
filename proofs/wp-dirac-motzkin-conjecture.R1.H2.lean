import OMAReductions.R_wp_dirac_motzkin_conjecture_R1

open OMA.S_wp_dirac_motzkin_conjecture
open AffineSubspace

private abbrev Pt := EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma lm_param {a b x : Pt} (h : x ∈ line[ℝ, a, b])
    (ha : x ≠ a) (hb : x ≠ b) : ∃ t : ℝ, t ≠ 0 ∧ t ≠ 1 ∧ x = AffineMap.lineMap a b t := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  exact ⟨t, (by rintro rfl; apply ha; simpa using ht.symm),
    (by rintro rfl; apply hb; simpa using ht.symm), ht.symm⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma fano_impossible (a b c d e f g : Pt)
    (habc : ¬ Collinear ℝ ({a,b,c} : Set Pt))
    (hd : d ∈ line[ℝ,a,b]) (he : e ∈ line[ℝ,a,c]) (hf : f ∈ line[ℝ,b,c])
    (hga : g ∈ line[ℝ,a,f]) (hgb : g ∈ line[ℝ,b,e]) (hgc : g ∈ line[ℝ,c,d])
    (hdef : f ∈ line[ℝ,d,e]) (hda : d ≠ a) (hdb : d ≠ b) (hea : e ≠ a)
    (hec : e ≠ c) (hfb : f ≠ b) (hfc : f ≠ c) (hgg : g ≠ a) (hgf : g ≠ f) : False := by
  have hi := affineIndependent_iff_not_collinear_set.mpr habc
  let B : AffineBasis (Fin 3) ℝ Pt := ⟨![a,b,c], hi,
    hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [finrank_euclideanSpace_fin])⟩
  have xa (i : Fin 3) : B.coord i a = if i = 0 then 1 else 0 := B.coord_apply i 0
  have xb (i : Fin 3) : B.coord i b = if i = 1 then 1 else 0 := B.coord_apply i 1
  have xc (i : Fin 3) : B.coord i c = if i = 2 then 1 else 0 := B.coord_apply i 2
  have cv {p q x : Pt} {t : ℝ} (h : x = AffineMap.lineMap p q t) (i : Fin 3) :
      B.coord i x = (1 - t) * B.coord i p + t * B.coord i q := by
    rw [h, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]
  obtain ⟨u, u0, u1, hu⟩ := lm_param hd hda hdb
  obtain ⟨v, v0, v1, hv⟩ := lm_param he hea hec
  obtain ⟨w, w0, w1, hw⟩ := lm_param hf hfb hfc
  obtain ⟨r, r0, r1, hr⟩ := lm_param hga hgg hgf
  obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hgb
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hgc
  obtain ⟨j, hj⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hdef
  have ga0 : B.coord 0 g = 1 - r := by simpa [xa, xb, xc, cv hw] using cv hr 0
  have ga1 : B.coord 1 g = r * (1 - w) := by simpa [xa, xb, xc, cv hw] using cv hr 1
  have ga2 : B.coord 2 g = r * w := by simpa [xa, xb, xc, cv hw] using cv hr 2
  have gb0 : B.coord 0 g = s * (1 - v) := by simpa [xa, xb, xc, cv hv] using cv hs.symm 0
  have gb2 : B.coord 2 g = s * v := by simpa [xa, xb, xc, cv hv] using cv hs.symm 2
  have gc0 : B.coord 0 g = t * (1 - u) := by simpa [xa, xb, xc, cv hu] using cv ht.symm 0
  have gc1 : B.coord 1 g = t * u := by simpa [xa, xb, xc, cv hu] using cv ht.symm 1
  have h0 : (1-r) * (r*w) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr r1.symm) (mul_ne_zero r0 w0)
  have q1 : B.coord 1 g * w = B.coord 2 g * (1 - w) := by rw [ga1, ga2]; ring
  have q2 : B.coord 0 g * v = B.coord 2 g * (1 - v) := by rw [gb0, gb2]; ring
  have q3 : B.coord 0 g * u = B.coord 1 g * (1 - u) := by rw [gc0, gc1]; ring
  have equal : (1-u)*v*(1-w) = u*(1-v)*w := by
    apply mul_right_cancel₀ h0
    rw [← ga0, ← ga2]
    calc
      (1-u)*v*(1-w)*(B.coord 0 g * B.coord 2 g) =
          ((B.coord 2 g)*(1-w))*(1-u)*v*(B.coord 0 g) := by ring
      _ = ((B.coord 1 g)*w)*(1-u)*v*(B.coord 0 g) := by rw [q1]
      _ = (B.coord 1 g*(1-u))*(B.coord 0 g*v)*w := by ring
      _ = (B.coord 0 g*u)*(B.coord 2 g*(1-v))*w := by rw [q3,q2]
      _ = u*(1-v)*w*(B.coord 0 g * B.coord 2 g) := by ring
  have j0 : 0 = (1-j)*(1-u)+j*(1-v) := by simpa [xa, xb, xc, cv hu, cv hv, cv hw] using cv hj.symm 0
  have j1 : 1-w = (1-j)*u := by simpa [xa, xb, xc, cv hu, cv hv, cv hw] using cv hj.symm 1
  have j2 : w = j*v := by simpa [xa, xb, xc, cv hu, cv hv, cv hw] using cv hj.symm 2
  have opp : (1-u)*v*(1-w) + u*(1-v)*w = 0 := by
    rw [j1,j2]
    calc
      _ = u*v*((1-j)*(1-u)+j*(1-v)) := by ring
      _ = 0 := by rw [← j0, mul_zero]
  have hn : (1-u)*v*(1-w) ≠ 0 := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr u1.symm) v0) (sub_ne_zero.mpr w1.symm)
  exact hn (by linarith only [opp, equal])
private abbrev Vertex := Fin 7
private abbrev Edge := Fin 21
private abbrev Block := Fin 128
private def pairAt : Edge → Vertex × Vertex := ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]
private def blocks : List Block := [7, 11, 13, 14, 15, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126]
private def emask (b : Block) : Nat := (#[0, 0, 0, 1, 0, 2, 64, 67, 0, 4, 128, 133, 2048, 2054, 2240, 2247, 0, 8, 256, 265, 4096, 4106, 4416, 4427, 32768, 32780, 33152, 33165, 38912, 38926, 39360, 39375, 0, 16, 512, 529, 8192, 8210, 8768, 8787, 65536, 65556, 66176, 66197, 75776, 75798, 76480, 76503, 262144, 262168, 262912, 262937, 274432, 274458, 275264, 275291, 360448, 360476, 361344, 361373, 374784, 374814, 375744, 375775, 0, 32, 1024, 1057, 16384, 16418, 17472, 17507, 131072, 131108, 132224, 132261, 149504, 149542, 150720, 150759, 524288, 524328, 525568, 525609, 544768, 544810, 546112, 546155, 688128, 688172, 689536, 689581, 710656, 710702, 712128, 712175, 1048576, 1048624, 1050112, 1050161, 1073152, 1073202, 1074752, 1074803, 1245184, 1245236, 1246848, 1246901, 1271808, 1271862, 1273536, 1273591, 1835008, 1835064, 1836800, 1836857, 1863680, 1863738, 1865536, 1865595, 2064384, 2064444, 2066304, 2066365, 2095104, 2095166, 2097088, 2097151] : Array Nat)[b.val]!
private def rows : List (List Block × (Fin 7 → Vertex)) := [
  ([97, 82, 76, 52, 42, 25, 7], ![0, 1, 3, 2, 4, 5, 6]),
  ([97, 84, 74, 50, 44, 25, 7], ![0, 1, 3, 2, 4, 6, 5]),
  ([98, 81, 76, 52, 41, 26, 7], ![0, 1, 3, 2, 5, 4, 6]),
  ([98, 84, 73, 49, 44, 26, 7], ![0, 1, 3, 2, 6, 4, 5]),
  ([100, 81, 74, 50, 41, 28, 7], ![0, 1, 3, 2, 5, 6, 4]),
  ([100, 82, 73, 49, 42, 28, 7], ![0, 1, 3, 2, 6, 5, 4]),
  ([97, 82, 76, 56, 38, 21, 11], ![0, 1, 2, 3, 4, 5, 6]),
  ([97, 88, 70, 50, 44, 21, 11], ![0, 1, 2, 3, 4, 6, 5]),
  ([98, 81, 76, 56, 37, 22, 11], ![0, 1, 2, 3, 5, 4, 6]),
  ([98, 88, 69, 49, 44, 22, 11], ![0, 1, 2, 3, 6, 4, 5]),
  ([104, 81, 70, 50, 37, 28, 11], ![0, 1, 2, 3, 5, 6, 4]),
  ([104, 82, 69, 49, 38, 28, 11], ![0, 1, 2, 3, 6, 5, 4]),
  ([97, 84, 74, 56, 38, 19, 13], ![0, 1, 2, 4, 3, 5, 6]),
  ([97, 88, 70, 52, 42, 19, 13], ![0, 1, 2, 4, 3, 6, 5]),
  ([100, 81, 74, 56, 35, 22, 13], ![0, 1, 2, 5, 3, 4, 6]),
  ([100, 88, 67, 49, 42, 22, 13], ![0, 1, 2, 6, 3, 4, 5]),
  ([104, 81, 70, 52, 35, 26, 13], ![0, 1, 2, 5, 3, 6, 4]),
  ([104, 84, 67, 49, 38, 26, 13], ![0, 1, 2, 6, 3, 5, 4]),
  ([98, 84, 73, 56, 37, 19, 14], ![0, 1, 2, 4, 5, 3, 6]),
  ([98, 88, 69, 52, 41, 19, 14], ![0, 1, 2, 4, 6, 3, 5]),
  ([100, 82, 73, 56, 35, 21, 14], ![0, 1, 2, 5, 4, 3, 6]),
  ([100, 88, 67, 50, 41, 21, 14], ![0, 1, 2, 6, 4, 3, 5]),
  ([104, 82, 69, 52, 35, 25, 14], ![0, 1, 2, 5, 6, 3, 4]),
  ([104, 84, 67, 50, 37, 25, 14], ![0, 1, 2, 6, 5, 3, 4]),
  ([112, 73, 70, 42, 37, 28, 19], ![0, 1, 2, 4, 5, 6, 3]),
  ([112, 74, 69, 41, 38, 28, 19], ![0, 1, 2, 4, 6, 5, 3]),
  ([112, 73, 70, 44, 35, 26, 21], ![0, 1, 2, 5, 4, 6, 3]),
  ([112, 76, 67, 41, 38, 26, 21], ![0, 1, 2, 6, 4, 5, 3]),
  ([112, 74, 69, 44, 35, 25, 22], ![0, 1, 2, 5, 6, 4, 3]),
  ([112, 76, 67, 42, 37, 25, 22], ![0, 1, 2, 6, 5, 4, 3])
]
private def vertices (b : Block) : Finset Vertex := Finset.univ.filter fun i => b.val.testBit i.val = true
private def encode (s : Finset Vertex) : Block := ⟨(∑ i ∈ s, 2^i.val) % 128, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma vertices_encode (s : Finset Vertex) : vertices (encode s) = s := by
  have h : ∀ t : Finset Vertex, vertices (encode t) = t := by decide
  exact h s

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma block_mem (b : Block) : b ∈ blocks ↔ 3 ≤ (vertices b).card ∧ (vertices b).card ≤ 6 := by
  have h : ∀ b : Block, b ∈ blocks ↔ 3 ≤ (vertices b).card ∧ (vertices b).card ≤ 6 := by decide
  exact h b

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma mask_bits (b : Block) (e : Edge) : (emask b).testBit e.val = true ↔
    (pairAt e).1 ∈ vertices b ∧ (pairAt e).2 ∈ vertices b := by
  have h : ∀ (b : Block) (e : Edge), (emask b).testBit e.val = true ↔
      (pairAt e).1 ∈ vertices b ∧ (pairAt e).2 ∈ vertices b := by decide
  exact h b e

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma mask_bound (b : Block) : emask b < 2 ^ 21 := by
  have h : ∀ b : Block, emask b < 2 ^ 21 := by decide
  exact h b

private def hasTwo (b : Block) (e : Edge) : Prop :=
  (pairAt e).1 ∈ vertices b ∧ (pairAt e).2 ∈ vertices b

private def uncovered (m : Nat) : Nat := ((Finset.univ : Finset Edge).filter fun e => m.testBit e.val = false).card
private def misses : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, m => misses n m + if m.testBit n then 0 else 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma misses_spec (m n : Nat) : misses n m = ((Finset.range n).filter fun e => m.testBit e = false).card := by
  induction n with
  | zero => simp [misses]
  | succ n ih =>
    rw [misses, ih, Finset.range_add_one, Finset.filter_insert]
    have h : n ∉ (Finset.range n).filter fun e => m.testBit e = false := by simp
    cases he : m.testBit n <;> simp [he, h, Finset.card_insert_of_notMem] <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma misses_eq (m : Nat) : misses 21 m = uncovered m := by
  rw [misses_spec]
  symm
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi; simp_all [Finset.mem_filter, i.isLt]
  · intro i hi j hj hij; exact Fin.ext hij
  · intro n hn
    have hb := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    exact ⟨⟨n,hb⟩, by simpa using (Finset.mem_filter.mp hn).2, rfl⟩

private def good (bs : List Block) : Bool := rows.any fun r => r.1 == bs

private def search : List Block → Nat → List Block → Bool
  | [], m, bs => (3 ≤ misses 21 m : Bool) || good bs
  | b::tl, m, bs => search tl m bs &&
      (if m &&& emask b = 0 then search tl (m ||| emask b) (b::bs) else true)



set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma safe_add {m : Nat} {b : Block} (h : ∀ e : Edge, m.testBit e.val = true → ¬ hasTwo b e) :
    m &&& emask b = 0 := by
  apply Nat.zero_of_testBit_eq_false
  intro i
  simp only [Nat.testBit_land]
  by_cases hi : i < 21
  · cases hm : m.testBit i with
    | false => simp
    | true =>
      have hn : (emask b).testBit i ≠ true := fun he => h ⟨i,hi⟩ hm ((mask_bits b ⟨i,hi⟩).mp he)
      simp [hn]
  · have hb : (emask b).testBit i = false := Nat.testBit_lt_two_pow
      ((mask_bound b).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hb]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma search_sound (p : Block → Bool) (xs acc : List Block) (m : Nat)
    (hp : ∀ b ∈ xs, p b = true → ∀ e : Edge, m.testBit e.val = true → ¬ hasTwo b e)
    (hd : ∀ b ∈ xs, p b = true → ∀ c ∈ xs, p c = true → b ≠ c →
      ∀ e : Edge, hasTwo b e → ¬ hasTwo c e)
    (hn : xs.Nodup)
    (hr : search xs m acc = true) :
    ∃ r, (3 ≤ uncovered r ∨ good ((xs.filter p).reverse ++ acc) = true) ∧
          ∀ e : Edge, r.testBit e.val = true ↔ m.testBit e.val = true ∨
                  ∃ b ∈ xs.filter p, hasTwo b e := by
  induction xs generalizing acc m with
  | nil =>
    refine ⟨m, ?_, by simp⟩
    simpa [search, misses_eq] using hr
  | cons b tl ih =>
    have hh := Bool.and_eq_true_iff.mp hr
    have hn' := List.nodup_cons.mp hn
    have ht := fun c (hc : c ∈ tl) => hp c (List.mem_cons_of_mem _ hc)
    have hd' := fun c (hc : c ∈ tl) hc' d (he : d ∈ tl) => hd c (List.mem_cons_of_mem _ hc) hc' d (List.mem_cons_of_mem _ he)
    cases hpb : p b with
    | false =>
      obtain ⟨r, hg, he⟩ := ih acc m ht hd' hn'.2 hh.1
      refine ⟨r, ?_, ?_⟩
      · simpa [hpb] using hg
      · simpa [hpb] using he
    | true =>
      have hadd := safe_add (hp b List.mem_cons_self hpb)
      have hnext : search tl (m ||| emask b) (b::acc) = true := by simpa [hadd] using hh.2
      have hp' : ∀ c ∈ tl, p c = true → ∀ e : Edge, (m ||| emask b).testBit e.val = true → ¬ hasTwo c e := by
        intro c hc hpc e he
        rw [Nat.testBit_lor, Bool.or_eq_true_iff] at he
        rcases he with he | he
        · exact ht c hc hpc e he
        · exact hd b List.mem_cons_self hpb c (List.mem_cons_of_mem _ hc) hpc
            (fun heq => hn'.1 (heq ▸ hc)) e ((mask_bits b e).mp he)
      obtain ⟨r, hg, he⟩ := ih (b::acc) (m ||| emask b) hp' hd' hn'.2 hnext
      refine ⟨r, ?_, ?_⟩
      · simpa [hpb, List.reverse_cons, List.append_assoc] using hg
      · intro e
        rw [he e, Nat.testBit_lor, Bool.or_eq_true_iff, mask_bits]
        simp [hpb, or_assoc, hasTwo]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma blocks_nd : blocks.Nodup := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pairAt_lt (e : Edge) : (pairAt e).1 < (pairAt e).2 := by
  have h : ∀ e : Edge, (pairAt e).1 < (pairAt e).2 := by decide
  exact h e

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pairAt_ex (i j : Vertex) (h : i < j) : ∃ e : Edge, pairAt e = (i,j) := by
  have hd : ∀ i j : Vertex, i < j → ∃ e : Edge, pairAt e = (i,j) := by decide
  exact hd i j h
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma mergeYes {b : Block} {tl : List Block} {m k : Nat} {bs : List Block}
    (h : m &&& emask b = 0) (hk : m ||| emask b = k)
    (hs : search tl m bs = true) (ht : search tl k (b::bs) = true) :
    search (b::tl) m bs = true := by simp [search, h, hk, hs, ht]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma mergeNo {b : Block} {tl : List Block} {m : Nat} {bs : List Block}
    (h : m &&& emask b ≠ 0) (hs : search tl m bs = true) :
    search (b::tl) m bs = true := by simp [search, h, hs]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c10_0_empty : search (blocks.drop 10) 0 [] = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c10_32780_25 : search (blocks.drop 10) 32780 [25] = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c9_0_empty : search (blocks.drop 9) 0 [] = true := by
  exact mergeYes (by decide) (by decide) c10_0_empty c10_32780_25
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c10_4427_23 : search (blocks.drop 10) 4427 [23] = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c9_4427_23 : search (blocks.drop 9) 4427 [23] = true := by
  exact mergeNo (by decide) c10_4427_23
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c8_0_empty : search (blocks.drop 8) 0 [] = true := by
  exact mergeYes (by decide) (by decide) c9_0_empty c9_4427_23
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c10_4416_22 : search (blocks.drop 10) 4416 [22] = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c10_37196_25_22 : search (blocks.drop 10) 37196 [25, 22] = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c9_4416_22 : search (blocks.drop 9) 4416 [22] = true := by
  exact mergeYes (by decide) (by decide) c10_4416_22 c10_37196_25_22
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c8_4416_22 : search (blocks.drop 8) 4416 [22] = true := by
  exact mergeNo (by decide) c9_4416_22
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c7_0_empty : search (blocks.drop 7) 0 [] = true := by
  exact mergeYes (by decide) (by decide) c8_0_empty c8_4416_22
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c10_4106_21 : search (blocks.drop 10) 4106 [21] = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c9_4106_21 : search (blocks.drop 9) 4106 [21] = true := by
  exact mergeNo (by decide) c10_4106_21
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c8_4106_21 : search (blocks.drop 8) 4106 [21] = true := by
  exact mergeNo (by decide) c9_4106_21
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c7_4106_21 : search (blocks.drop 7) 4106 [21] = true := by
  exact mergeNo (by decide) c8_4106_21
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c6_0_empty : search (blocks.drop 6) 0 [] = true := by
  exact mergeYes (by decide) (by decide) c7_0_empty c7_4106_21
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c10_265_19 : search (blocks.drop 10) 265 [19] = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c9_265_19 : search (blocks.drop 9) 265 [19] = true := by
  exact mergeNo (by decide) c10_265_19
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c8_265_19 : search (blocks.drop 8) 265 [19] = true := by
  exact mergeNo (by decide) c9_265_19
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c7_265_19 : search (blocks.drop 7) 265 [19] = true := by
  exact mergeNo (by decide) c8_265_19
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c6_265_19 : search (blocks.drop 6) 265 [19] = true := by
  exact mergeNo (by decide) c7_265_19
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c5_0_empty : search (blocks.drop 5) 0 [] = true := by
  exact mergeYes (by decide) (by decide) c6_0_empty c6_265_19
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c10_2247_15 : search (blocks.drop 10) 2247 [15] = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c9_2247_15 : search (blocks.drop 9) 2247 [15] = true := by
  exact mergeNo (by decide) c10_2247_15
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c8_2247_15 : search (blocks.drop 8) 2247 [15] = true := by
  exact mergeNo (by decide) c9_2247_15
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c7_2247_15 : search (blocks.drop 7) 2247 [15] = true := by
  exact mergeNo (by decide) c8_2247_15
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c6_2247_15 : search (blocks.drop 6) 2247 [15] = true := by
  exact mergeNo (by decide) c7_2247_15
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c5_2247_15 : search (blocks.drop 5) 2247 [15] = true := by
  exact mergeNo (by decide) c6_2247_15
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c4_0_empty : search (blocks.drop 4) 0 [] = true := by
  exact mergeYes (by decide) (by decide) c5_0_empty c5_2247_15
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c10_2240_14 : search (blocks.drop 10) 2240 [14] = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c10_35020_25_14 : search (blocks.drop 10) 35020 [25, 14] = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c9_2240_14 : search (blocks.drop 9) 2240 [14] = true := by
  exact mergeYes (by decide) (by decide) c10_2240_14 c10_35020_25_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c8_2240_14 : search (blocks.drop 8) 2240 [14] = true := by
  exact mergeNo (by decide) c9_2240_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c7_2240_14 : search (blocks.drop 7) 2240 [14] = true := by
  exact mergeNo (by decide) c8_2240_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c10_6346_21_14 : search (blocks.drop 10) 6346 [21, 14] = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c9_6346_21_14 : search (blocks.drop 9) 6346 [21, 14] = true := by
  exact mergeNo (by decide) c10_6346_21_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c8_6346_21_14 : search (blocks.drop 8) 6346 [21, 14] = true := by
  exact mergeNo (by decide) c9_6346_21_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c7_6346_21_14 : search (blocks.drop 7) 6346 [21, 14] = true := by
  exact mergeNo (by decide) c8_6346_21_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c6_2240_14 : search (blocks.drop 6) 2240 [14] = true := by
  exact mergeYes (by decide) (by decide) c7_2240_14 c7_6346_21_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c10_2505_19_14 : search (blocks.drop 10) 2505 [19, 14] = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c9_2505_19_14 : search (blocks.drop 9) 2505 [19, 14] = true := by
  exact mergeNo (by decide) c10_2505_19_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c8_2505_19_14 : search (blocks.drop 8) 2505 [19, 14] = true := by
  exact mergeNo (by decide) c9_2505_19_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c7_2505_19_14 : search (blocks.drop 7) 2505 [19, 14] = true := by
  exact mergeNo (by decide) c8_2505_19_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c6_2505_19_14 : search (blocks.drop 6) 2505 [19, 14] = true := by
  exact mergeNo (by decide) c7_2505_19_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c5_2240_14 : search (blocks.drop 5) 2240 [14] = true := by
  exact mergeYes (by decide) (by decide) c6_2240_14 c6_2505_19_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c4_2240_14 : search (blocks.drop 4) 2240 [14] = true := by
  exact mergeNo (by decide) c5_2240_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c3_0_empty : search (blocks.drop 3) 0 [] = true := by
  exact mergeYes (by decide) (by decide) c4_0_empty c4_2240_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c10_2054_13 : search (blocks.drop 10) 2054 [13] = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c9_2054_13 : search (blocks.drop 9) 2054 [13] = true := by
  exact mergeNo (by decide) c10_2054_13
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c8_2054_13 : search (blocks.drop 8) 2054 [13] = true := by
  exact mergeNo (by decide) c9_2054_13
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c10_6470_22_13 : search (blocks.drop 10) 6470 [22, 13] = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c9_6470_22_13 : search (blocks.drop 9) 6470 [22, 13] = true := by
  exact mergeNo (by decide) c10_6470_22_13
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c8_6470_22_13 : search (blocks.drop 8) 6470 [22, 13] = true := by
  exact mergeNo (by decide) c9_6470_22_13
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c7_2054_13 : search (blocks.drop 7) 2054 [13] = true := by
  exact mergeYes (by decide) (by decide) c8_2054_13 c8_6470_22_13
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c6_2054_13 : search (blocks.drop 6) 2054 [13] = true := by
  exact mergeNo (by decide) c7_2054_13
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c10_2319_19_13 : search (blocks.drop 10) 2319 [19, 13] = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c9_2319_19_13 : search (blocks.drop 9) 2319 [19, 13] = true := by
  exact mergeNo (by decide) c10_2319_19_13
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c8_2319_19_13 : search (blocks.drop 8) 2319 [19, 13] = true := by
  exact mergeNo (by decide) c9_2319_19_13
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c7_2319_19_13 : search (blocks.drop 7) 2319 [19, 13] = true := by
  exact mergeNo (by decide) c8_2319_19_13
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c6_2319_19_13 : search (blocks.drop 6) 2319 [19, 13] = true := by
  exact mergeNo (by decide) c7_2319_19_13
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c5_2054_13 : search (blocks.drop 5) 2054 [13] = true := by
  exact mergeYes (by decide) (by decide) c6_2054_13 c6_2319_19_13
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c4_2054_13 : search (blocks.drop 4) 2054 [13] = true := by
  exact mergeNo (by decide) c5_2054_13
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c3_2054_13 : search (blocks.drop 3) 2054 [13] = true := by
  exact mergeNo (by decide) c4_2054_13
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c2_0_empty : search (blocks.drop 2) 0 [] = true := by
  exact mergeYes (by decide) (by decide) c3_0_empty c3_2054_13
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c10_133_11 : search (blocks.drop 10) 133 [11] = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c9_133_11 : search (blocks.drop 9) 133 [11] = true := by
  exact mergeNo (by decide) c10_133_11
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c8_133_11 : search (blocks.drop 8) 133 [11] = true := by
  exact mergeNo (by decide) c9_133_11
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c10_4549_22_11 : search (blocks.drop 10) 4549 [22, 11] = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c9_4549_22_11 : search (blocks.drop 9) 4549 [22, 11] = true := by
  exact mergeNo (by decide) c10_4549_22_11
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c8_4549_22_11 : search (blocks.drop 8) 4549 [22, 11] = true := by
  exact mergeNo (by decide) c9_4549_22_11
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c7_133_11 : search (blocks.drop 7) 133 [11] = true := by
  exact mergeYes (by decide) (by decide) c8_133_11 c8_4549_22_11
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c10_4239_21_11 : search (blocks.drop 10) 4239 [21, 11] = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c9_4239_21_11 : search (blocks.drop 9) 4239 [21, 11] = true := by
  exact mergeNo (by decide) c10_4239_21_11
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c8_4239_21_11 : search (blocks.drop 8) 4239 [21, 11] = true := by
  exact mergeNo (by decide) c9_4239_21_11
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c7_4239_21_11 : search (blocks.drop 7) 4239 [21, 11] = true := by
  exact mergeNo (by decide) c8_4239_21_11
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c6_133_11 : search (blocks.drop 6) 133 [11] = true := by
  exact mergeYes (by decide) (by decide) c7_133_11 c7_4239_21_11
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c5_133_11 : search (blocks.drop 5) 133 [11] = true := by
  exact mergeNo (by decide) c6_133_11
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c4_133_11 : search (blocks.drop 4) 133 [11] = true := by
  exact mergeNo (by decide) c5_133_11
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c3_133_11 : search (blocks.drop 3) 133 [11] = true := by
  exact mergeNo (by decide) c4_133_11
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c2_133_11 : search (blocks.drop 2) 133 [11] = true := by
  exact mergeNo (by decide) c3_133_11
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c1_0_empty : search (blocks.drop 1) 0 [] = true := by
  exact mergeYes (by decide) (by decide) c2_0_empty c2_133_11
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c10_67_7 : search (blocks.drop 10) 67 [7] = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c10_32847_25_7 : search (blocks.drop 10) 32847 [25, 7] = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c9_67_7 : search (blocks.drop 9) 67 [7] = true := by
  exact mergeYes (by decide) (by decide) c10_67_7 c10_32847_25_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c8_67_7 : search (blocks.drop 8) 67 [7] = true := by
  exact mergeNo (by decide) c9_67_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c7_67_7 : search (blocks.drop 7) 67 [7] = true := by
  exact mergeNo (by decide) c8_67_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c6_67_7 : search (blocks.drop 6) 67 [7] = true := by
  exact mergeNo (by decide) c7_67_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c5_67_7 : search (blocks.drop 5) 67 [7] = true := by
  exact mergeNo (by decide) c6_67_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c4_67_7 : search (blocks.drop 4) 67 [7] = true := by
  exact mergeNo (by decide) c5_67_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c3_67_7 : search (blocks.drop 3) 67 [7] = true := by
  exact mergeNo (by decide) c4_67_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c2_67_7 : search (blocks.drop 2) 67 [7] = true := by
  exact mergeNo (by decide) c3_67_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c1_67_7 : search (blocks.drop 1) 67 [7] = true := by
  exact mergeNo (by decide) c2_67_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c0_0_empty : search (blocks.drop 0) 0 [] = true := by
  exact mergeYes (by decide) (by decide) c1_0_empty c1_67_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma no_bad_pack : search blocks 0 [] = true := c0_0_empty
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pairAt_inj : Function.Injective pairAt := by
  have h : ∀ i j : Edge, pairAt i = pairAt j → i = j := by decide
  exact fun _ _ => h _ _

private noncomputable def hit (p : Vertex → Pt) (e : Edge) : Finset Vertex := by
  classical
  exact Finset.univ.filter fun k => p k ∈ line[ℝ, p (pairAt e).1, p (pairAt e).2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma mem_hit {p : Vertex → Pt} {e : Edge} {i : Vertex} : i ∈ hit p e ↔
    p i ∈ line[ℝ, p (pairAt e).1, p (pairAt e).2] := by simp [hit]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma hit_left (p : Vertex → Pt) (e : Edge) : (pairAt e).1 ∈ hit p e :=
  mem_hit.mpr (left_mem_affineSpan_pair _ _ _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma hit_right (p : Vertex → Pt) (e : Edge) : (pairAt e).2 ∈ hit p e :=
  mem_hit.mpr (right_mem_affineSpan_pair _ _ _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma hit_unique {p : Vertex → Pt} (hp : Function.Injective p) {e f : Edge} {i j : Vertex}
    (hne : i ≠ j) (ei : i ∈ hit p e) (ej : j ∈ hit p e) (fi : i ∈ hit p f) (fj : j ∈ hit p f) :
    hit p e = hit p f := by
  have hne' := fun h => hne (hp h)
  have he := affineSpan_pair_eq_of_mem_of_mem_of_ne (mem_hit.mp ei) (mem_hit.mp ej) hne'
  have hf := affineSpan_pair_eq_of_mem_of_mem_of_ne (mem_hit.mp fi) (mem_hit.mp fj) hne'
  ext k
  simp only [mem_hit]
  rw [← he, ← hf]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma hit_bound {p : Vertex → Pt} {S : Finset Pt} (hp : Set.range p = (S : Set Pt))
    (hS : ¬ Collinear ℝ (S : Set Pt)) (e : Edge) : (hit p e).card ≤ 6 := by
  by_contra! h
  have hc := Finset.card_le_univ (hit p e)
  have h7 : (hit p e).card = Fintype.card Vertex := by simp at hc ⊢; omega
  have hu := (Finset.card_eq_iff_eq_univ _).mp h7
  apply hS
  rw [← hp]
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨p (pairAt e).1,
    p (pairAt e).2 -ᵥ p (pairAt e).1, ?_⟩
  rintro _ ⟨i,rfl⟩
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
    (mem_hit.mp (show i ∈ hit p e by rw [hu]; simp))
  exact ⟨t, by simpa only [AffineMap.lineMap_apply] using ht.symm⟩

private noncomputable def chosen (p : Vertex → Pt) (b : Block) : Bool := by
  classical
  exact decide (∃ e : Edge, hit p e = vertices b)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma chosen_iff {p : Vertex → Pt} {b : Block} : chosen p b = true ↔ ∃ e : Edge, hit p e = vertices b := by
  classical simp [chosen]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma chosen_disjoint {p : Vertex → Pt} (hp : Function.Injective p)
    {b c : Block} (hb : chosen p b = true) (hc : chosen p c = true) (hne : b ≠ c)
    (e : Edge) (he : hasTwo b e) (hf : hasTwo c e) : False := by
  obtain ⟨u, hu⟩ := chosen_iff.mp hb
  obtain ⟨v, hv⟩ := chosen_iff.mp hc
  obtain ⟨hi,hj⟩ := he
  obtain ⟨hki,hkj⟩ := hf
  rw [← hu] at hi hj
  rw [← hv] at hki hkj
  apply hne
  have h := hit_unique hp (pairAt_lt e).ne hi hj hki hkj
  rw [hu,hv] at h
  have hh : Function.Injective vertices := by
    intro b c h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 7
    · have h' : (⟨i,hi⟩ : Vertex) ∈ vertices b ↔ (⟨i,hi⟩ : Vertex) ∈ vertices c := by rw [h]
      simp only [vertices, Finset.mem_filter, Finset.mem_univ, true_and] at h'
      cases hb : b.val.testBit i <;> cases hc : c.val.testBit i <;> simp_all
    · have hpow : 128 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : 7 ≤ i)
      rw [Nat.testBit_lt_two_pow (b.isLt.trans_le hpow), Nat.testBit_lt_two_pow (c.isLt.trans_le hpow)]
  exact hh h

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma good_witness (bs : List Block) (h : good bs = true) :
    ∃ r ∈ rows, r.1 = bs := by
  simp [good, List.any_eq_true] at h
  obtain ⟨f, hf⟩ := h
  exact ⟨(bs,f), hf, rfl⟩

private abbrev Shape := Fin 7 → Vertex
private def tripleIn (bs : List Block) (a b c : Vertex) : Prop :=
  ∃ q ∈ bs, a ∈ vertices q ∧ b ∈ vertices q ∧ c ∈ vertices q
private def separates (bs : List Block) (a b c : Vertex) : Prop :=
  ∃ q ∈ bs, a ∈ vertices q ∧ b ∈ vertices q ∧ c ∉ vertices q

private def rowValid (r : List Block × Shape) : Prop := Function.Injective r.2 ∧
    separates r.1 (r.2 0) (r.2 1) (r.2 2) ∧
    tripleIn r.1 (r.2 0) (r.2 1) (r.2 3) ∧
    tripleIn r.1 (r.2 0) (r.2 2) (r.2 4) ∧
    tripleIn r.1 (r.2 1) (r.2 2) (r.2 5) ∧
    tripleIn r.1 (r.2 0) (r.2 5) (r.2 6) ∧
    tripleIn r.1 (r.2 1) (r.2 4) (r.2 6) ∧
    tripleIn r.1 (r.2 2) (r.2 3) (r.2 6) ∧
    tripleIn r.1 (r.2 3) (r.2 4) (r.2 5)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma row_cert_0 : rowValid ([97, 82, 76, 52, 42, 25, 7], ![0, 1, 3, 2, 4, 5, 6]) := by
  exact ⟨(by
    change ∀ a b : Fin 7, (![ 0, 1, 3, 2, 4, 5, 6 ] : Fin 7 → Vertex) a = (![ 0, 1, 3, 2, 4, 5, 6 ] : Fin 7 → Vertex) b → a = b
    decide),
    ⟨7, by decide, by decide, by decide, by decide⟩,
    ⟨7, by decide, by decide, by decide, by decide⟩,
    ⟨25, by decide, by decide, by decide, by decide⟩,
    ⟨42, by decide, by decide, by decide, by decide⟩,
    ⟨97, by decide, by decide, by decide, by decide⟩,
    ⟨82, by decide, by decide, by decide, by decide⟩,
    ⟨76, by decide, by decide, by decide, by decide⟩,
    ⟨52, by decide, by decide, by decide, by decide⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma row_cert_1 : rowValid ([97, 84, 74, 50, 44, 25, 7], ![0, 1, 3, 2, 4, 6, 5]) := by
  exact ⟨(by
    change ∀ a b : Fin 7, (![ 0, 1, 3, 2, 4, 6, 5 ] : Fin 7 → Vertex) a = (![ 0, 1, 3, 2, 4, 6, 5 ] : Fin 7 → Vertex) b → a = b
    decide),
    ⟨7, by decide, by decide, by decide, by decide⟩,
    ⟨7, by decide, by decide, by decide, by decide⟩,
    ⟨25, by decide, by decide, by decide, by decide⟩,
    ⟨74, by decide, by decide, by decide, by decide⟩,
    ⟨97, by decide, by decide, by decide, by decide⟩,
    ⟨50, by decide, by decide, by decide, by decide⟩,
    ⟨44, by decide, by decide, by decide, by decide⟩,
    ⟨84, by decide, by decide, by decide, by decide⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma row_cert_2 : rowValid ([98, 81, 76, 52, 41, 26, 7], ![0, 1, 3, 2, 5, 4, 6]) := by
  exact ⟨(by
    change ∀ a b : Fin 7, (![ 0, 1, 3, 2, 5, 4, 6 ] : Fin 7 → Vertex) a = (![ 0, 1, 3, 2, 5, 4, 6 ] : Fin 7 → Vertex) b → a = b
    decide),
    ⟨7, by decide, by decide, by decide, by decide⟩,
    ⟨7, by decide, by decide, by decide, by decide⟩,
    ⟨41, by decide, by decide, by decide, by decide⟩,
    ⟨26, by decide, by decide, by decide, by decide⟩,
    ⟨81, by decide, by decide, by decide, by decide⟩,
    ⟨98, by decide, by decide, by decide, by decide⟩,
    ⟨76, by decide, by decide, by decide, by decide⟩,
    ⟨52, by decide, by decide, by decide, by decide⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma row_cert_3 : rowValid ([98, 84, 73, 49, 44, 26, 7], ![0, 1, 3, 2, 6, 4, 5]) := by
  exact ⟨(by
    change ∀ a b : Fin 7, (![ 0, 1, 3, 2, 6, 4, 5 ] : Fin 7 → Vertex) a = (![ 0, 1, 3, 2, 6, 4, 5 ] : Fin 7 → Vertex) b → a = b
    decide),
    ⟨7, by decide, by decide, by decide, by decide⟩,
    ⟨7, by decide, by decide, by decide, by decide⟩,
    ⟨73, by decide, by decide, by decide, by decide⟩,
    ⟨26, by decide, by decide, by decide, by decide⟩,
    ⟨49, by decide, by decide, by decide, by decide⟩,
    ⟨98, by decide, by decide, by decide, by decide⟩,
    ⟨44, by decide, by decide, by decide, by decide⟩,
    ⟨84, by decide, by decide, by decide, by decide⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma row_cert_4 : rowValid ([100, 81, 74, 50, 41, 28, 7], ![0, 1, 3, 2, 5, 6, 4]) := by
  exact ⟨(by
    change ∀ a b : Fin 7, (![ 0, 1, 3, 2, 5, 6, 4 ] : Fin 7 → Vertex) a = (![ 0, 1, 3, 2, 5, 6, 4 ] : Fin 7 → Vertex) b → a = b
    decide),
    ⟨7, by decide, by decide, by decide, by decide⟩,
    ⟨7, by decide, by decide, by decide, by decide⟩,
    ⟨41, by decide, by decide, by decide, by decide⟩,
    ⟨74, by decide, by decide, by decide, by decide⟩,
    ⟨81, by decide, by decide, by decide, by decide⟩,
    ⟨50, by decide, by decide, by decide, by decide⟩,
    ⟨28, by decide, by decide, by decide, by decide⟩,
    ⟨100, by decide, by decide, by decide, by decide⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma row_cert_5 : rowValid ([100, 82, 73, 49, 42, 28, 7], ![0, 1, 3, 2, 6, 5, 4]) := by
  exact ⟨(by
    change ∀ a b : Fin 7, (![ 0, 1, 3, 2, 6, 5, 4 ] : Fin 7 → Vertex) a = (![ 0, 1, 3, 2, 6, 5, 4 ] : Fin 7 → Vertex) b → a = b
    decide),
    ⟨7, by decide, by decide, by decide, by decide⟩,
    ⟨7, by decide, by decide, by decide, by decide⟩,
    ⟨73, by decide, by decide, by decide, by decide⟩,
    ⟨42, by decide, by decide, by decide, by decide⟩,
    ⟨49, by decide, by decide, by decide, by decide⟩,
    ⟨82, by decide, by decide, by decide, by decide⟩,
    ⟨28, by decide, by decide, by decide, by decide⟩,
    ⟨100, by decide, by decide, by decide, by decide⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma row_cert_6 : rowValid ([97, 82, 76, 56, 38, 21, 11], ![0, 1, 2, 3, 4, 5, 6]) := by
  exact ⟨(by
    change ∀ a b : Fin 7, (![ 0, 1, 2, 3, 4, 5, 6 ] : Fin 7 → Vertex) a = (![ 0, 1, 2, 3, 4, 5, 6 ] : Fin 7 → Vertex) b → a = b
    decide),
    ⟨11, by decide, by decide, by decide, by decide⟩,
    ⟨11, by decide, by decide, by decide, by decide⟩,
    ⟨21, by decide, by decide, by decide, by decide⟩,
    ⟨38, by decide, by decide, by decide, by decide⟩,
    ⟨97, by decide, by decide, by decide, by decide⟩,
    ⟨82, by decide, by decide, by decide, by decide⟩,
    ⟨76, by decide, by decide, by decide, by decide⟩,
    ⟨56, by decide, by decide, by decide, by decide⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma row_cert_7 : rowValid ([97, 88, 70, 50, 44, 21, 11], ![0, 1, 2, 3, 4, 6, 5]) := by
  exact ⟨(by
    change ∀ a b : Fin 7, (![ 0, 1, 2, 3, 4, 6, 5 ] : Fin 7 → Vertex) a = (![ 0, 1, 2, 3, 4, 6, 5 ] : Fin 7 → Vertex) b → a = b
    decide),
    ⟨11, by decide, by decide, by decide, by decide⟩,
    ⟨11, by decide, by decide, by decide, by decide⟩,
    ⟨21, by decide, by decide, by decide, by decide⟩,
    ⟨70, by decide, by decide, by decide, by decide⟩,
    ⟨97, by decide, by decide, by decide, by decide⟩,
    ⟨50, by decide, by decide, by decide, by decide⟩,
    ⟨44, by decide, by decide, by decide, by decide⟩,
    ⟨88, by decide, by decide, by decide, by decide⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma row_cert_8 : rowValid ([98, 81, 76, 56, 37, 22, 11], ![0, 1, 2, 3, 5, 4, 6]) := by
  exact ⟨(by
    change ∀ a b : Fin 7, (![ 0, 1, 2, 3, 5, 4, 6 ] : Fin 7 → Vertex) a = (![ 0, 1, 2, 3, 5, 4, 6 ] : Fin 7 → Vertex) b → a = b
    decide),
    ⟨11, by decide, by decide, by decide, by decide⟩,
    ⟨11, by decide, by decide, by decide, by decide⟩,
    ⟨37, by decide, by decide, by decide, by decide⟩,
    ⟨22, by decide, by decide, by decide, by decide⟩,
    ⟨81, by decide, by decide, by decide, by decide⟩,
    ⟨98, by decide, by decide, by decide, by decide⟩,
    ⟨76, by decide, by decide, by decide, by decide⟩,
    ⟨56, by decide, by decide, by decide, by decide⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma row_cert_9 : rowValid ([98, 88, 69, 49, 44, 22, 11], ![0, 1, 2, 3, 6, 4, 5]) := by
  exact ⟨(by
    change ∀ a b : Fin 7, (![ 0, 1, 2, 3, 6, 4, 5 ] : Fin 7 → Vertex) a = (![ 0, 1, 2, 3, 6, 4, 5 ] : Fin 7 → Vertex) b → a = b
    decide),
    ⟨11, by decide, by decide, by decide, by decide⟩,
    ⟨11, by decide, by decide, by decide, by decide⟩,
    ⟨69, by decide, by decide, by decide, by decide⟩,
    ⟨22, by decide, by decide, by decide, by decide⟩,
    ⟨49, by decide, by decide, by decide, by decide⟩,
    ⟨98, by decide, by decide, by decide, by decide⟩,
    ⟨44, by decide, by decide, by decide, by decide⟩,
    ⟨88, by decide, by decide, by decide, by decide⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma row_cert_10 : rowValid ([104, 81, 70, 50, 37, 28, 11], ![0, 1, 2, 3, 5, 6, 4]) := by
  exact ⟨(by
    change ∀ a b : Fin 7, (![ 0, 1, 2, 3, 5, 6, 4 ] : Fin 7 → Vertex) a = (![ 0, 1, 2, 3, 5, 6, 4 ] : Fin 7 → Vertex) b → a = b
    decide),
    ⟨11, by decide, by decide, by decide, by decide⟩,
    ⟨11, by decide, by decide, by decide, by decide⟩,
    ⟨37, by decide, by decide, by decide, by decide⟩,
    ⟨70, by decide, by decide, by decide, by decide⟩,
    ⟨81, by decide, by decide, by decide, by decide⟩,
    ⟨50, by decide, by decide, by decide, by decide⟩,
    ⟨28, by decide, by decide, by decide, by decide⟩,
    ⟨104, by decide, by decide, by decide, by decide⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma row_cert_11 : rowValid ([104, 82, 69, 49, 38, 28, 11], ![0, 1, 2, 3, 6, 5, 4]) := by
  exact ⟨(by
    change ∀ a b : Fin 7, (![ 0, 1, 2, 3, 6, 5, 4 ] : Fin 7 → Vertex) a = (![ 0, 1, 2, 3, 6, 5, 4 ] : Fin 7 → Vertex) b → a = b
    decide),
    ⟨11, by decide, by decide, by decide, by decide⟩,
    ⟨11, by decide, by decide, by decide, by decide⟩,
    ⟨69, by decide, by decide, by decide, by decide⟩,
    ⟨38, by decide, by decide, by decide, by decide⟩,
    ⟨49, by decide, by decide, by decide, by decide⟩,
    ⟨82, by decide, by decide, by decide, by decide⟩,
    ⟨28, by decide, by decide, by decide, by decide⟩,
    ⟨104, by decide, by decide, by decide, by decide⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma row_cert_12 : rowValid ([97, 84, 74, 56, 38, 19, 13], ![0, 1, 2, 4, 3, 5, 6]) := by
  exact ⟨(by
    change ∀ a b : Fin 7, (![ 0, 1, 2, 4, 3, 5, 6 ] : Fin 7 → Vertex) a = (![ 0, 1, 2, 4, 3, 5, 6 ] : Fin 7 → Vertex) b → a = b
    decide),
    ⟨19, by decide, by decide, by decide, by decide⟩,
    ⟨19, by decide, by decide, by decide, by decide⟩,
    ⟨13, by decide, by decide, by decide, by decide⟩,
    ⟨38, by decide, by decide, by decide, by decide⟩,
    ⟨97, by decide, by decide, by decide, by decide⟩,
    ⟨74, by decide, by decide, by decide, by decide⟩,
    ⟨84, by decide, by decide, by decide, by decide⟩,
    ⟨56, by decide, by decide, by decide, by decide⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma row_cert_13 : rowValid ([97, 88, 70, 52, 42, 19, 13], ![0, 1, 2, 4, 3, 6, 5]) := by
  exact ⟨(by
    change ∀ a b : Fin 7, (![ 0, 1, 2, 4, 3, 6, 5 ] : Fin 7 → Vertex) a = (![ 0, 1, 2, 4, 3, 6, 5 ] : Fin 7 → Vertex) b → a = b
    decide),
    ⟨19, by decide, by decide, by decide, by decide⟩,
    ⟨19, by decide, by decide, by decide, by decide⟩,
    ⟨13, by decide, by decide, by decide, by decide⟩,
    ⟨70, by decide, by decide, by decide, by decide⟩,
    ⟨97, by decide, by decide, by decide, by decide⟩,
    ⟨42, by decide, by decide, by decide, by decide⟩,
    ⟨52, by decide, by decide, by decide, by decide⟩,
    ⟨88, by decide, by decide, by decide, by decide⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma row_cert_14 : rowValid ([100, 81, 74, 56, 35, 22, 13], ![0, 1, 2, 5, 3, 4, 6]) := by
  exact ⟨(by
    change ∀ a b : Fin 7, (![ 0, 1, 2, 5, 3, 4, 6 ] : Fin 7 → Vertex) a = (![ 0, 1, 2, 5, 3, 4, 6 ] : Fin 7 → Vertex) b → a = b
    decide),
    ⟨35, by decide, by decide, by decide, by decide⟩,
    ⟨35, by decide, by decide, by decide, by decide⟩,
    ⟨13, by decide, by decide, by decide, by decide⟩,
    ⟨22, by decide, by decide, by decide, by decide⟩,
    ⟨81, by decide, by decide, by decide, by decide⟩,
    ⟨74, by decide, by decide, by decide, by decide⟩,
    ⟨100, by decide, by decide, by decide, by decide⟩,
    ⟨56, by decide, by decide, by decide, by decide⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma row_cert_15 : rowValid ([100, 88, 67, 49, 42, 22, 13], ![0, 1, 2, 6, 3, 4, 5]) := by
  exact ⟨(by
    change ∀ a b : Fin 7, (![ 0, 1, 2, 6, 3, 4, 5 ] : Fin 7 → Vertex) a = (![ 0, 1, 2, 6, 3, 4, 5 ] : Fin 7 → Vertex) b → a = b
    decide),
    ⟨67, by decide, by decide, by decide, by decide⟩,
    ⟨67, by decide, by decide, by decide, by decide⟩,
    ⟨13, by decide, by decide, by decide, by decide⟩,
    ⟨22, by decide, by decide, by decide, by decide⟩,
    ⟨49, by decide, by decide, by decide, by decide⟩,
    ⟨42, by decide, by decide, by decide, by decide⟩,
    ⟨100, by decide, by decide, by decide, by decide⟩,
    ⟨88, by decide, by decide, by decide, by decide⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma row_cert_16 : rowValid ([104, 81, 70, 52, 35, 26, 13], ![0, 1, 2, 5, 3, 6, 4]) := by
  exact ⟨(by
    change ∀ a b : Fin 7, (![ 0, 1, 2, 5, 3, 6, 4 ] : Fin 7 → Vertex) a = (![ 0, 1, 2, 5, 3, 6, 4 ] : Fin 7 → Vertex) b → a = b
    decide),
    ⟨35, by decide, by decide, by decide, by decide⟩,
    ⟨35, by decide, by decide, by decide, by decide⟩,
    ⟨13, by decide, by decide, by decide, by decide⟩,
    ⟨70, by decide, by decide, by decide, by decide⟩,
    ⟨81, by decide, by decide, by decide, by decide⟩,
    ⟨26, by decide, by decide, by decide, by decide⟩,
    ⟨52, by decide, by decide, by decide, by decide⟩,
    ⟨104, by decide, by decide, by decide, by decide⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma row_cert_17 : rowValid ([104, 84, 67, 49, 38, 26, 13], ![0, 1, 2, 6, 3, 5, 4]) := by
  exact ⟨(by
    change ∀ a b : Fin 7, (![ 0, 1, 2, 6, 3, 5, 4 ] : Fin 7 → Vertex) a = (![ 0, 1, 2, 6, 3, 5, 4 ] : Fin 7 → Vertex) b → a = b
    decide),
    ⟨67, by decide, by decide, by decide, by decide⟩,
    ⟨67, by decide, by decide, by decide, by decide⟩,
    ⟨13, by decide, by decide, by decide, by decide⟩,
    ⟨38, by decide, by decide, by decide, by decide⟩,
    ⟨49, by decide, by decide, by decide, by decide⟩,
    ⟨26, by decide, by decide, by decide, by decide⟩,
    ⟨84, by decide, by decide, by decide, by decide⟩,
    ⟨104, by decide, by decide, by decide, by decide⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma row_cert_18 : rowValid ([98, 84, 73, 56, 37, 19, 14], ![0, 1, 2, 4, 5, 3, 6]) := by
  exact ⟨(by
    change ∀ a b : Fin 7, (![ 0, 1, 2, 4, 5, 3, 6 ] : Fin 7 → Vertex) a = (![ 0, 1, 2, 4, 5, 3, 6 ] : Fin 7 → Vertex) b → a = b
    decide),
    ⟨19, by decide, by decide, by decide, by decide⟩,
    ⟨19, by decide, by decide, by decide, by decide⟩,
    ⟨37, by decide, by decide, by decide, by decide⟩,
    ⟨14, by decide, by decide, by decide, by decide⟩,
    ⟨73, by decide, by decide, by decide, by decide⟩,
    ⟨98, by decide, by decide, by decide, by decide⟩,
    ⟨84, by decide, by decide, by decide, by decide⟩,
    ⟨56, by decide, by decide, by decide, by decide⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma row_cert_19 : rowValid ([98, 88, 69, 52, 41, 19, 14], ![0, 1, 2, 4, 6, 3, 5]) := by
  exact ⟨(by
    change ∀ a b : Fin 7, (![ 0, 1, 2, 4, 6, 3, 5 ] : Fin 7 → Vertex) a = (![ 0, 1, 2, 4, 6, 3, 5 ] : Fin 7 → Vertex) b → a = b
    decide),
    ⟨19, by decide, by decide, by decide, by decide⟩,
    ⟨19, by decide, by decide, by decide, by decide⟩,
    ⟨69, by decide, by decide, by decide, by decide⟩,
    ⟨14, by decide, by decide, by decide, by decide⟩,
    ⟨41, by decide, by decide, by decide, by decide⟩,
    ⟨98, by decide, by decide, by decide, by decide⟩,
    ⟨52, by decide, by decide, by decide, by decide⟩,
    ⟨88, by decide, by decide, by decide, by decide⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma row_cert_20 : rowValid ([100, 82, 73, 56, 35, 21, 14], ![0, 1, 2, 5, 4, 3, 6]) := by
  exact ⟨(by
    change ∀ a b : Fin 7, (![ 0, 1, 2, 5, 4, 3, 6 ] : Fin 7 → Vertex) a = (![ 0, 1, 2, 5, 4, 3, 6 ] : Fin 7 → Vertex) b → a = b
    decide),
    ⟨35, by decide, by decide, by decide, by decide⟩,
    ⟨35, by decide, by decide, by decide, by decide⟩,
    ⟨21, by decide, by decide, by decide, by decide⟩,
    ⟨14, by decide, by decide, by decide, by decide⟩,
    ⟨73, by decide, by decide, by decide, by decide⟩,
    ⟨82, by decide, by decide, by decide, by decide⟩,
    ⟨100, by decide, by decide, by decide, by decide⟩,
    ⟨56, by decide, by decide, by decide, by decide⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma row_cert_21 : rowValid ([100, 88, 67, 50, 41, 21, 14], ![0, 1, 2, 6, 4, 3, 5]) := by
  exact ⟨(by
    change ∀ a b : Fin 7, (![ 0, 1, 2, 6, 4, 3, 5 ] : Fin 7 → Vertex) a = (![ 0, 1, 2, 6, 4, 3, 5 ] : Fin 7 → Vertex) b → a = b
    decide),
    ⟨67, by decide, by decide, by decide, by decide⟩,
    ⟨67, by decide, by decide, by decide, by decide⟩,
    ⟨21, by decide, by decide, by decide, by decide⟩,
    ⟨14, by decide, by decide, by decide, by decide⟩,
    ⟨41, by decide, by decide, by decide, by decide⟩,
    ⟨50, by decide, by decide, by decide, by decide⟩,
    ⟨100, by decide, by decide, by decide, by decide⟩,
    ⟨88, by decide, by decide, by decide, by decide⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma row_cert_22 : rowValid ([104, 82, 69, 52, 35, 25, 14], ![0, 1, 2, 5, 6, 3, 4]) := by
  exact ⟨(by
    change ∀ a b : Fin 7, (![ 0, 1, 2, 5, 6, 3, 4 ] : Fin 7 → Vertex) a = (![ 0, 1, 2, 5, 6, 3, 4 ] : Fin 7 → Vertex) b → a = b
    decide),
    ⟨35, by decide, by decide, by decide, by decide⟩,
    ⟨35, by decide, by decide, by decide, by decide⟩,
    ⟨69, by decide, by decide, by decide, by decide⟩,
    ⟨14, by decide, by decide, by decide, by decide⟩,
    ⟨25, by decide, by decide, by decide, by decide⟩,
    ⟨82, by decide, by decide, by decide, by decide⟩,
    ⟨52, by decide, by decide, by decide, by decide⟩,
    ⟨104, by decide, by decide, by decide, by decide⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma row_cert_23 : rowValid ([104, 84, 67, 50, 37, 25, 14], ![0, 1, 2, 6, 5, 3, 4]) := by
  exact ⟨(by
    change ∀ a b : Fin 7, (![ 0, 1, 2, 6, 5, 3, 4 ] : Fin 7 → Vertex) a = (![ 0, 1, 2, 6, 5, 3, 4 ] : Fin 7 → Vertex) b → a = b
    decide),
    ⟨67, by decide, by decide, by decide, by decide⟩,
    ⟨67, by decide, by decide, by decide, by decide⟩,
    ⟨37, by decide, by decide, by decide, by decide⟩,
    ⟨14, by decide, by decide, by decide, by decide⟩,
    ⟨25, by decide, by decide, by decide, by decide⟩,
    ⟨50, by decide, by decide, by decide, by decide⟩,
    ⟨84, by decide, by decide, by decide, by decide⟩,
    ⟨104, by decide, by decide, by decide, by decide⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma row_cert_24 : rowValid ([112, 73, 70, 42, 37, 28, 19], ![0, 1, 2, 4, 5, 6, 3]) := by
  exact ⟨(by
    change ∀ a b : Fin 7, (![ 0, 1, 2, 4, 5, 6, 3 ] : Fin 7 → Vertex) a = (![ 0, 1, 2, 4, 5, 6, 3 ] : Fin 7 → Vertex) b → a = b
    decide),
    ⟨19, by decide, by decide, by decide, by decide⟩,
    ⟨19, by decide, by decide, by decide, by decide⟩,
    ⟨37, by decide, by decide, by decide, by decide⟩,
    ⟨70, by decide, by decide, by decide, by decide⟩,
    ⟨73, by decide, by decide, by decide, by decide⟩,
    ⟨42, by decide, by decide, by decide, by decide⟩,
    ⟨28, by decide, by decide, by decide, by decide⟩,
    ⟨112, by decide, by decide, by decide, by decide⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma row_cert_25 : rowValid ([112, 74, 69, 41, 38, 28, 19], ![0, 1, 2, 4, 6, 5, 3]) := by
  exact ⟨(by
    change ∀ a b : Fin 7, (![ 0, 1, 2, 4, 6, 5, 3 ] : Fin 7 → Vertex) a = (![ 0, 1, 2, 4, 6, 5, 3 ] : Fin 7 → Vertex) b → a = b
    decide),
    ⟨19, by decide, by decide, by decide, by decide⟩,
    ⟨19, by decide, by decide, by decide, by decide⟩,
    ⟨69, by decide, by decide, by decide, by decide⟩,
    ⟨38, by decide, by decide, by decide, by decide⟩,
    ⟨41, by decide, by decide, by decide, by decide⟩,
    ⟨74, by decide, by decide, by decide, by decide⟩,
    ⟨28, by decide, by decide, by decide, by decide⟩,
    ⟨112, by decide, by decide, by decide, by decide⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma row_cert_26 : rowValid ([112, 73, 70, 44, 35, 26, 21], ![0, 1, 2, 5, 4, 6, 3]) := by
  exact ⟨(by
    change ∀ a b : Fin 7, (![ 0, 1, 2, 5, 4, 6, 3 ] : Fin 7 → Vertex) a = (![ 0, 1, 2, 5, 4, 6, 3 ] : Fin 7 → Vertex) b → a = b
    decide),
    ⟨35, by decide, by decide, by decide, by decide⟩,
    ⟨35, by decide, by decide, by decide, by decide⟩,
    ⟨21, by decide, by decide, by decide, by decide⟩,
    ⟨70, by decide, by decide, by decide, by decide⟩,
    ⟨73, by decide, by decide, by decide, by decide⟩,
    ⟨26, by decide, by decide, by decide, by decide⟩,
    ⟨44, by decide, by decide, by decide, by decide⟩,
    ⟨112, by decide, by decide, by decide, by decide⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma row_cert_27 : rowValid ([112, 76, 67, 41, 38, 26, 21], ![0, 1, 2, 6, 4, 5, 3]) := by
  exact ⟨(by
    change ∀ a b : Fin 7, (![ 0, 1, 2, 6, 4, 5, 3 ] : Fin 7 → Vertex) a = (![ 0, 1, 2, 6, 4, 5, 3 ] : Fin 7 → Vertex) b → a = b
    decide),
    ⟨67, by decide, by decide, by decide, by decide⟩,
    ⟨67, by decide, by decide, by decide, by decide⟩,
    ⟨21, by decide, by decide, by decide, by decide⟩,
    ⟨38, by decide, by decide, by decide, by decide⟩,
    ⟨41, by decide, by decide, by decide, by decide⟩,
    ⟨26, by decide, by decide, by decide, by decide⟩,
    ⟨76, by decide, by decide, by decide, by decide⟩,
    ⟨112, by decide, by decide, by decide, by decide⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma row_cert_28 : rowValid ([112, 74, 69, 44, 35, 25, 22], ![0, 1, 2, 5, 6, 4, 3]) := by
  exact ⟨(by
    change ∀ a b : Fin 7, (![ 0, 1, 2, 5, 6, 4, 3 ] : Fin 7 → Vertex) a = (![ 0, 1, 2, 5, 6, 4, 3 ] : Fin 7 → Vertex) b → a = b
    decide),
    ⟨35, by decide, by decide, by decide, by decide⟩,
    ⟨35, by decide, by decide, by decide, by decide⟩,
    ⟨69, by decide, by decide, by decide, by decide⟩,
    ⟨22, by decide, by decide, by decide, by decide⟩,
    ⟨25, by decide, by decide, by decide, by decide⟩,
    ⟨74, by decide, by decide, by decide, by decide⟩,
    ⟨44, by decide, by decide, by decide, by decide⟩,
    ⟨112, by decide, by decide, by decide, by decide⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma row_cert_29 : rowValid ([112, 76, 67, 42, 37, 25, 22], ![0, 1, 2, 6, 5, 4, 3]) := by
  exact ⟨(by
    change ∀ a b : Fin 7, (![ 0, 1, 2, 6, 5, 4, 3 ] : Fin 7 → Vertex) a = (![ 0, 1, 2, 6, 5, 4, 3 ] : Fin 7 → Vertex) b → a = b
    decide),
    ⟨67, by decide, by decide, by decide, by decide⟩,
    ⟨67, by decide, by decide, by decide, by decide⟩,
    ⟨37, by decide, by decide, by decide, by decide⟩,
    ⟨22, by decide, by decide, by decide, by decide⟩,
    ⟨25, by decide, by decide, by decide, by decide⟩,
    ⟨42, by decide, by decide, by decide, by decide⟩,
    ⟨76, by decide, by decide, by decide, by decide⟩,
    ⟨112, by decide, by decide, by decide, by decide⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma rows_ok : ∀ r ∈ rows, rowValid r :=
  List.forall_iff_forall_mem.mp (show List.Forall rowValid rows by
    simp only [rows, List.forall_cons]
    exact ⟨row_cert_0, row_cert_1, row_cert_2, row_cert_3, row_cert_4, row_cert_5, row_cert_6, row_cert_7, row_cert_8, row_cert_9, row_cert_10, row_cert_11, row_cert_12, row_cert_13, row_cert_14, row_cert_15, row_cert_16, row_cert_17, row_cert_18, row_cert_19, row_cert_20, row_cert_21, row_cert_22, row_cert_23, row_cert_24, row_cert_25, row_cert_26, row_cert_27, row_cert_28, row_cert_29, trivial⟩)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma triple_cert {p : Vertex → Pt} (hp : Function.Injective p) {bs : List Block}
    (hs : ∀ q ∈ bs, chosen p q = true) {a b c : Vertex} (hne : a ≠ b)
    (ht : tripleIn bs a b c) : p c ∈ line[ℝ, p a, p b] := by
  obtain ⟨q,hq,ha,hb,hc⟩ := ht
  obtain ⟨e,he⟩ := chosen_iff.mp (hs q hq)
  rw [← he] at ha hb hc
  rw [affineSpan_pair_eq_of_mem_of_mem_of_ne (mem_hit.mp ha) (mem_hit.mp hb) (fun h => hne (hp h))]
  exact mem_hit.mp hc

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma separates_cert {p : Vertex → Pt} (hp : Function.Injective p) {bs : List Block}
    (hs : ∀ q ∈ bs, chosen p q = true) {a b c : Vertex} (hne : a ≠ b)
    (ht : separates bs a b c) : ¬ Collinear ℝ ({p a,p b,p c} : Set Pt) := by
  obtain ⟨q,hq,ha,hb,hc⟩ := ht
  obtain ⟨e,he⟩ := chosen_iff.mp (hs q hq)
  rw [← he] at ha hb hc
  intro h
  have hab : p a ≠ p b := fun heq => hne (hp heq)
  have hline := h.mem_affineSpan_of_mem_of_ne (by simp : p a ∈ ({p a,p b,p c} : Set Pt))
    (by simp : p b ∈ ({p a,p b,p c} : Set Pt)) (by simp : p c ∈ ({p a,p b,p c} : Set Pt)) hab
  rw [affineSpan_pair_eq_of_mem_of_mem_of_ne (mem_hit.mp ha) (mem_hit.mp hb) hab] at hline
  exact hc (mem_hit.mpr hline)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma geom_good_impossible {p : Vertex → Pt} (hp : Function.Injective p) {bs : List Block}
    (hs : ∀ q ∈ bs, chosen p q = true) (hg : good bs = true) : False := by
  obtain ⟨r, hr, he⟩ := good_witness bs hg
  obtain ⟨his,hsep,hd,he',hf,hga,hgb,hgc,hdef⟩ := rows_ok r hr
  have ne {i j : Fin 7} (hn : i ≠ j) : p (r.2 i) ≠ p (r.2 j) := fun h => hn (his (hp h))
  have nn {i j : Fin 7} (hn : i ≠ j) : r.2 i ≠ r.2 j := fun h => hn (his h)
  have hx : ∀ q ∈ r.1, chosen p q = true := by simpa [he] using hs
  exact fano_impossible _ _ _ _ _ _ _ (separates_cert hp hx (nn (by decide)) hsep)
    (triple_cert hp hx (nn (by decide)) hd) (triple_cert hp hx (nn (by decide)) he')
    (triple_cert hp hx (nn (by decide)) hf) (triple_cert hp hx (nn (by decide)) hga)
    (triple_cert hp hx (nn (by decide)) hgb) (triple_cert hp hx (nn (by decide)) hgc)
    (triple_cert hp hx (nn (by decide)) hdef)
    (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide))
    (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma ordinary_bound (no_bad_pack : search blocks 0 [] = true) (S : Finset Pt) (hS : ¬ Collinear ℝ (S : Set Pt)) (h7 : S.card = 7) :
    3 ≤ ordinaryLines S := by
  classical
  let E := (Finset.equivFinOfCardEq h7).symm
  let p : Vertex → Pt := fun i => (E i : Pt)
  have hp : Function.Injective p := fun i j h => E.injective (Subtype.ext h)
  have hpS : Set.range p = (S : Set Pt) := by
    ext x; constructor
    · rintro ⟨i,rfl⟩; exact (E i).property
    · intro hx; obtain ⟨i,hi⟩ := E.surjective ⟨x,hx⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  obtain ⟨m, hm, hb⟩ := search_sound (chosen p) blocks [] 0 (by simp)
    (fun b _ hb c _ hc hne e he hf => chosen_disjoint hp hb hc hne e he hf)
    blocks_nd no_bad_pack
  have h3 : 3 ≤ uncovered m := by
    rcases hm with hm | hm
    · exact hm
    · exact (geom_good_impossible hp (bs := (blocks.filter (chosen p)).reverse)
        (fun q hq => (List.mem_filter.mp (List.mem_reverse.mp hq)).2) (by simpa using hm)).elim
  have ho {e : Edge} (he : m.testBit e.val = false) : ∀ k ∈ hit p e, k = (pairAt e).1 ∨ k = (pairAt e).2 := by
    intro k hk
    by_contra! hne
    have hcard : 3 ≤ (hit p e).card := by
      have hs : ({k,(pairAt e).1,(pairAt e).2} : Finset Vertex) ⊆ hit p e := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact hk
        · exact hit_left p e
        · exact hit_right p e
      have h := Finset.card_le_card hs
      simpa [hne.1, hne.2, (pairAt_lt e).ne] using h
    let b := encode (hit p e)
    have heq : vertices b = hit p e := vertices_encode _
    have hmem : b ∈ blocks := (block_mem b).mpr (heq.symm ▸ ⟨hcard,hit_bound hpS hS e⟩)
    have hsel : chosen p b = true := chosen_iff.mpr ⟨e,heq.symm⟩
    have he' : m.testBit e.val = true := (hb e).mpr (Or.inr ⟨b,List.mem_filter.mpr ⟨hmem,hsel⟩,
      by simpa [hasTwo,heq] using And.intro (hit_left p e) (hit_right p e)⟩)
    simp [he] at he'
  let pair : Edge → Finset Pt := fun e => {p (pairAt e).1,p (pairAt e).2}
  let f : Edge → Set Pt := fun e => pair e
  unfold ordinaryLines
  refine h3.trans (Finset.card_le_card_of_injOn f ?_ ?_)
  · intro e he
    have he' := (Finset.mem_filter.mp he).2
    have hl := Set.mem_range_self (f := p) (pairAt e).1
    have hr := Set.mem_range_self (f := p) (pairAt e).2
    rw [hpS] at hl hr
    have hne : p (pairAt e).1 ≠ p (pairAt e).2 := fun h => (pairAt_lt e).ne (hp h)
    apply Finset.mem_filter.mpr
    constructor
    · simp only [Finset.bind_def, Finset.pure_def, Finset.sup_eq_biUnion, Finset.mem_biUnion,
        Finset.mem_singleton]
      refine ⟨pair e, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair_eq_two_iff.mpr hne⟩, rfl⟩
      intro x hx
      change x ∈ ({p (pairAt e).1,p (pairAt e).2} : Finset Pt) at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · intro x hx hcol
      change x ∈ (pair e : Set Pt)
      obtain ⟨k,rfl⟩ : x ∈ Set.range p := hpS.symm ▸ hx
      have hline : p k ∈ line[ℝ, p (pairAt e).1, p (pairAt e).2] :=
        hcol.mem_affineSpan_of_mem_of_ne (by simp [f,pair]) (by simp [f,pair]) (by simp) hne
      rcases ho he' k (mem_hit.mpr hline) with h | h <;> simp [h,pair]
  · intro e _ g _ hefg
    have hef : pair e = pair g := Finset.coe_injective hefg
    change ({p (pairAt e).1,p (pairAt e).2} : Finset Pt) = {p (pairAt g).1,p (pairAt g).2} at hef
    have hₗ : p (pairAt e).1 ∈ ({p (pairAt g).1,p (pairAt g).2} : Finset Pt) := hef ▸ (by simp)
    have hᵣ : p (pairAt e).2 ∈ ({p (pairAt g).1,p (pairAt g).2} : Finset Pt) := hef ▸ (by simp)
    have hl : (pairAt e).1 = (pairAt g).1 ∨ (pairAt e).1 = (pairAt g).2 := by simpa [hp.eq_iff] using hₗ
    have hr : (pairAt e).2 = (pairAt g).1 ∨ (pairAt e).2 = (pairAt g).2 := by simpa [hp.eq_iff] using hᵣ
    have hel := pairAt_lt e
    have hfl := pairAt_lt g
    apply pairAt_inj
    rcases hl with h | h <;> rcases hr with k | k
    · exact (hel.ne (h.trans k.symm)).elim
    · exact Prod.ext h k
    · have hgf : (pairAt e).2 ≤ (pairAt e).1 := by rw [h,k]; exact hfl.le
      exact (hel.not_ge hgf).elim
    · exact (hel.ne (h.trans k.symm)).elim

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_wp_dirac_motzkin_conjecture_R1.H2 :=
  ordinary_bound no_bad_pack
