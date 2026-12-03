import OMAReductions.R_wp_kusner_conjecture_R2
import Mathlib

/-!
# Proof of `wp-kusner-conjecture.R2.H1`

We prove hypothesis `H1` of reduction `R2` for Kusner's $L^1$ conjecture: if $S \subseteq \mathbb{R}^d$
is an equilateral set in $(\mathbb{R}^d, \ell_1)$ (so every pair of distinct points in $S$ has
$\ell_1$ distance $r$), then for every coordinate $i \in \{0, \dots, d - 1\}$,
$$|S| \le 2 + \sum_{j \ne i} \bigl(|\pi_j(S)| - 1\bigr),$$
where $\pi_j(S) = \{x_j : x \in S\}$ is the image of $S$ along coordinate $j$.

## Proof Outline

1. **Small sets:** When $|S| \le 2$, the bound $|S| \le 2 + K$ holds immediately. When $|S| \ge 3$,
   choosing two distinct points of $S$ yields $r > 0$, hence $r \ne 0$.
2. **Coordinate sorting:** Enumerate $S = \{p(0), \dots, p(m - 1)\}$ with $m = |S|$ so that
   $a \mapsto p(a)_i$ is nondecreasing (`Tuple.sort`). For $a < b$, $|p(a)_i - p(b)_i| = p(b)_i - p(a)_i$.
3. **One-dimensional cut decomposition:** For any finite set $T \subseteq \mathbb{R}$ ordered as
   $v_0 < v_1 < \dots < v_{k}$, with gaps $\Delta_t = v_{t+1} - v_t$ and threshold indicators
   $\mathbf{1}_{[v_{t+1}, \infty)}$, every $u, w \in T$ satisfies
   $$|u - w| = \sum_{t=0}^{k-1} \Delta_t \bigl(\mathbf{1}_{[v_{t+1},\infty)}(u)
     + \mathbf{1}_{[v_{t+1},\infty)}(w)
     - 2\,\mathbf{1}_{[v_{t+1},\infty)}(u)\mathbf{1}_{[v_{t+1},\infty)}(w)\bigr).$$
4. **Triangular matrix vs. low-rank factorization:** Define $A \in \mathrm{Mat}_{m \times m}(\mathbb{R})$ by
   $$A_{a,b} = -p(a)_i + p(b)_i + \sum_{j \ne i} |p(a)_j - p(b)_j| - r.$$
   - For $a < b$, equidistance $d_{\ell_1}(p(a), p(b)) = r$ and $p(a)_i \le p(b)_i$ give $A_{a,b} = 0$.
   - On the diagonal, $A_{a,a} = -r \ne 0$, so $A$ is lower-triangular with $\det A = (-r)^m \ne 0$.
   - Expanding $\sum_{j \ne i} |p(a)_j - p(b)_j|$ via step 3 factors $A = P Q$ through an index type
     of cardinality $2 + \sum_{j \ne i} (|\pi_j(S)| - 1)$.
   Invertibility of $A$ implies injectivity of $w \mapsto Q w$, giving $m \le 2 + \sum_{j \ne i} (|\pi_j(S)| - 1)$.
-/

namespace KusnerR2H1

/-- Gap between consecutive sorted elements of a finite set `T ⊆ ℝ`. -/
noncomputable def cutGap (T : Finset ℝ) (t : Fin (T.card - 1)) : ℝ :=
  ((T.orderIsoOfFin rfl ⟨t.1 + 1, by omega⟩ : T) : ℝ) -
    ((T.orderIsoOfFin rfl ⟨t.1, by omega⟩ : T) : ℝ)

/-- Upper-threshold indicator `1` if `u` is at least the `(t + 1)`-th sorted element of `T`, else `0`. -/
noncomputable def cutInd (T : Finset ℝ) (t : Fin (T.card - 1)) (u : ℝ) : ℝ :=
  open Classical in
  if ((T.orderIsoOfFin rfl ⟨t.1 + 1, by omega⟩ : T) : ℝ) ≤ u then 1 else 0

private lemma cutInd_orderIso (T : Finset ℝ) (t : Fin (T.card - 1)) (c : Fin T.card) :
    cutInd T t (T.orderIsoOfFin rfl c) = if t.1 < c.1 then 1 else 0 := by
  classical
  simp only [cutInd]
  have hiff :
      (((T.orderIsoOfFin rfl ⟨t.1 + 1, by omega⟩ : T) : ℝ) ≤
        ((T.orderIsoOfFin rfl c : T) : ℝ)) ↔ t.1 < c.1 := by
    simp only [Subtype.coe_le_coe, (T.orderIsoOfFin rfl).le_iff_le, Fin.le_def]
    omega
  by_cases h : t.1 < c.1
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (mt hiff.mp h), if_neg h]

private lemma abs_sub_eq_sum_cuts_ordered (T : Finset ℝ) {a b : Fin T.card} (hab : a ≤ b) :
    |((T.orderIsoOfFin rfl a : T) : ℝ) - ((T.orderIsoOfFin rfl b : T) : ℝ)| =
      ∑ t : Fin (T.card - 1),
        cutGap T t * (cutInd T t (T.orderIsoOfFin rfl a) + cutInd T t (T.orderIsoOfFin rfl b) -
          2 * cutInd T t (T.orderIsoOfFin rfl a) * cutInd T t (T.orderIsoOfFin rfl b)) := by
  let v := T.orderIsoOfFin rfl
  have hab_val : a.1 ≤ b.1 := Fin.le_def.mp hab
  have hv_le : ((v a : T) : ℝ) ≤ ((v b : T) : ℝ) :=
    Subtype.coe_le_coe.mpr (v.monotone hab)
  have habs : |((v a : T) : ℝ) - ((v b : T) : ℝ)| = ((v b : T) : ℝ) - ((v a : T) : ℝ) := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hv_le)]
  rw [habs]
  have hterm : ∀ t : Fin (T.card - 1),
      cutGap T t * (cutInd T t (v a) + cutInd T t (v b) -
        2 * cutInd T t (v a) * cutInd T t (v b)) =
      if a.1 ≤ t.1 ∧ t.1 < b.1 then cutGap T t else 0 := by
    intro t
    rw [cutInd_orderIso, cutInd_orderIso]
    split_ifs <;> first | omega | ring
  rw [Finset.sum_congr rfl fun t _ => hterm t, ← Finset.sum_filter]
  let f : ℕ → ℝ := fun s => if hs : s < T.card then ((v ⟨s, hs⟩ : T) : ℝ) else 0
  have htele : ∑ s ∈ Finset.Ico a.1 b.1, (f (s + 1) - f s) = ((v b : T) : ℝ) - ((v a : T) : ℝ) := by
    rw [Finset.sum_Ico_sub f hab_val]
    change (if hs : b.1 < T.card then ((v ⟨b.1, hs⟩ : T) : ℝ) else 0) -
        (if hs : a.1 < T.card then ((v ⟨a.1, hs⟩ : T) : ℝ) else 0) = _
    rw [dif_pos b.2, dif_pos a.2]
  rw [← htele]
  symm
  refine Finset.sum_bij (fun t _ => t.1) ?_ ?_ ?_ ?_
  · intro t ht
    rcases (Finset.mem_filter.mp ht).2 with ⟨h1, h2⟩
    exact Finset.mem_Ico.mpr ⟨h1, h2⟩
  · intro t₁ _ t₂ _ heq
    exact Fin.ext heq
  · intro s hs
    rcases Finset.mem_Ico.mp hs with ⟨h1, h2⟩
    have hs_lt : s < T.card - 1 := by
      have hb : b.1 < T.card := b.2
      omega
    exact ⟨⟨s, hs_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
  · intro t _
    have h1 : t.1 + 1 < T.card := by omega
    have h0 : t.1 < T.card := by omega
    change ((v ⟨t.1 + 1, h1⟩ : T) : ℝ) - ((v ⟨t.1, h0⟩ : T) : ℝ) =
      (if hs : t.1 + 1 < T.card then ((v ⟨t.1 + 1, hs⟩ : T) : ℝ) else 0) -
        (if hs : t.1 < T.card then ((v ⟨t.1, hs⟩ : T) : ℝ) else 0)
    rw [dif_pos h1, dif_pos h0]

/-- One-dimensional cut decomposition of `|u - w|` for any two elements `u, w ∈ T`. -/
lemma abs_sub_eq_sum_cuts (T : Finset ℝ) {u w : ℝ} (hu : u ∈ T) (hw : w ∈ T) :
    |u - w| =
      ∑ t : Fin (T.card - 1),
        cutGap T t * (cutInd T t u + cutInd T t w - 2 * cutInd T t u * cutInd T t w) := by
  let v := T.orderIsoOfFin rfl
  let a : Fin T.card := v.symm ⟨u, hu⟩
  let b : Fin T.card := v.symm ⟨w, hw⟩
  have hva : ((v a : T) : ℝ) = u := congrArg Subtype.val (v.apply_symm_apply ⟨u, hu⟩)
  have hvb : ((v b : T) : ℝ) = w := congrArg Subtype.val (v.apply_symm_apply ⟨w, hw⟩)
  rw [← hva, ← hvb]
  rcases le_total a b with hab | hba
  · exact abs_sub_eq_sum_cuts_ordered T hab
  · rw [abs_sub_comm, abs_sub_eq_sum_cuts_ordered T hba]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring

end KusnerR2H1

theorem OMA.solution : OMA.R_wp_kusner_conjecture_R2.H1 := by
  intro d S ⟨r, hr⟩ i
  by_cases hcard : S.card ≤ 2
  · omega
  have hcard' : 2 < S.card := not_le.mp hcard
  -- Step 1: r ≠ 0 from two distinct points in S
  have hr_ne : r ≠ 0 := by
    have h1lt : 1 < S.card := by omega
    obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := Finset.one_lt_card.mp h1lt
    obtain ⟨j₀, hxj₀⟩ := Function.ne_iff.mp hxy₀
    have hpos : 0 < |x₀ j₀ - y₀ j₀| := abs_sub_pos.mpr hxj₀
    have hle : |x₀ j₀ - y₀ j₀| ≤ OMA.S_wp_kusner_conjecture.l1dist x₀ y₀ :=
      Finset.single_le_sum (f := fun j => |x₀ j - y₀ j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j₀)
    have heq : OMA.S_wp_kusner_conjecture.l1dist x₀ y₀ = r := hr x₀ hx₀ y₀ hy₀ hxy₀
    linarith
  -- Step 2: Enumerate S sorted along coordinate i
  let m := S.card
  let e₀ : Fin m ≃ S := S.equivFin.symm
  let σ : Equiv.Perm (Fin m) := Tuple.sort (fun k : Fin m => (e₀ k).1 i)
  let p : Fin m → (Fin d → ℝ) := fun a => (e₀ (σ a)).1
  have hp_mem : ∀ a : Fin m, p a ∈ S := fun a => (e₀ (σ a)).2
  have hp_inj : Function.Injective p := by
    intro a b hab
    exact σ.injective (e₀.injective (Subtype.ext hab))
  have hp_mono : Monotone (fun a : Fin m => p a i) :=
    Tuple.monotone_sort (fun k : Fin m => (e₀ k).1 i)
  -- Step 3: Lower-triangular m × m matrix A with det A = (-r)^m ≠ 0
  let A : Matrix (Fin m) (Fin m) ℝ := fun a b =>
    -p a i + p b i + (∑ j ∈ Finset.univ.erase i, |p a j - p b j|) - r
  have hA_lower : A.IsLowerTriangular := by
    intro a b hab
    have hab' : a < b := OrderDual.toDual_lt_toDual.mp hab
    have hp_ne : p a ≠ p b := fun h => (ne_of_lt hab') (hp_inj h)
    have hdist : OMA.S_wp_kusner_conjecture.l1dist (p a) (p b) = r :=
      hr (p a) (hp_mem a) (p b) (hp_mem b) hp_ne
    have hsplit : |p a i - p b i| + ∑ j ∈ Finset.univ.erase i, |p a j - p b j| = r := by
      rw [← hdist]
      exact Finset.add_sum_erase Finset.univ (fun j => |p a j - p b j|) (Finset.mem_univ i)
    have habs_i : |p a i - p b i| = p b i - p a i := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hp_mono (le_of_lt hab')))]
    dsimp [A]
    linarith
  have hA_diag : ∀ a : Fin m, A a a = -r := by
    intro a
    simp [A]
  have hA_det : A.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular A hA_lower]
    simp_rw [hA_diag]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_ne_zero m (neg_ne_zero.mpr hr_ne)
  -- Step 4: Factor A = P * Q through Bool ⊕ Cuts
  let T : Fin d → Finset ℝ := by classical exact fun j => S.image (fun x => x j)
  have hT_mem : ∀ (j : Fin d) (a : Fin m), p a j ∈ T j := by
    intro j a
    dsimp [T]
    exact Finset.mem_image_of_mem _ (hp_mem a)
  let J := ↥(Finset.univ.erase i)
  let Cuts := Σ j : J, Fin ((T j.1).card - 1)
  let Idx := Bool ⊕ Cuts
  let g : Cuts → ℝ := fun c => KusnerR2H1.cutGap (T c.1.1) c.2
  let φ : Cuts → (Fin d → ℝ) → ℝ := fun c x => KusnerR2H1.cutInd (T c.1.1) c.2 (x c.1.1)
  let P : Matrix (Fin m) Idx ℝ := fun a idx =>
    match idx with
    | Sum.inl false => -p a i + (∑ c : Cuts, g c * φ c (p a)) - r
    | Sum.inl true  => 1
    | Sum.inr c     => -2 * g c * φ c (p a)
  let Q : Matrix Idx (Fin m) ℝ := fun idx b =>
    match idx with
    | Sum.inl false => 1
    | Sum.inl true  => p b i + ∑ c : Cuts, g c * φ c (p b)
    | Sum.inr c     => φ c (p b)
  have hPQ : P * Q = A := by
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_bool]
    dsimp [P, Q, A]
    have hsum_cuts :
        (∑ j ∈ Finset.univ.erase i, |p a j - p b j|) =
          ∑ c : Cuts, g c * (φ c (p a) + φ c (p b) - 2 * φ c (p a) * φ c (p b)) := by
      rw [← Finset.sum_coe_sort (Finset.univ.erase i) (fun j => |p a j - p b j|)]
      rw [show (∑ c : Cuts, g c * (φ c (p a) + φ c (p b) - 2 * φ c (p a) * φ c (p b))) =
            ∑ j : J, ∑ t : Fin ((T j.1).card - 1),
              KusnerR2H1.cutGap (T j.1) t *
                (KusnerR2H1.cutInd (T j.1) t (p a j.1) + KusnerR2H1.cutInd (T j.1) t (p b j.1) -
                  2 * KusnerR2H1.cutInd (T j.1) t (p a j.1) *
                    KusnerR2H1.cutInd (T j.1) t (p b j.1)) from
          Fintype.sum_sigma _]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact KusnerR2H1.abs_sub_eq_sum_cuts (T j.1) (hT_mem j.1 a) (hT_mem j.1 b)
    have hsplit_cuts :
        (∑ c : Cuts, g c * (φ c (p a) + φ c (p b) - 2 * φ c (p a) * φ c (p b))) =
          (∑ c : Cuts, g c * φ c (p a)) + (∑ c : Cuts, g c * φ c (p b)) +
            ∑ c : Cuts, (-2 * g c * φ c (p a)) * φ c (p b) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [hsum_cuts, hsplit_cuts]
    ring
  -- Step 5: Q.mulVecLin is injective, bounding m = S.card by Fintype.card Idx
  have hinj : Function.Injective Q.mulVecLin := by
    intro w₁ w₂ hw
    have hQw : Q.mulVec (w₁ - w₂) = 0 := by
      have hsub : Q.mulVecLin (w₁ - w₂) = 0 := by rw [map_sub, hw, sub_self]
      exact hsub
    have hAw : A.mulVec (w₁ - w₂) = 0 := by
      rw [← hPQ, ← Matrix.mulVec_mulVec, hQw, Matrix.mulVec_zero]
    have hdetw : A.det • (w₁ - w₂) = 0 := by
      calc
        A.det • (w₁ - w₂)
            = (A.det • (1 : Matrix (Fin m) (Fin m) ℝ)).mulVec (w₁ - w₂) := by
                rw [Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = (A.adjugate * A).mulVec (w₁ - w₂) := by rw [Matrix.adjugate_mul]
        _ = A.adjugate.mulVec (A.mulVec (w₁ - w₂)) := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hAw, Matrix.mulVec_zero]
    rcases smul_eq_zero.mp hdetw with h0 | hw0
    · exact False.elim (hA_det h0)
    · exact sub_eq_zero.mp hw0
  have hdim : Module.finrank ℝ (Fin m → ℝ) ≤ Module.finrank ℝ (Idx → ℝ) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin] at hdim
  have hcard_idx :
      Fintype.card Idx = 2 + ∑ j ∈ Finset.univ.erase i, ((T j).card - 1) := by
    simp only [Idx, Cuts, Fintype.card_sum, Fintype.card_bool, Fintype.card_sigma,
      Fintype.card_fin]
    congr 1
    exact Finset.sum_coe_sort (Finset.univ.erase i) (fun j => (T j).card - 1)
  rw [hcard_idx] at hdim
  convert hdim using 3
