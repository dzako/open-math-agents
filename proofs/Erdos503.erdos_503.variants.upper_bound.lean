import FormalConjectures.ErdosProblems.«503»

/-!
# Quadratic interpolation on isosceles sets

We prove that a signed weight on a finite isosceles set is determined by its
quadratic moments. For two distances this follows from Blokhuis's distance
polynomial. For a homogeneous block in a Gallai coloring, projection to its
affine span fixes the block and collapses its complement to its circumcenter.
-/

namespace Blokhuis

open Module Finset EuclideanGeometry AffineSubspace
open scoped RealInnerProductSpace

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]

private abbrev Moment (s : Finset ι) (p : ι → E) (w : ι → ℝ) :=
  ∀ f g : E →ᵃ[ℝ] ℝ, ∑ i ∈ s, w i * (f (p i) * g (p i)) = 0

private lemma trace_zero {s : Finset ι} {p : ι → E} {w : ι → ℝ} (h : Moment s p w) :
    ∑ i ∈ s, w i * ‖p i‖ ^ 2 = 0 := by
  let e := stdOrthonormalBasis ℝ E
  have parseval i := (e.sum_inner_mul_inner (p i) (p i)).symm
  simp_rw [← real_inner_self_eq_norm_sq, parseval, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro k _
  simpa [real_inner_comm (e k)] using
    h (innerSL ℝ (e k)).toLinearMap.toAffineMap (innerSL ℝ (e k)).toLinearMap.toAffineMap

private lemma two_dist {s : Finset ι} {p : ι → E} {w : ι → ℝ} (hw : Moment s p w)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → dist (p i) (p j) = a ∨ dist (p i) (p j) = b) :
    ∀ i ∈ s, w i = 0 := by
  classical
  let u i := ‖p i‖ ^ 2
  let h i j := ⟪p i, p j⟫
  let one := AffineMap.const ℝ E (1 : ℝ)
  let dot i := (innerSL ℝ (p i)).toLinearMap.toAffineMap
  have mass : ∑ i ∈ s, w i = 0 := by simpa [one] using hw one one
  have lin i : ∑ j ∈ s, w j * h i j = 0 := by simpa [one, dot, h] using hw one (dot i)
  have quad i : ∑ j ∈ s, w j * (h i j) ^ 2 = 0 := by simpa [dot, h, sq] using hw (dot i) (dot i)
  -- Symmetrizing this quadratic in the second point gives the distance polynomial.
  let H i j := (u i) ^ 2 - (a ^ 2 + b ^ 2) * u i + a ^ 2 * b ^ 2 / 2 + u i * u j +
      (a ^ 2 + b ^ 2 - 4 * u i) * h i j + 2 * (h i j) ^ 2
  have rows i : ∑ j ∈ s, w j * H i j = 0 := by
    simp only [H, mul_add, sum_add_distrib, ← sum_mul, mul_left_comm (w _), ← mul_sum,
      mass, show ∑ j ∈ s, w j * u j = 0 from trace_zero hw, lin, quad, zero_mul, mul_zero, add_zero]
  have diag i (hi : i ∈ s) j (hj : j ∈ s) :
      H i j + H j i = if i = j then a ^ 2 * b ^ 2 else 0 := by
    calc
      _ = (dist (p i) (p j) ^ 2 - a ^ 2) * (dist (p i) (p j) ^ 2 - b ^ 2) := by
        simp only [H, h, real_inner_comm (p j) (p i), dist_eq_norm, norm_sub_sq_real, u]
        ring
      _ = _ := by
        split_ifs with hij
        · simp [hij]
        · rcases hd i hi j hj hij with d | d <;> simp [d]
  have transpose : ∑ i ∈ s, ∑ j ∈ s, w i * (w j * H j i) = 0 := by
    rw [sum_comm]
    simp_rw [mul_left_comm (w _) (w _), ← mul_sum, rows, mul_zero, sum_const_zero]
  have hz : ∑ i ∈ s, w i * (w i * (a ^ 2 * b ^ 2)) = 0 := by
    calc
      _ = ∑ i ∈ s, ∑ j ∈ s, w i * (w j * (H i j + H j i)) := by
        simp +contextual [diag, mul_ite]
      _ = 0 := by
        simp only [mul_add, sum_add_distrib, transpose, add_zero]
        simp_rw [← mul_sum, rows, mul_zero, sum_const_zero]
  intro i hi
  have := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ show 0 ≤ w j * (w j * (a ^ 2 * b ^ 2)) by
    rw [← mul_assoc, ← sq]; positivity)).mp hz i hi
  simpa [ha.ne', hb.ne'] using this

section Colors

variable {f : ι → ι → ℝ} {s : Finset ι} {c : ℝ} {x y z v : ι}

private abbrev Chain (f : ι → ι → ℝ) (s : Finset ι) (c : ℝ) :=
  Relation.ReflTransGen fun x y ↦ x ∈ s ∧ y ∈ s ∧ f x y = c

private abbrev Spans (f : ι → ι → ℝ) (s : Finset ι) (c : ℝ) :=
  ∀ x ∈ s, ∀ y ∈ s, Chain f s c x y

variable (hs : ∀ i j, f i j = f j i)
variable (ht : ∀ i j k, f i j = f j k ∨ f j k = f k i ∨ f k i = f i j)

include hs in
private theorem chain_rev (h : Chain f s c x y) : Chain f s c y x := by
  induction h with
  | refl => rfl
  | tail _ e ih => exact ih.head ⟨e.2.1, e.1, (hs _ _).trans e.2.2⟩

include hs ht in
private theorem chain_color (hz : z ∈ s) (h : Chain f s c x y) (sep : ¬ Chain f s c x z) :
    f x z = f y z := by
  induction h with
  | refl => rfl
  | @tail i j hi e ih =>
    have : f i z ≠ c := fun he ↦ sep (hi.tail ⟨e.1, hz, he⟩)
    have : f j z ≠ c := fun he ↦ sep ((hi.tail e).tail ⟨e.2.1, hz, he⟩)
    grind only [ht i j z, hs z i, e.2.2]

variable [DecidableEq ι]

private theorem touches (hv : v ∉ s) (hx : x ∈ s) (h : Spans f (insert v s) c) :
    ∃ u ∈ s, f v u = c ∧ Chain f s c u x := by
  have path := h v (by simp) x (by simp [hx])
  induction path with
  | refl => contradiction
  | @tail i j _ e ih =>
    rcases mem_insert.mp e.1 with rfl | hi
    · exact ⟨j, hx, e.2.2, .refl⟩
    · obtain ⟨u, hu, he, p⟩ := ih hi
      exact ⟨u, hu, he, p.tail ⟨hi, hx, e.2.2⟩⟩

-- If two other colors meet v, deleting v preserves connectivity in color c.
include hs ht in
private theorem keep_color (hv : v ∉ s) (hc : Spans f (insert v s) c) (hx : x ∈ s) (hy : y ∈ s)
    (cols : f v x ≠ c ∧ f v y ≠ c ∧ f v x ≠ f v y) : Spans f s c := by
  have rev {i j} (p : Chain f s c i j) := chain_rev hs p
  have cross {i j} (hi : i ∈ s) (hj : j ∈ s) (sep : ¬ Chain f s c j i) :
      f v i = c ∨ f v i = f j i := by
    obtain ⟨u, hu, he, p⟩ := touches hv hj hc
    have far : ¬ Chain f s c u i := fun q ↦ sep ((rev p).trans q)
    have := chain_color hs ht hi p far
    have : f u i ≠ c := fun e ↦ far (.single ⟨hu, hi, e⟩)
    grind only [ht v u i, hs i v]
  have xy : Chain f s c x y := by
    by_contra h
    grind only [cross hy hx h, cross hx hy (mt rev h), hs x y]
  have all (i) (hi : i ∈ s) : Chain f s c x i := by
    by_contra h
    have := cross hy hi (fun p ↦ h (xy.trans (rev p)))
    grind only [cross hx hi (mt rev h), chain_color hs ht hi xy h, hs i x, hs i y]
  exact fun i hi j hj ↦ (rev (all i hi)).trans (all j hj)

include hs ht in
private theorem no_three {a b c : ℝ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (sz : 1 < s.card) :
    ¬ (Spans f s a ∧ Spans f s b ∧ Spans f s c) := by
  induction s using Finset.induction_on with
  | empty => simp at sz
  | @insert v s hv ih =>
    rintro ⟨ha, hb, hc⟩
    obtain ⟨w, hw⟩ := card_pos.mp (by simpa [hv] using sz)
    obtain ⟨x, hx, ex, _⟩ := touches hv hw ha
    obtain ⟨y, hy, ey, _⟩ := touches hv hw hb
    obtain ⟨z, hz, ez, _⟩ := touches hv hw hc
    apply ih (one_lt_card.mpr ⟨x, hx, y, hy, by grind only⟩)
    exact ⟨keep_color hs ht hv ha hy hz (by grind only), keep_color hs ht hv hb hx hz (by grind only),
      keep_color hs ht hv hc hx hy (by grind only)⟩

variable (f) in
include hs ht in
private theorem gallai (pos : ∀ i j, i ≠ j → 0 < f i j) :
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i j = a ∨ f i j = b) ∨
    ∃ B : Finset ι, 2 ≤ B.card ∧ B ⊂ s ∧ ∀ i ∈ B, ∀ j ∈ B, ∀ k ∈ s, k ∉ B → f i k = f j k := by
  classical
  by_contra! h
  have conn (x) (hx : x ∈ s) (y) (hy : y ∈ s) (ne : x ≠ y) : Spans f s (f x y) := by
    let B := s.filter (Chain f s (f x y) x)
    have mem {i} (hi : i ∈ s) : i ∈ B ↔ Chain f s (f x y) x i := by simp [B, hi]
    by_cases full : B = s
    · have all i (hi : i ∈ s) := (mem hi).1 (full.symm ▸ hi)
      exact fun i hi j hj ↦ (chain_rev hs (all i hi)).trans (all j hj)
    have card := one_lt_card.mpr ⟨x, (mem hx).2 .refl, y, (mem hy).2 (.single ⟨hx, hy, rfl⟩), ne⟩
    obtain ⟨i, hi, j, hj, k, hk, hkB, H⟩ := h.2 B card (ssubset_of_subset_of_ne (filter_subset ..) full)
    have col u (hu : u ∈ B) := chain_color hs ht hk (mem_filter.mp hu).2 (mt (mem hk).2 hkB)
    exact (H ((col i hi).symm.trans (col j hj))).elim
  obtain ⟨x, hx, y, hy, hxy, _, _⟩ := h.1 1 1 zero_lt_one zero_lt_one
  have ha := pos x y hxy
  obtain ⟨z, hz, w, hw, hzw, h₁, _⟩ := h.1 _ _ ha ha
  obtain ⟨u, hu, t, ht', hut, h₂, h₃⟩ := h.1 _ _ ha (pos z w hzw)
  exact no_three hs ht h₁.symm h₃.symm h₂.symm (one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩)
    ⟨conn x hx y hy hxy, conn z hz w hw hzw, conn u hu t ht' hut⟩

end Colors

private theorem independent (s : Finset ι) (p : ι → E) (hp : Function.Injective p)
    (ht : ∀ i j k, IsIsosceles (p i) (p j) (p k)) (w : ι → ℝ) (hw : Moment s p w) :
    ∀ i ∈ s, w i = 0 := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  rcases gallai (s := s) (fun i j ↦ dist (p i) (p j)) (fun _ _ ↦ dist_comm ..) ht
      (fun _ _ h ↦ dist_pos.mpr (hp.ne h)) with ⟨a, b, ha, hb, hd⟩ | ⟨B, hsize, hsub, cross⟩
  · exact two_dist hw ha hb hd
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hsize
  obtain ⟨o, ho, hout⟩ := (ssubset_iff_of_subset hsub.subset).mp hsub
  let S := affineSpan ℝ (p '' (B : Set ι))
  have mem {k} (hk : k ∈ B) : p k ∈ S := mem_affineSpan _ ⟨k, hk, rfl⟩
  let : Nonempty S := ⟨⟨p i, mem hi⟩⟩
  let q := S.subtype.comp (orthogonalProjection S).toAffineMap
  let c := q (p o)
  have fixed k (hk : k ∈ B) : q (p k) = p k := orthogonalProjection_eq_self_iff.mpr (mem hk)
  -- Differences of exterior points are perpendicular to all directions of the block.
  have collapse k (hk : k ∈ s \ B) : q (p k) = c := by
    apply congrArg Subtype.val
    apply orthogonalProjection_eq_orthogonalProjection_iff_vsub_mem.mpr
    rw [show S.direction = _ from direction_affineSpan .., vectorSpan_def, Submodule.mem_orthogonal']
    suffices h : Submodule.span ℝ ((p '' (B : Set ι)) -ᵥ (p '' (B : Set ι))) ≤
        (innerSL ℝ (p k - p o)).ker from fun _ hx ↦ h hx
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact inner_vsub_vsub_of_dist_eq_of_dist_eq (cross b hb a ha o ho hout)
      (cross b hb a ha k (mem_sdiff.mp hk).1 (mem_sdiff.mp hk).2)
  have radius k (hk : k ∈ B) : dist (p k) c = dist (p i) c :=
    (dist_eq_iff_dist_orthogonalProjection_eq (p o) (mem hk) (mem hi)).mp (cross k hk i hi o ho hout)
  have nonzero : dist (p i) c ≠ 0 := by
    intro h
    exact hij (hp ((dist_eq_zero.mp h).trans (dist_eq_zero.mp ((radius j hj).trans h)).symm))
  -- The squared norm of the centered projection is the squared radius on B and zero outside.
  let shift := q - AffineMap.const ℝ E c
  have hq : Moment s (fun k ↦ shift (p k)) w := fun f g ↦ hw (f.comp shift) (g.comp shift)
  have massB : ∑ k ∈ B, w k = 0 := by
    have hz := trace_zero hq
    rw [← sum_sdiff hsub.subset] at hz
    have out k (hk : k ∈ s \ B) : shift (p k) = 0 := by simp [shift, collapse k hk]
    have ins k (hk : k ∈ B) : ‖shift (p k)‖ = dist (p i) c := by
      simpa [shift, fixed k hk, dist_eq_norm] using radius k hk
    simpa +contextual [out, ins, ← sum_mul, nonzero] using hz
  have massOut : ∑ k ∈ s \ B, w k = 0 := by
    have h := hw (AffineMap.const ℝ E 1) (AffineMap.const ℝ E 1)
    simpa [← sum_sdiff hsub.subset, massB] using h
  -- Pull back quadratic tests by q. The exterior contributes its total weight times a constant.
  have block := ih B hsub (show Moment B p w by
    intro f g
    have h := hw (f.comp q) (g.comp q)
    rw [← sum_sdiff hsub.subset] at h
    simpa +contextual [collapse, fixed, ← sum_mul, massOut] using h)
  have rest := ih _ (sdiff_ssubset hsub.subset ⟨i, hi⟩) (show Moment (s \ B) p w by
    intro f g
    simpa +contextual [← sum_sdiff hsub.subset, block] using hw f g)
  intro k hk
  by_cases h : k ∈ B
  · exact block k h
  · exact rest k (mem_sdiff.mpr ⟨hk, h⟩)

private lemma bound [Fintype ι] (p : ι → E) (hp : Function.Injective p)
    (ht : ∀ i j k, IsIsosceles (p i) (p j) (p k)) :
    Fintype.card ι ≤ (finrank ℝ E + 2).choose 2 := by
  classical
  let A := E →ᵃ[ℝ] ℝ
  let J := Fin (finrank ℝ A)
  let e := finBasis ℝ A
  -- Unordered pairs of affine basis functions record every quadratic moment.
  let M : (ι → ℝ) →ₗ[ℝ] (Sym2 J → ℝ) := LinearMap.pi fun t ↦
    ∑ i, (Sym2.lift ⟨fun k l ↦ e k (p i) * e l (p i), fun _ _ ↦ mul_comm ..⟩ t) • LinearMap.proj i
  have inj : Function.Injective M := by
    apply LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr ?_
    intro w hw
    suffices h : Moment univ p w from funext fun i ↦ independent univ p hp ht w h i (mem_univ _)
    let ev (x : E) : A →ₗ[ℝ] ℝ := ⟨⟨fun f ↦ f x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    let Q := ∑ i, w i • LinearMap.BilinForm.linMulLin (ev (p i)) (ev (p i))
    have zero : Q = 0 := by
      apply LinearMap.BilinForm.ext_basis e
      intro k l
      simpa [Q, ev, M, mul_comm] using congrFun hw s(k,l)
    intro f g
    simpa [Q, ev] using LinearMap.congr_fun (LinearMap.congr_fun zero f) g
  simpa [J, A, Sym2.card, AffineMap.finrank_eq] using LinearMap.finrank_le_finrank_of_injective inj

end Blokhuis

theorem OMA.solution : type_of% @Erdos503.erdos_503.variants.upper_bound := by
  classical
  rintro n _ ⟨A, hA, rfl⟩
  by_cases h : A.Finite
  · let := h.fintype
    simpa using Blokhuis.bound (Subtype.val : A → _) Subtype.val_injective (by
      intro i j k
      have := hA.2 i.2 j.2 k.2
      unfold IsIsosceles at *
      grind only [dist_comm])
  · simp [Set.Infinite.ncard h]
