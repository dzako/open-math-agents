import OMAStatements.S_mo_473523

namespace OMA.W473523

open Set Metric

lemma closed_proj {X Y : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [TopologicalSpace Y] {C : Set (X × Y)} {K : Set Y} (hC : IsClosed C) (hK : IsCompact K) :
    IsClosed {x : X | ∃ y ∈ K, (x, y) ∈ C} := by
  have h1 : IsCompact (C ∩ (univ ×ˢ K)) := (isCompact_univ.prod hK).inter_left hC
  have h2 := (h1.image continuous_fst).isClosed
  convert h2 using 1
  ext x
  simp only [mem_ofPred_eq, mem_image, mem_inter_iff, mem_prod, mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨y, hy, hxy⟩; exact ⟨x, y, ⟨hxy, hy⟩, rfl⟩
  · rintro ⟨a, y, ⟨hxy, hy⟩, rfl⟩; exact ⟨y, hy, hxy⟩

lemma closed_and {Z : Type} [TopologicalSpace Z] {A B : Z → Prop} (hA : IsClosed {z | A z})
    (hB : IsClosed {z | B z}) : IsClosed {z | A z ∧ B z} := by
  have := hA.inter hB
  convert this using 1
  ext z
  exact Iff.rfl

lemma reduce {X : Type} (H : X × NNReal → X)
    (hs : ∀ x s t, H (x, t + s) = H (H (x, s), t)) (z : X) (τ : NNReal) (hτ : H (z, τ) = z) :
    ∀ k : ℕ, ∀ r : NNReal, r ≤ k * τ → ∃ q ≤ τ, H (z, r) = H (z, q) := by
  intro k
  induction k with
  | zero =>
    intro r hr
    have : r = 0 := by simpa using hr
    exact ⟨0, zero_le, by rw [this]⟩
  | succ k ih =>
    intro r hr
    rcases le_total r τ with h | h
    · exact ⟨r, h, rfl⟩
    · obtain ⟨q, hq, e⟩ := ih (r - τ) (by
        rw [tsub_le_iff_right]
        calc r ≤ ((k + 1 : ℕ) : NNReal) * τ := hr
          _ = k * τ + τ := by push_cast; ring)
      refine ⟨q, hq, ?_⟩
      rw [← e]
      conv_lhs => rw [← tsub_add_cancel_of_le h, hs, hτ]

end OMA.W473523

open Set Metric in
theorem OMA.solution : type_of% @OMA.S_mo_473523.main := by
  intro X _ _ _ _ H hH h0 hs hmix
  by_contra hcon
  push Not at hcon
  have hlt : ∀ x, ∃ s t : NNReal, s < t ∧ H (x, t) = H (x, s) := by
    intro x
    obtain ⟨s, t, hne, e⟩ := hcon x
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨s, t, h, e⟩
    · exact ⟨t, s, h, e.symm⟩
  let C : ℕ → Set (X × (NNReal × NNReal)) := fun n =>
    {p | (p.2.1 : ℝ) + 1 / ((n : ℝ) + 1) ≤ (p.2.2 : ℝ) ∧ H (p.1, p.2.2) = H (p.1, p.2.1)}
  let F : ℕ → Set X := fun n =>
    {x | ∃ y ∈ (Icc (0 : NNReal) n) ×ˢ (Icc (0 : NNReal) n), (x, y) ∈ C n}
  have hFc : ∀ n, IsClosed (F n) := by
    intro n
    have hC : IsClosed {p : X × (NNReal × NNReal) |
        (p.2.1 : ℝ) + 1 / ((n : ℝ) + 1) ≤ (p.2.2 : ℝ) ∧ H (p.1, p.2.2) = H (p.1, p.2.1)} :=
      OMA.W473523.closed_and (isClosed_le (by fun_prop) (by fun_prop))
        (isClosed_eq (by fun_prop) (by fun_prop))
    exact OMA.W473523.closed_proj hC (isCompact_Icc.prod isCompact_Icc)
  have hcov : ⋃ n, F n = univ := by
    apply eq_univ_of_forall; intro x
    obtain ⟨s, t, hst, e⟩ := hlt x
    have hst' : (s : ℝ) < t := by exact_mod_cast hst
    have hpos : (0 : ℝ) < (t : ℝ) - s := sub_pos.mpr hst'
    obtain ⟨n1, hn1⟩ := exists_nat_one_div_lt hpos
    obtain ⟨n2, hn2⟩ := exists_nat_ge (t : ℝ)
    have ht : t ≤ ((max n1 n2 : ℕ) : NNReal) := by
      rw [← NNReal.coe_le_coe]
      have : ((n2 : ℕ) : ℝ) ≤ ((max n1 n2 : ℕ) : ℝ) := by exact_mod_cast le_max_right n1 n2
      simpa using hn2.trans this
    rw [mem_iUnion]
    refine ⟨max n1 n2, (s, t), ⟨⟨zero_le, hst.le.trans ht⟩, ⟨zero_le, ht⟩⟩, ?_, e⟩
    show (s : ℝ) + 1 / (((max n1 n2 : ℕ) : ℝ) + 1) ≤ (t : ℝ)
    have h1 : ((n1 : ℕ) : ℝ) ≤ ((max n1 n2 : ℕ) : ℝ) := by exact_mod_cast le_max_left n1 n2
    have h2 : 1 / (((max n1 n2 : ℕ) : ℝ) + 1) ≤ 1 / ((n1 : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed hFc hcov
  let P : Set X := {x | ∃ τ ∈ Icc (0 : NNReal) n,
    (x, τ) ∈ {p : X × NNReal | 1 / ((n : ℝ) + 1) ≤ (p.2 : ℝ) ∧ H (p.1, p.2) = p.1}}
  have hC' : IsClosed {p : X × NNReal | 1 / ((n : ℝ) + 1) ≤ (p.2 : ℝ) ∧ H (p.1, p.2) = p.1} :=
    OMA.W473523.closed_and (isClosed_le (by fun_prop) (by fun_prop))
      (isClosed_eq (by fun_prop) (by fun_prop))
  have hPc : IsClosed P := OMA.W473523.closed_proj hC' isCompact_Icc
  have hFP : ∀ x ∈ F n, ∀ r : NNReal, (n : NNReal) ≤ r → H (x, r) ∈ P := by
    rintro x ⟨⟨s, t⟩, ⟨⟨_, hsn⟩, ⟨_, htn⟩⟩, hst, e⟩ r hr
    simp only at hst e hsn htn
    have hnn : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    have hst' : s ≤ t := by rw [← NNReal.coe_le_coe]; linarith
    have hsr : s ≤ r := hsn.trans hr
    refine ⟨t - s, ⟨zero_le, tsub_le_self.trans htn⟩, ?_, ?_⟩
    · show 1 / ((n : ℝ) + 1) ≤ ((t - s : NNReal) : ℝ)
      rw [NNReal.coe_sub hst']; linarith
    · show H (H (x, r), t - s) = H (x, r)
      rw [← hs]
      have : t - s + r = (r - s) + t := by
        rw [← NNReal.coe_inj]; push_cast [NNReal.coe_sub hst', NNReal.coe_sub hsr]; ring
      rw [this, hs, e, ← hs, tsub_add_cancel_of_le hsr]
  have hPu : ∀ y, y ∈ P := by
    intro y
    rw [← hPc.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨R, hR⟩ := hmix (interior (F n)) isOpen_interior hn ε hε
    obtain ⟨u, hu, hd⟩ := hR (max R n) (le_max_left _ _) y
    exact ⟨_, hFP u (interior_subset hu) _ (le_max_right _ _), hd⟩
  have hper : ∀ z, ∃ τ : NNReal, 0 < τ ∧ τ ≤ n ∧ H (z, τ) = z := by
    intro z
    obtain ⟨τ, ⟨_, hτn⟩, hτ1, hτ2⟩ := hPu z
    refine ⟨τ, ?_, hτn, hτ2⟩
    rw [← NNReal.coe_pos]
    exact lt_of_lt_of_le (by positivity) hτ1
  have horb : ∀ z r, ∃ q : NNReal, q ≤ n ∧ H (z, r) = H (z, q) := by
    intro z r
    obtain ⟨τ, hτ0, hτn, hτ⟩ := hper z
    obtain ⟨k, hk⟩ := exists_nat_ge (r / τ)
    obtain ⟨q, hq, e⟩ := OMA.W473523.reduce H hs z τ hτ k r (by rwa [div_le_iff₀ hτ0] at hk)
    exact ⟨q, hq.trans hτn, e⟩
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨τ, hτ0, hτn, hτ⟩ := hper x
  have hid : ∀ y, H (y, τ) = y := by
    have hcl : IsClosed {y | H (y, τ) = y} := isClosed_eq (by fun_prop) continuous_id
    intro y
    have hy : y ∈ {y | H (y, τ) = y} := by
      rw [← hcl.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      have hW : IsOpen {p : X × NNReal | dist (H p) (H (x, p.2)) < ε / 2} :=
        isOpen_lt (by fun_prop) continuous_const
      obtain ⟨V, V', hV, hV', hxV, hIV, hsub⟩ := generalized_tube_lemma
        (isCompact_singleton (x := x)) (isCompact_Icc (a := (0 : NNReal)) (b := n)) hW (by
          rintro ⟨a, b⟩ ⟨ha, hb⟩
          obtain rfl : a = x := ha
          simp [hε])
      obtain ⟨R, hR⟩ := hmix V hV ⟨x, hxV rfl⟩ (ε / 2) (half_pos hε)
      obtain ⟨u, hu, hd⟩ := hR R le_rfl y
      obtain ⟨q, hq, e⟩ := horb u R
      refine ⟨H (x, q), ?_, ?_⟩
      · show H (H (x, q), τ) = H (x, q)
        rw [← hs, add_comm, hs, hτ]
      · have h2 : dist (H (u, q)) (H (x, q)) < ε / 2 :=
          hsub (show (u, q) ∈ V ×ˢ V' from ⟨hu, hIV ⟨zero_le, hq⟩⟩)
        rw [e] at hd
        calc dist y (H (x, q)) ≤ dist y (H (u, q)) + dist (H (u, q)) (H (x, q)) :=
              dist_triangle _ _ _
          _ < ε := by linarith
    exact hy
  obtain ⟨p, q, hpq⟩ := exists_pair_ne X
  have hd : 0 < dist p q := dist_pos.mpr hpq
  obtain ⟨R, hR⟩ := hmix (ball p (dist p q / 3)) isOpen_ball ⟨p, mem_ball_self (by positivity)⟩
    (dist p q / 3) (by positivity)
  have hk : ∀ k : ℕ, ∀ u, H (u, k * τ) = u := by
    intro k
    induction k with
    | zero => intro u; simp [h0]
    | succ k ih =>
      intro u
      rw [show ((k + 1 : ℕ) : NNReal) * τ = k * τ + τ by push_cast; ring, hs, hid, ih]
  obtain ⟨k, hk'⟩ := exists_nat_ge (R / τ)
  obtain ⟨u, hu, hdu⟩ := hR (k * τ) (by rwa [div_le_iff₀ hτ0] at hk') q
  rw [hk] at hdu
  have := dist_triangle p u q
  rw [mem_ball, dist_comm] at hu
  rw [dist_comm] at hdu
  linarith
