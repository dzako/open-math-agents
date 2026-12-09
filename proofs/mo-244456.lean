import OMAStatements.S_mo_244456

open Matrix Polynomial OMA.S_mo_244456

private lemma continuous_evaluate (n : ℕ) (A : GL (Fin n) ℝ[X]) :
    Continuous (fun t : ℝ => evaluate n t A) := by
  rw [Units.continuous_iff]
  constructor
  · exact continuous_matrix fun i j => (A.val i j).continuous
  · exact continuous_matrix fun i j => (A⁻¹.val i j).continuous

theorem OMA.solution : type_of% @OMA.S_mo_244456.main := by
  intro n m hcont hleft
  let d : GL (Fin n) ℝ[X] → GL (Fin n) ℝ[X] → ℝ := fun A B =>
    ⨆ t : Set.Icc (0 : ℝ) 1, @dist _ m.toDist (evaluate n t.1 A) (evaluate n t.1 B)
  have hcont_pair : ∀ A B : GL (Fin n) ℝ[X],
      Continuous (fun t : Set.Icc (0 : ℝ) 1 =>
        @dist _ m.toDist (evaluate n t.1 A) (evaluate n t.1 B)) := by
    intro A B
    exact hcont.comp (((continuous_evaluate n A).comp continuous_subtype_val).prodMk
      ((continuous_evaluate n B).comp continuous_subtype_val))
  have hbdd : ∀ A B : GL (Fin n) ℝ[X],
      BddAbove (Set.range fun t : Set.Icc (0 : ℝ) 1 =>
        @dist _ m.toDist (evaluate n t.1 A) (evaluate n t.1 B)) := fun A B =>
    (isCompact_range (hcont_pair A B)).bddAbove
  have hnonneg : ∀ A B : GL (Fin n) ℝ[X], ∀ t : Set.Icc (0 : ℝ) 1,
      0 ≤ @dist _ m.toDist (evaluate n t.1 A) (evaluate n t.1 B) :=
    fun A B t => @dist_nonneg _ m.toPseudoMetricSpace _ _
  have hIcc_ne : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, le_refl 0, zero_le_one⟩⟩
  let M : MetricSpace (GL (Fin n) ℝ[X]) :=
    { dist := d
      dist_self := fun A => by
        dsimp only [d]
        have hzero : (fun t : Set.Icc (0 : ℝ) 1 =>
            @dist _ m.toDist (evaluate n t.1 A) (evaluate n t.1 A)) = fun _ => 0 := by
          ext t
          exact @dist_self _ m.toPseudoMetricSpace _
        rw [hzero, ciSup_const]
      dist_comm := fun A B => by
        dsimp only [d]
        congr 1
        ext t
        exact @dist_comm _ m.toPseudoMetricSpace _ _
      dist_triangle := fun A B C => by
        dsimp only [d]
        refine ciSup_le fun t => ?_
        have htri := @dist_triangle _ m.toPseudoMetricSpace
          (evaluate n t.1 A) (evaluate n t.1 B) (evaluate n t.1 C)
        exact le_trans htri (add_le_add (le_ciSup (hbdd A B) t) (le_ciSup (hbdd B C) t))
      eq_of_dist_eq_zero := fun {A B} hAB => by
        have hpt : ∀ t : Set.Icc (0 : ℝ) 1,
            @dist _ m.toDist (evaluate n t.1 A) (evaluate n t.1 B) = 0 := by
          intro t
          apply le_antisymm _ (hnonneg A B t)
          have hle : @dist _ m.toDist (evaluate n t.1 A) (evaluate n t.1 B) ≤ d A B :=
            le_ciSup (hbdd A B) t
          have h0 : d A B = 0 := hAB
          linarith
        have heval_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, evaluate n t A = evaluate n t B := by
          intro t ht
          exact @eq_of_dist_eq_zero _ m _ _ (hpt ⟨t, ht⟩)
        apply Units.ext
        apply Matrix.ext
        intro i j
        have hsub : A.val i j - B.val i j = 0 := by
          by_contra hne
          have hinf : (Set.Icc (0 : ℝ) 1).Infinite := Set.Icc_infinite zero_lt_one
          have hsub_roots : Set.Icc (0 : ℝ) 1 ⊆ ((A.val i j - B.val i j).roots.toFinset : Set ℝ) := by
            intro t ht
            rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
              Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
            have hmat := congrArg (fun g : GL (Fin n) ℝ => g.val i j) (heval_eq t ht)
            exact hmat
          exact hinf ((A.val i j - B.val i j).roots.toFinset.finite_toSet.subset hsub_roots)
        exact sub_eq_zero.mp hsub }
  refine ⟨M, ?_, ?_, ?_⟩
  · intro A B
    rfl
  · intro A B C
    change d (A * B) (A * C) = d B C
    dsimp only [d]
    congr 1
    ext t
    rw [map_mul, map_mul]
    exact hleft _ _ _
  · intro A B
    change d (constants n A) (constants n B) = @dist _ m.toDist A B
    dsimp only [d]
    have hconst : ∀ t : Set.Icc (0 : ℝ) 1, evaluate n t.1 (constants n A) = A := by
      intro t
      apply Units.ext
      ext i j
      change (C (A.val i j)).eval t.1 = A.val i j
      exact Polynomial.eval_C
    have hconstB : ∀ t : Set.Icc (0 : ℝ) 1, evaluate n t.1 (constants n B) = B := by
      intro t
      apply Units.ext
      ext i j
      change (C (B.val i j)).eval t.1 = B.val i j
      exact Polynomial.eval_C
    simp_rw [hconst, hconstB]
    exact ciSup_const
