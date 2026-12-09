import OMAStatements.S_mo_41520
import Mathlib

/-!
Proof that the Ising partition function at `(J, h)` can be recovered from two gradient
evaluations by adjoining either an isolated vertex (`h ≠ 0`) or a single disjoint edge
(`J ≠ 0`), and equals `2^|V|` at `(0, 0)`.
-/

open scoped BigOperators
open OMA.S_mo_41520

private lemma energy_disjoint {V W : Type*} (E : Finset (V × V)) (F : Finset (W × W))
    (s : V → Bool) (t : W → Bool) :
    energy (disjoint E F) (Sum.elim s t) = energy E s + energy F t := by
  classical
  have hdisj : Disjoint
      (E.map ((Function.Embedding.inl : V ↪ V ⊕ W).prodMap Function.Embedding.inl))
      (F.map ((Function.Embedding.inr : W ↪ V ⊕ W).prodMap Function.Embedding.inr)) := by
    rw [Finset.disjoint_left]
    intro e heE heF
    rcases Finset.mem_map.mp heE with ⟨e1, _, rfl⟩
    rcases Finset.mem_map.mp heF with ⟨e2, _, hEq⟩
    have h1 := congrArg Prod.fst hEq
    simp at h1
  have hunion :
      energy (disjoint E F) (Sum.elim s t) =
        (∑ e ∈ E.map ((Function.Embedding.inl : V ↪ V ⊕ W).prodMap Function.Embedding.inl),
          spin (Sum.elim s t e.1) * spin (Sum.elim s t e.2)) +
        (∑ e ∈ F.map ((Function.Embedding.inr : W ↪ V ⊕ W).prodMap Function.Embedding.inr),
          spin (Sum.elim s t e.1) * spin (Sum.elim s t e.2)) := by
    unfold energy disjoint
    convert Finset.sum_union hdisj
  rw [hunion, Finset.sum_map, Finset.sum_map]
  simp [energy]

private lemma magnetization_elim {V W : Type*} [Fintype V] [Fintype W]
    (s : V → Bool) (t : W → Bool) :
    magnetization (Sum.elim s t) = magnetization s + magnetization t := by
  simp [magnetization, Fintype.sum_sum_type]

private lemma partition_disjoint {V W : Type*} [Fintype V] [Fintype W]
    (E : Finset (V × V)) (F : Finset (W × W)) (J h : ℝ) :
    partition (disjoint E F) J h = partition E J h * partition F J h := by
  classical
  have hsum :
      partition (disjoint E F) J h =
        ∑ p : (V → Bool) × (W → Bool),
          Real.exp (J * energy (disjoint E F) (Sum.elim p.1 p.2) +
            h * magnetization (Sum.elim p.1 p.2)) := by
    unfold partition
    trans (∑ s : V ⊕ W → Bool,
        Real.exp (J * energy (disjoint E F) s + h * magnetization s))
    · exact Finset.sum_congr (by ext s; simp) fun _ _ => rfl
    refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow V W Bool) _
      (fun p : (V → Bool) × (W → Bool) =>
        Real.exp (J * energy (disjoint E F) (Sum.elim p.1 p.2) +
          h * magnetization (Sum.elim p.1 p.2))) fun u => ?_
    have hu : Sum.elim (fun v => u (Sum.inl v)) (fun w => u (Sum.inr w)) = u := by
      ext x
      cases x <;> rfl
    change Real.exp (J * energy (disjoint E F) u + h * magnetization u) =
      Real.exp (J * energy (disjoint E F) (Sum.elim (fun v => u (Sum.inl v)) (fun w => u (Sum.inr w))) +
        h * magnetization (Sum.elim (fun v => u (Sum.inl v)) (fun w => u (Sum.inr w))))
    rw [hu]
  rw [hsum, Fintype.sum_prod_type]
  have hfac :
      (∑ s : V → Bool, ∑ t : W → Bool,
        Real.exp (J * energy (disjoint E F) (Sum.elim s t) + h * magnetization (Sum.elim s t))) =
      ∑ s : V → Bool, ∑ t : W → Bool,
        Real.exp (J * energy E s + h * magnetization s) *
          Real.exp (J * energy F t + h * magnetization t) := by
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [energy_disjoint, magnetization_elim, ← Real.exp_add]
    congr 1
    ring
  rw [hfac]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rfl

private lemma partition_empty_unit (J h : ℝ) :
    partition (∅ : Finset (Unit × Unit)) J h = Real.exp h + Real.exp (-h) := by
  classical
  have heq :
      partition (∅ : Finset (Unit × Unit)) J h =
        ∑ b : Bool, Real.exp (h * spin b) := by
    unfold partition
    trans (∑ s : Unit → Bool,
        Real.exp (J * energy (∅ : Finset (Unit × Unit)) s + h * magnetization s))
    · exact Finset.sum_congr (by ext s; simp) fun _ _ => rfl
    refine Fintype.sum_equiv (Equiv.funUnique Unit Bool) _
      (fun b : Bool => Real.exp (h * spin b)) fun t => ?_
    simp [energy, magnetization]
  rw [heq, Fintype.sum_bool]
  simp [spin]

private lemma partition_oneEdge_gadget (x : ℝ) :
    partition ({(false, true)} : Finset (Bool × Bool)) x 0 =
      2 * Real.exp x + 2 * Real.exp (-x) := by
  classical
  let e : (Bool → Bool) ≃ Bool × Bool :=
    { toFun := fun t => (t false, t true)
      invFun := fun p b => if b then p.2 else p.1
      left_inv := fun t => by ext b; cases b <;> rfl
      right_inv := fun p => by cases p; rfl }
  have heq :
      partition ({(false, true)} : Finset (Bool × Bool)) x 0 =
        ∑ p : Bool × Bool, Real.exp (x * (spin p.1 * spin p.2)) := by
    unfold partition
    trans (∑ s : Bool → Bool,
        Real.exp (x * energy ({(false, true)} : Finset (Bool × Bool)) s + 0 * magnetization s))
    · exact Finset.sum_congr (by ext s; simp) fun _ _ => rfl
    refine Fintype.sum_equiv e _
      (fun p : Bool × Bool => Real.exp (x * (spin p.1 * spin p.2))) fun t => ?_
    simp [e, energy]
  rw [heq, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
  simp [spin]
  ring

private lemma differentiableAt_partition_h {V : Type*} [Fintype V]
    (E : Finset (V × V)) (J h : ℝ) :
    DifferentiableAt ℝ (partition E J) h := by
  classical
  have heq : partition E J =
      fun y => ∑ s : V → Bool, Real.exp (J * energy E s + y * magnetization s) := by
    ext y
    rfl
  rw [heq]
  exact DifferentiableAt.fun_sum fun s _ =>
    (((differentiableAt_id.mul_const _).const_add _).exp)

private lemma differentiableAt_partition_J {V : Type*} [Fintype V]
    (E : Finset (V × V)) (J : ℝ) :
    DifferentiableAt ℝ (fun x => partition E x 0) J := by
  classical
  have heq : (fun x => partition E x 0) =
      fun x => ∑ s : V → Bool, Real.exp (x * energy E s + 0 * magnetization s) := by
    ext x
    rfl
  rw [heq]
  exact DifferentiableAt.fun_sum fun s _ =>
    (((differentiableAt_id.mul_const _).add_const _).exp)

theorem OMA.solution : type_of% @OMA.S_mo_41520.main := by
  intro V _ E
  refine ⟨?_, ?_, ?_⟩
  · intro J h hh
    have hfun : partition (isolated E) J =
        fun y => (Real.exp y + Real.exp (-y)) * partition E J y := by
      ext y
      rw [isolated, partition_disjoint, partition_empty_unit, mul_comm]
    have hg : HasDerivAt (fun y => Real.exp y + Real.exp (-y))
        (Real.exp h - Real.exp (-h)) h := by
      have h1 : HasDerivAt (fun y : ℝ => Real.exp y) (Real.exp h) h := Real.hasDerivAt_exp h
      have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-h) * (-1)) h :=
        (Real.hasDerivAt_exp (-h)).comp h (hasDerivAt_neg h)
      exact (h1.add h2).congr_deriv (by ring)
    have hp : HasDerivAt (partition E J) (deriv (partition E J) h) h :=
      (differentiableAt_partition_h E J h).hasDerivAt
    have hprod : deriv (partition (isolated E) J) h =
        (Real.exp h - Real.exp (-h)) * partition E J h +
          (Real.exp h + Real.exp (-h)) * deriv (partition E J) h := by
      rw [hfun]
      exact (hg.mul hp).deriv
    have hne : Real.exp h - Real.exp (-h) ≠ 0 := by
      intro h0
      exact hh (by linarith [Real.exp_injective (sub_eq_zero.mp h0)])
    rw [hprod]
    field_simp [hne]
    ring
  · intro J hJ
    have hfun : (fun x => partition (oneEdge E) x 0) =
        fun x => (2 * Real.exp x + 2 * Real.exp (-x)) * partition E x 0 := by
      ext x
      rw [oneEdge, partition_disjoint, partition_oneEdge_gadget, mul_comm]
    have hg : HasDerivAt (fun x => 2 * Real.exp x + 2 * Real.exp (-x))
        (2 * Real.exp J - 2 * Real.exp (-J)) J := by
      have h1 : HasDerivAt (fun x : ℝ => 2 * Real.exp x) (2 * Real.exp J) J :=
        (Real.hasDerivAt_exp J).const_mul (2 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ => 2 * Real.exp (-x)) (2 * (Real.exp (-J) * (-1))) J :=
        ((Real.hasDerivAt_exp (-J)).comp J (hasDerivAt_neg J)).const_mul (2 : ℝ)
      exact (h1.add h2).congr_deriv (by ring)
    have hp : HasDerivAt (fun x => partition E x 0) (deriv (fun x => partition E x 0) J) J :=
      (differentiableAt_partition_J E J).hasDerivAt
    have hprod : deriv (fun x => partition (oneEdge E) x 0) J =
        (2 * Real.exp J - 2 * Real.exp (-J)) * partition E J 0 +
          (2 * Real.exp J + 2 * Real.exp (-J)) * deriv (fun x => partition E x 0) J := by
      rw [hfun]
      exact (hg.mul hp).deriv
    have hne : Real.exp J - Real.exp (-J) ≠ 0 := by
      intro h0
      exact hJ (by linarith [Real.exp_injective (sub_eq_zero.mp h0)])
    have hne2 : 2 * Real.exp J - 2 * Real.exp (-J) ≠ 0 := by
      intro h0
      exact hne (by linarith)
    rw [hprod]
    field_simp [hne, hne2]
    ring
  · classical
    simp [partition]
