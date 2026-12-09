import OMAStatements.S_mo_442553
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Basic
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Proof of MathOverflow 442553 (`OMA.S_mo_442553.main`)

1. For any compact topological space `X : Type u`, the canonical map from the space of
   quasicomponents `Quotient (quasicomponentSetoid X)` to `ProDiscrete X` is a continuous
   bijection onto a T2 space from a compact space, hence a homeomorphism.
2. For `X = Omega1 := (Cardinal.aleph.{0} 1).ord.ToType` equipped with the order topology,
   every discrete quotient stabilizes on a co-bounded tail, yielding a compatible family
   `tailFamily : ProDiscrete X` not in the range of `canonical`.
-/

namespace MO442553Proof

open Set Filter TopologicalSpace
open scoped Cardinal Topology
open OMA.S_mo_442553

section CompactPart

universe u

lemma canonical_continuous {X : Type u} [TopologicalSpace X] :
    Continuous (canonical (X := X)) := by
  refine continuous_quot_lift _ ?_
  refine Continuous.subtype_mk ?_ _
  exact continuous_pi fun Q => Q.proj_continuous

lemma canonical_injective {X : Type u} [TopologicalSpace X] :
    Function.Injective (canonical (X := X)) := by
  intro a b hab
  refine Quotient.inductionOn₂ a b (fun x y hxy => ?_) hab
  apply Quotient.sound
  intro U hU
  have hQ : (DiscreteQuotient.ofIsClopen hU).proj x =
      (DiscreteQuotient.ofIsClopen hU).proj y :=
    congrFun (congrArg Subtype.val hxy) (DiscreteQuotient.ofIsClopen hU)
  exact Quotient.eq''.mp hQ

lemma canonical_surjective {X : Type u} [TopologicalSpace X] [CompactSpace X] :
    Function.Surjective (canonical (X := X)) := by
  intro a
  obtain ⟨x, hx⟩ := DiscreteQuotient.exists_of_compat a.1 a.2
  refine ⟨Quotient.mk'' x, Subtype.ext ?_⟩
  funext Q
  exact hx Q

theorem compact_homeomorph (X : Type u) [TopologicalSpace X] [CompactSpace X] :
    ∃ e : Quotient (quasicomponentSetoid X) ≃ₜ ProDiscrete X,
      (e : Quotient (quasicomponentSetoid X) → ProDiscrete X) = canonical := by
  let eEquiv : Quotient (quasicomponentSetoid X) ≃ ProDiscrete X :=
    Equiv.ofBijective canonical ⟨canonical_injective, canonical_surjective⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := eEquiv) canonical_continuous, ?_⟩
  rfl

end CompactPart

section CounterexamplePart

private abbrev Omega1 : Type := (Cardinal.aleph.{0} 1).ord.ToType

private lemma omega1_ord_ne_zero : (Cardinal.aleph.{0} 1).ord ≠ 0 := by
  intro h
  have h1 : (Cardinal.aleph.{0} 1).ord.card = 0 := by rw [h, Ordinal.card_zero]
  rw [Cardinal.card_ord] at h1
  have hpos : (0 : Cardinal.{0}) < Cardinal.aleph.{0} 1 := Cardinal.aleph_pos 1
  exact hpos.ne' h1

private lemma omega1_nonempty : Nonempty Omega1 :=
  Ordinal.nonempty_toType_iff.mpr omega1_ord_ne_zero

private lemma omega1_uncountable : ¬ Countable Omega1 := by
  intro hc
  have hle : #Omega1 ≤ Cardinal.aleph0.{0} := Cardinal.mk_le_aleph0
  rw [Cardinal.mk_toType, Cardinal.card_ord] at hle
  exact (Cardinal.aleph0_lt_aleph_one.not_ge hle)

private lemma omega1_countable_Iio (x : Omega1) : (Set.Iio x).Countable := by
  have hlt : #(Set.Iio x) < Cardinal.aleph.{0} 1 := by
    have hlt' := Cardinal.mk_Iio_lt x (by simp)
    rwa [Cardinal.mk_toType, Cardinal.card_ord] at hlt'
  exact Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lt_aleph_one_iff.mp hlt)

private lemma omega1_countable_Iic (x : Omega1) : (Set.Iic x).Countable := by
  have hEq : Set.Iic x = insert x (Set.Iio x) := by
    ext y
    simp [le_iff_lt_or_eq, eq_comm]
  rw [hEq]
  exact (omega1_countable_Iio x).insert x

private lemma omega1_countable_strict_ub (S : Set Omega1) (hS : S.Countable) :
    ∃ b : Omega1, ∀ x ∈ S, x < b := by
  by_contra h
  push Not at h
  have hcov : (Set.univ : Set Omega1) = ⋃ x ∈ S, Set.Iic x := by
    ext y
    simp only [mem_univ, mem_iUnion, mem_Iic, exists_prop, true_iff]
    exact h y
  have hcUniv : (Set.univ : Set Omega1).Countable := by
    rw [hcov]
    exact hS.biUnion fun x _ => omega1_countable_Iic x
  exact omega1_uncountable (countable_univ_iff.mp hcUniv)

private lemma omega1_exists_lub (S : Set Omega1) (_hne : S.Nonempty) (hbdd : BddAbove S) :
    ∃ m : Omega1, IsLUB S m := by
  obtain ⟨m, hm, hmin⟩ := wellFounded_lt.has_min (upperBounds S) hbdd
  exact ⟨m, hm, fun y hy => not_lt.mp fun hlt => hmin y hy hlt⟩

private lemma omega1_isClopen_Iic [TopologicalSpace Omega1] [OrderTopology Omega1]
    (x : Omega1) : IsClopen (Set.Iic x) := by
  refine ⟨isClosed_Iic, ?_⟩
  obtain ⟨b, hb⟩ := omega1_countable_strict_ub {x} (countable_singleton x)
  have hne : {y : Omega1 | x < y}.Nonempty := ⟨b, hb x rfl⟩
  obtain ⟨y0, hy0, hy0_min⟩ := wellFounded_lt.has_min {y : Omega1 | x < y} hne
  have hEq : Set.Iic x = Set.Iio y0 := by
    ext z
    simp only [mem_Iic, mem_Iio]
    constructor
    · intro hzx
      exact lt_of_le_of_lt hzx hy0
    · intro hzy0
      by_contra hzx
      exact hy0_min z (lt_of_not_ge hzx) hzy0
  rw [hEq]
  exact isOpen_Iio

private lemma omega1_exists_strictMono_bound_step
    [TopologicalSpace Omega1] (Q : DiscreteQuotient Omega1)
    (hbnd : ∀ c : Q, ∃ u : Omega1, ∀ x : Omega1, Q.proj x = c → x ≤ u)
    (y : Omega1) :
    ∃ z : Omega1, y < z ∧ ∀ x ≤ y, Classical.choose (hbnd (Q.proj x)) < z := by
  let S : Set Omega1 := insert y ((fun x => Classical.choose (hbnd (Q.proj x))) '' Set.Iic y)
  have hS : S.Countable := (countable_singleton y).union ((omega1_countable_Iic y).image _)
  obtain ⟨z, hz⟩ := omega1_countable_strict_ub S hS
  refine ⟨z, hz y (mem_insert y _), fun x hxy => hz _ (mem_insert_of_mem _ ⟨x, hxy, rfl⟩)⟩

private noncomputable def gammaSeq
    [TopologicalSpace Omega1] (Q : DiscreteQuotient Omega1)
    (hbnd : ∀ c : Q, ∃ u : Omega1, ∀ x : Omega1, Q.proj x = c → x ≤ u) :
    ℕ → Omega1
  | 0 => Classical.choice omega1_nonempty
  | n + 1 => Classical.choose (omega1_exists_strictMono_bound_step Q hbnd (gammaSeq Q hbnd n))

private lemma gammaSeq_strictMono
    [TopologicalSpace Omega1] (Q : DiscreteQuotient Omega1)
    (hbnd : ∀ c : Q, ∃ u : Omega1, ∀ x : Omega1, Q.proj x = c → x ≤ u) :
    StrictMono (gammaSeq Q hbnd) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  exact (Classical.choose_spec (omega1_exists_strictMono_bound_step Q hbnd (gammaSeq Q hbnd n))).1

private lemma omega1_exists_unbounded_fiber
    [TopologicalSpace Omega1] [OrderTopology Omega1]
    (Q : DiscreteQuotient Omega1) :
    ∃ c : Q, ∀ b : Omega1, ∃ x : Omega1, b < x ∧ Q.proj x = c := by
  by_contra hnot
  push Not at hnot
  have hbnd : ∀ c : Q, ∃ u : Omega1, ∀ x : Omega1, Q.proj x = c → x ≤ u := by
    intro c
    obtain ⟨u, hu⟩ := hnot c
    exact ⟨u, fun x hx => not_lt.mp fun hlt => hu x hlt hx⟩
  let γ := gammaSeq Q hbnd
  have hmono : StrictMono γ := gammaSeq_strictMono Q hbnd
  obtain ⟨ub, hub⟩ := omega1_countable_strict_ub (Set.range γ) (countable_range γ)
  have hbdd : BddAbove (Set.range γ) := ⟨ub, fun _ ⟨n, hn⟩ => hn ▸ (hub _ ⟨n, rfl⟩).le⟩
  obtain ⟨lam, hlam⟩ := omega1_exists_lub (Set.range γ) ⟨γ 0, 0, rfl⟩ hbdd
  have h0lam : γ 0 < lam := lt_of_lt_of_le (hmono Nat.zero_lt_one) (hlam.1 ⟨1, rfl⟩)
  have hOpen : IsOpen (Q.proj ⁻¹' {Q.proj lam}) := Q.isOpen_preimage {Q.proj lam}
  have hNhds : Q.proj ⁻¹' {Q.proj lam} ∈ 𝓝 lam := hOpen.mem_nhds rfl
  obtain ⟨a, ha_lt, ha_sub⟩ := exists_Ioc_subset_of_mem_nhds hNhds ⟨γ 0, h0lam⟩
  have ha_not_ub : ¬ a ∈ upperBounds (Set.range γ) := fun h => (hlam.2 h).not_gt ha_lt
  simp only [upperBounds, mem_ofPred_eq, mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    not_forall, not_le] at ha_not_ub
  obtain ⟨n, hn⟩ := ha_not_ub
  have hgn_mem : γ n ∈ Set.Ioc a lam := ⟨hn, hlam.1 ⟨n, rfl⟩⟩
  have hproj : Q.proj (γ n) = Q.proj lam := ha_sub hgn_mem
  have hlam_le : lam ≤ Classical.choose (hbnd (Q.proj (γ n))) :=
    Classical.choose_spec (hbnd (Q.proj (γ n))) lam hproj.symm
  have hstep : Classical.choose (hbnd (Q.proj (γ n))) < γ (n + 1) :=
    (Classical.choose_spec (omega1_exists_strictMono_bound_step Q hbnd (γ n))).2 (γ n) le_rfl
  exact (lt_of_le_of_lt hlam_le hstep).not_ge (hlam.1 ⟨n + 1, rfl⟩)

private noncomputable def interlaceSeq
    [TopologicalSpace Omega1] (Q : DiscreteQuotient Omega1) (c : Q)
    (hc1 : ∀ b : Omega1, ∃ x : Omega1, b < x ∧ Q.proj x = c)
    (hc2 : ∀ b : Omega1, ∃ x : Omega1, b < x ∧ Q.proj x ≠ c) :
    ℕ → Omega1
  | 0 => Classical.choose (hc1 (Classical.choice omega1_nonempty))
  | n + 1 =>
    if Even (n + 1) then
      Classical.choose (hc1 (interlaceSeq Q c hc1 hc2 n))
    else
      Classical.choose (hc2 (interlaceSeq Q c hc1 hc2 n))

private lemma interlaceSeq_strictMono
    [TopologicalSpace Omega1] (Q : DiscreteQuotient Omega1) (c : Q)
    (hc1 : ∀ b : Omega1, ∃ x : Omega1, b < x ∧ Q.proj x = c)
    (hc2 : ∀ b : Omega1, ∃ x : Omega1, b < x ∧ Q.proj x ≠ c) :
    StrictMono (interlaceSeq Q c hc1 hc2) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  dsimp [interlaceSeq]
  split_ifs
  · exact (Classical.choose_spec (hc1 (interlaceSeq Q c hc1 hc2 n))).1
  · exact (Classical.choose_spec (hc2 (interlaceSeq Q c hc1 hc2 n))).1

private lemma interlaceSeq_even
    [TopologicalSpace Omega1] (Q : DiscreteQuotient Omega1) (c : Q)
    (hc1 : ∀ b : Omega1, ∃ x : Omega1, b < x ∧ Q.proj x = c)
    (hc2 : ∀ b : Omega1, ∃ x : Omega1, b < x ∧ Q.proj x ≠ c)
    (k : ℕ) :
    Q.proj (interlaceSeq Q c hc1 hc2 (2 * k)) = c := by
  cases k with
  | zero =>
    exact (Classical.choose_spec (hc1 (Classical.choice omega1_nonempty))).2
  | succ k =>
    have hev : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
    have hEq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hEq]
    dsimp [interlaceSeq]
    rw [if_pos hev]
    exact (Classical.choose_spec (hc1 (interlaceSeq Q c hc1 hc2 (2 * k + 1)))).2

private lemma interlaceSeq_odd
    [TopologicalSpace Omega1] (Q : DiscreteQuotient Omega1) (c : Q)
    (hc1 : ∀ b : Omega1, ∃ x : Omega1, b < x ∧ Q.proj x = c)
    (hc2 : ∀ b : Omega1, ∃ x : Omega1, b < x ∧ Q.proj x ≠ c)
    (k : ℕ) :
    Q.proj (interlaceSeq Q c hc1 hc2 (2 * k + 1)) ≠ c := by
  have hodd : ¬ Even (2 * k + 1) := by
    rintro ⟨m, hm⟩
    omega
  dsimp [interlaceSeq]
  rw [if_neg hodd]
  exact (Classical.choose_spec (hc2 (interlaceSeq Q c hc1 hc2 (2 * k)))).2

private lemma omega1_discreteQuotient_eventually_const
    [TopologicalSpace Omega1] [OrderTopology Omega1]
    (Q : DiscreteQuotient Omega1) :
    ∃ c : Q, ∃ b : Omega1, ∀ x : Omega1, b ≤ x → Q.proj x = c := by
  obtain ⟨c, hc1⟩ := omega1_exists_unbounded_fiber Q
  by_cases hc2 : ∀ b : Omega1, ∃ x : Omega1, b < x ∧ Q.proj x ≠ c
  · exfalso
    let z := interlaceSeq Q c hc1 hc2
    have hmono : StrictMono z := interlaceSeq_strictMono Q c hc1 hc2
    obtain ⟨ub, hub⟩ := omega1_countable_strict_ub (Set.range z) (countable_range z)
    have hbdd : BddAbove (Set.range z) := ⟨ub, fun _ ⟨n, hn⟩ => hn ▸ (hub _ ⟨n, rfl⟩).le⟩
    obtain ⟨lam, hlam⟩ := omega1_exists_lub (Set.range z) ⟨z 0, 0, rfl⟩ hbdd
    have h0lam : z 0 < lam := lt_of_lt_of_le (hmono Nat.zero_lt_one) (hlam.1 ⟨1, rfl⟩)
    have hOpen : IsOpen (Q.proj ⁻¹' {Q.proj lam}) := Q.isOpen_preimage {Q.proj lam}
    obtain ⟨a, ha_lt, ha_sub⟩ := exists_Ioc_subset_of_mem_nhds (hOpen.mem_nhds rfl) ⟨z 0, h0lam⟩
    have ha_not_ub : ¬ a ∈ upperBounds (Set.range z) := fun h => (hlam.2 h).not_gt ha_lt
    simp only [upperBounds, mem_ofPred_eq, mem_range, forall_exists_index, forall_apply_eq_imp_iff,
      not_forall, not_le] at ha_not_ub
    obtain ⟨n, hn⟩ := ha_not_ub
    have h2n : a < z (2 * n) := lt_of_lt_of_le hn (hmono.monotone (by omega))
    have h2n1 : a < z (2 * n + 1) := lt_of_lt_of_le hn (hmono.monotone (by omega))
    have hp1 : Q.proj (z (2 * n)) = Q.proj lam := ha_sub ⟨h2n, hlam.1 ⟨2 * n, rfl⟩⟩
    have hp2 : Q.proj (z (2 * n + 1)) = Q.proj lam := ha_sub ⟨h2n1, hlam.1 ⟨2 * n + 1, rfl⟩⟩
    have heq : Q.proj (z (2 * n)) = Q.proj (z (2 * n + 1)) := hp1.trans hp2.symm
    rw [interlaceSeq_even Q c hc1 hc2 n] at heq
    exact interlaceSeq_odd Q c hc1 hc2 n heq.symm
  · push Not at hc2
    obtain ⟨b0, hb0⟩ := hc2
    obtain ⟨b, hb⟩ := omega1_countable_strict_ub {b0} (countable_singleton b0)
    refine ⟨c, b, fun x hbx => ?_⟩
    by_contra hne
    exact hne (hb0 x (lt_of_lt_of_le (hb b0 rfl) hbx))

private noncomputable def tailVal
    [TopologicalSpace Omega1] [OrderTopology Omega1]
    (Q : DiscreteQuotient Omega1) : Q :=
  Classical.choose (omega1_discreteQuotient_eventually_const Q)

private lemma tailVal_spec
    [TopologicalSpace Omega1] [OrderTopology Omega1]
    (Q : DiscreteQuotient Omega1) :
    ∃ b : Omega1, ∀ x : Omega1, b ≤ x → Q.proj x = tailVal Q :=
  Classical.choose_spec (omega1_discreteQuotient_eventually_const Q)

private noncomputable def tailFamily
    [TopologicalSpace Omega1] [OrderTopology Omega1] :
    ProDiscrete Omega1 := by
  refine ⟨tailVal, fun A B h => ?_⟩
  obtain ⟨bA, hbA⟩ := tailVal_spec A
  obtain ⟨bB, hbB⟩ := tailVal_spec B
  let x : Omega1 := max bA bB
  have hA : A.proj x = tailVal A := hbA x (le_max_left bA bB)
  have hB : B.proj x = tailVal B := hbB x (le_max_right bA bB)
  rw [← hA, DiscreteQuotient.ofLE_proj, hB]

theorem omega1_not_surjective :
    ∃ (X : Type) (_ : TopologicalSpace X), ¬ Function.Surjective (canonical (X := X)) := by
  refine ⟨Omega1, Preorder.topology Omega1, fun hsurj => ?_⟩
  let _ : TopologicalSpace Omega1 := Preorder.topology Omega1
  have : OrderTopology Omega1 := ⟨rfl⟩
  obtain ⟨q, hq⟩ := hsurj tailFamily
  refine Quotient.inductionOn q (fun x hx => ?_) hq
  let Q : DiscreteQuotient Omega1 := DiscreteQuotient.ofIsClopen (omega1_isClopen_Iic x)
  obtain ⟨b, hb⟩ := tailVal_spec Q
  obtain ⟨y, hy⟩ := omega1_countable_strict_ub {x, b} ((countable_singleton b).insert x)
  have hyx : x < y := hy x (mem_insert x _)
  have hyb : b < y := hy b (mem_insert_of_mem _ rfl)
  have hQ : Q.proj x = tailVal Q := congrFun (congrArg Subtype.val hx) Q
  have hQy : Q.proj y = tailVal Q := hb y hyb.le
  have hxy : Q.proj x = Q.proj y := hQ.trans hQy.symm
  have hIic : x ∈ Set.Iic x ↔ y ∈ Set.Iic x := Quotient.eq''.mp hxy
  exact hyx.not_ge (hIic.mp (mem_Iic.mpr le_rfl))

end CounterexamplePart

end MO442553Proof

theorem OMA.solution : type_of% @OMA.S_mo_442553.main :=
  ⟨MO442553Proof.compact_homeomorph, MO442553Proof.omega1_not_surjective⟩
