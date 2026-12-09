import OMAStatements.S_mo_506874
import Mathlib

/-!
# Proof for MathOverflow 506874

Over any commutative ring `R`, we prove that the Grassmann–Plücker locus in `⋀[R]^k (Fin n → R)`
is closed under the exterior join (`join u v`).

Key steps:
1. Construct Cartan's interior multiplication / contraction `contract R m` as an odd graded
   derivation on `ExteriorAlgebra R (Fin n → R)` using a 2×2 upper-triangular representation
   (`cartanHom`), yielding `contract_mul`, `contract_parityAut`, `contract_anticomm`, and
   `contract_sq` without any `2`-torsion assumptions.
2. Identify the `Module.Basis.exteriorPower` basis elements with sorted wedges `wedgeFinset R S`
   and show `SatisfiesGrassmannPlucker w ↔ ∀ I, I.card + 1 = k → contractList R (I.sort (· ≤ ·)) w * w = 0`.
3. Show by graded Leibniz (`SplitTerms`) that for `u ∈ ⋀^i` and `v ∈ ⋀^j`, every iterated
   contraction `D_I (u * v)` with `|I| = i + j - 1` lies in the span of terms `D_{l₁} u * D_{l₂} v`
   with `|l₁| + |l₂| = i + j - 1`, each of which annihilates `u * v` on the left by degree
   vanishing, centrality in top contraction degree, graded anticommutativity, and the
   Plücker–Cartan criterion for `u` and `v`.
-/

namespace OMA.P_mo_506874

open Finset OMA.S_mo_506874 exteriorPower
open scoped DirectSum BigOperators

section Cartan

private abbrev ExtAlg (R : Type*) [CommRing R] (n : ℕ) := ExteriorAlgebra R (Fin n → R)

private noncomputable def cartanOp (R : Type*) [CommRing R] {n : ℕ} (m : Fin n) :
    (Fin n → R) →ₗ[R] Module.End R (ExtAlg R n × ExtAlg R n) where
  toFun x :=
    { toFun := fun p => (ExteriorAlgebra.ι R x * p.1, x m • p.1 - ExteriorAlgebra.ι R x * p.2)
      map_add' := fun p q => by
        refine Prod.ext ?_ ?_
        · simp [mul_add]
        · simp only [Prod.fst_add, Prod.snd_add, smul_add, mul_add]; abel
      map_smul' := fun c p => by
        refine Prod.ext ?_ ?_
        · simp
        · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_sub,
            smul_comm c (x m), mul_smul_comm] }
  map_add' x y := by
    refine LinearMap.ext fun p => Prod.ext ?_ ?_
    · simp [map_add, add_mul]
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.snd_add,
        Pi.add_apply, add_smul, map_add, add_mul]
      abel
  map_smul' c x := by
    refine LinearMap.ext fun p => Prod.ext ?_ ?_
    · simp [map_smul]
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_snd,
        RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, smul_sub, map_smul, smul_mul_assoc]

private lemma cartanOp_sq (R : Type*) [CommRing R] {n : ℕ} (m : Fin n) (x : Fin n → R) :
    cartanOp R m x * cartanOp R m x = 0 := by
  refine LinearMap.ext fun p => Prod.ext ?_ ?_
  · simp [Module.End.mul_apply, cartanOp, ← mul_assoc]
  · simp only [Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk, cartanOp, LinearMap.zero_apply,
      Prod.snd_zero]
    rw [mul_sub, mul_smul_comm, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, sub_zero, sub_self]

private noncomputable def cartanHom (R : Type*) [CommRing R] {n : ℕ} (m : Fin n) :
    ExtAlg R n →ₐ[R] Module.End R (ExtAlg R n × ExtAlg R n) :=
  ExteriorAlgebra.lift R ⟨cartanOp R m, cartanOp_sq R m⟩

private noncomputable def parityAut (R : Type*) [CommRing R] {n : ℕ} :
    ExtAlg R n →ₐ[R] ExtAlg R n :=
  ExteriorAlgebra.lift R
    ⟨-ExteriorAlgebra.ι R, fun x => by simp⟩

private noncomputable def contract (R : Type*) [CommRing R] {n : ℕ} (m : Fin n) :
    ExtAlg R n →ₗ[R] ExtAlg R n where
  toFun w := (cartanHom R m w (1, 0)).2
  map_add' u v := by simp [map_add]
  map_smul' c u := by simp [map_smul]

private lemma parityAut_ι (R : Type*) [CommRing R] {n : ℕ} (x : Fin n → R) :
    parityAut R (ExteriorAlgebra.ι R x) = -ExteriorAlgebra.ι R x := by
  simp [parityAut]

private lemma parityAut_invol (R : Type*) [CommRing R] {n : ℕ} (w : ExtAlg R n) :
    parityAut R (parityAut R w) = w := by
  induction w using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι x => simp [parityAut_ι]
  | mul u v hu hv => simp [map_mul, hu, hv]
  | add u v hu hv => simp [map_add, hu, hv]

private lemma contract_algebraMap (R : Type*) [CommRing R] {n : ℕ} (m : Fin n) (r : R) :
    contract R m (algebraMap R (ExtAlg R n) r) = 0 := by
  simp [contract, Algebra.algebraMap_eq_smul_one]

private lemma contract_ι (R : Type*) [CommRing R] {n : ℕ} (m : Fin n) (x : Fin n → R) :
    contract R m (ExteriorAlgebra.ι R x) = algebraMap R (ExtAlg R n) (x m) := by
  simp [contract, cartanHom, cartanOp, Algebra.algebraMap_eq_smul_one]

private lemma cartanHom_apply (R : Type*) [CommRing R] {n : ℕ} (m : Fin n) (w : ExtAlg R n)
    (p : ExtAlg R n × ExtAlg R n) :
    cartanHom R m w p = (w * p.1, contract R m w * p.1 + parityAut R w * p.2) := by
  induction w using ExteriorAlgebra.induction generalizing p with
  | algebraMap r =>
    refine Prod.ext ?_ ?_
    · simp [Algebra.smul_def]
    · simp [contract_algebraMap, Algebra.smul_def]
  | ι x =>
    simp [contract_ι, cartanHom, cartanOp, parityAut_ι, Algebra.smul_def, sub_eq_add_neg]
  | mul u v hu hv =>
    have hmul : ∀ q : ExtAlg R n × ExtAlg R n,
        cartanHom R m (u * v) q =
          ((u * v) * q.1,
            (contract R m u * v + parityAut R u * contract R m v) * q.1 +
              parityAut R (u * v) * q.2) := by
      intro q
      calc cartanHom R m (u * v) q
          = cartanHom R m u (cartanHom R m v q) := by simp [map_mul, Module.End.mul_apply]
        _ = cartanHom R m u (v * q.1, contract R m v * q.1 + parityAut R v * q.2) := by rw [hv]
        _ = (u * (v * q.1),
              contract R m u * (v * q.1) +
                parityAut R u * (contract R m v * q.1 + parityAut R v * q.2)) := by rw [hu]
        _ = ((u * v) * q.1,
              (contract R m u * v + parityAut R u * contract R m v) * q.1 +
                parityAut R (u * v) * q.2) := by
            simp [map_mul, mul_add, add_mul, mul_assoc, add_assoc]
    have hD : contract R m (u * v) = contract R m u * v + parityAut R u * contract R m v := by
      simpa [contract] using congrArg Prod.snd (hmul (1, 0))
    rw [hD]
    exact hmul p
  | add u v hu hv =>
    simp only [map_add, LinearMap.add_apply, hu, hv, Prod.mk_add_mk, add_mul]
    refine Prod.ext rfl ?_
    abel

private lemma contract_mul (R : Type*) [CommRing R] {n : ℕ} (m : Fin n) (u v : ExtAlg R n) :
    contract R m (u * v) = contract R m u * v + parityAut R u * contract R m v := by
  have h1 : cartanHom R m (u * v) (1, 0) = cartanHom R m u (cartanHom R m v (1, 0)) := by
    simp [map_mul, Module.End.mul_apply]
  have h2 := congrArg Prod.snd h1
  rw [cartanHom_apply, cartanHom_apply, cartanHom_apply] at h2
  simpa [contract] using h2

private lemma contract_parityAut (R : Type*) [CommRing R] {n : ℕ} (m : Fin n) (w : ExtAlg R n) :
    contract R m (parityAut R w) = -parityAut R (contract R m w) := by
  induction w using ExteriorAlgebra.induction with
  | algebraMap r => simp [contract_algebraMap]
  | ι x => simp [parityAut_ι, map_neg, contract_ι]
  | mul u v hu hv =>
    simp only [map_mul, contract_mul, hu, hv, parityAut_invol, map_add, neg_add, neg_mul, mul_neg]
  | add u v hu hv =>
    simp only [map_add, hu, hv]
    abel

private lemma contract_anticomm (R : Type*) [CommRing R] {n : ℕ} (m₁ m₂ : Fin n)
    (w : ExtAlg R n) :
    contract R m₁ (contract R m₂ w) = -contract R m₂ (contract R m₁ w) := by
  induction w using ExteriorAlgebra.induction with
  | algebraMap r => simp [contract_algebraMap]
  | ι x => simp [contract_ι, contract_algebraMap]
  | mul u v hu hv =>
    simp only [contract_mul, map_add, contract_parityAut, hu, hv, parityAut_invol]
    simp only [neg_add, neg_mul, mul_neg]
    abel
  | add u v hu hv =>
    simp only [map_add, hu, hv]
    abel

private lemma contract_sq (R : Type*) [CommRing R] {n : ℕ} (m : Fin n) (w : ExtAlg R n) :
    contract R m (contract R m w) = 0 := by
  induction w using ExteriorAlgebra.induction with
  | algebraMap r => simp [contract_algebraMap]
  | ι x => simp [contract_ι, contract_algebraMap]
  | mul u v hu hv =>
    simp only [contract_mul, map_add, contract_parityAut, hu, hv, parityAut_invol,
      zero_mul, mul_zero, neg_mul, add_zero, zero_add, add_neg_cancel]
  | add u v hu hv => simp [map_add, hu, hv]

end Cartan

section Wedge

private noncomputable def eVec (R : Type*) [CommRing R] {n : ℕ} (a : Fin n) : ExtAlg R n :=
  ExteriorAlgebra.ι R (Pi.single a (1 : R))

private lemma eVec_sq (R : Type*) [CommRing R] {n : ℕ} (a : Fin n) :
    eVec R a * eVec R a = 0 :=
  ExteriorAlgebra.ι_sq_zero _

private lemma eVec_anticomm (R : Type*) [CommRing R] {n : ℕ} (a b : Fin n) :
    eVec R a * eVec R b = -(eVec R b * eVec R a) := by
  have h : (eVec R a + eVec R b) * (eVec R a + eVec R b) = 0 := by
    rw [eVec, eVec, ← map_add]
    exact ExteriorAlgebra.ι_sq_zero
      ((Pi.single a (1 : R) : Fin n → R) + (Pi.single b (1 : R) : Fin n → R))
  rw [add_mul, mul_add, mul_add, eVec_sq, eVec_sq, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma contract_eVec (R : Type*) [CommRing R] {n : ℕ} (m a : Fin n) :
    contract R m (eVec R a) = if m = a then 1 else 0 := by
  rw [eVec, contract_ι]
  by_cases h : m = a
  · subst h; simp
  · simp [h]

private lemma parityAut_eVec (R : Type*) [CommRing R] {n : ℕ} (a : Fin n) :
    parityAut R (eVec R a) = -eVec R a :=
  parityAut_ι R _

private noncomputable def wedgeList (R : Type*) [CommRing R] {n : ℕ} (l : List (Fin n)) :
    ExtAlg R n :=
  (l.map (eVec R)).prod

private noncomputable def contractList (R : Type*) [CommRing R] {n : ℕ} (l : List (Fin n))
    (w : ExtAlg R n) : ExtAlg R n :=
  l.foldr (fun m x => contract R m x) w

@[simp]
private lemma wedgeList_nil (R : Type*) [CommRing R] {n : ℕ} :
    wedgeList R ([] : List (Fin n)) = 1 := rfl

@[simp]
private lemma wedgeList_cons (R : Type*) [CommRing R] {n : ℕ} (a : Fin n) (t : List (Fin n)) :
    wedgeList R (a :: t) = eVec R a * wedgeList R t := rfl

private lemma wedgeList_append (R : Type*) [CommRing R] {n : ℕ} (l₁ l₂ : List (Fin n)) :
    wedgeList R (l₁ ++ l₂) = wedgeList R l₁ * wedgeList R l₂ := by
  simp [wedgeList]

private lemma parityAut_wedgeList (R : Type*) [CommRing R] {n : ℕ} (l : List (Fin n)) :
    parityAut R (wedgeList R l) = (-1 : R) ^ l.length • wedgeList R l := by
  induction l with
  | nil => simp [wedgeList]
  | cons a t ih =>
    simp only [wedgeList_cons, map_mul, parityAut_eVec, ih, List.length_cons, pow_succ]
    rw [neg_mul, mul_smul_comm, ← neg_smul, mul_neg_one]

private lemma eVec_mul_wedgeList_mem (R : Type*) [CommRing R] {n : ℕ} {a : Fin n}
    {l : List (Fin n)} (ha : a ∈ l) :
    eVec R a * wedgeList R l = 0 := by
  induction l with
  | nil => cases ha
  | cons b t ih =>
    rw [wedgeList_cons]
    rcases List.mem_cons.mp ha with rfl | ht
    · rw [← mul_assoc, eVec_sq, zero_mul]
    · rw [← mul_assoc, eVec_anticomm, neg_mul, mul_assoc, ih ht, mul_zero, neg_zero]

private lemma eVec_mul_wedgeList_comm (R : Type*) [CommRing R] {n : ℕ} (a : Fin n)
    (l : List (Fin n)) :
    eVec R a * wedgeList R l = (-1 : R) ^ l.length • (wedgeList R l * eVec R a) := by
  induction l with
  | nil => simp
  | cons b t ih =>
    simp only [wedgeList_cons, List.length_cons, pow_succ]
    calc eVec R a * (eVec R b * wedgeList R t)
        = (eVec R a * eVec R b) * wedgeList R t := (mul_assoc _ _ _).symm
      _ = -(eVec R b * eVec R a) * wedgeList R t := by rw [eVec_anticomm]
      _ = -(eVec R b * (eVec R a * wedgeList R t)) := by rw [neg_mul, mul_assoc]
      _ = -(eVec R b * ((-1 : R) ^ t.length • (wedgeList R t * eVec R a))) := by rw [ih]
      _ = ((-1 : R) ^ t.length * (-1 : R)) • (eVec R b * wedgeList R t * eVec R a) := by
          rw [mul_smul_comm, ← neg_smul, mul_neg_one, mul_assoc]

private lemma pairwise_lt_of_le_nodup {α : Type*} [LinearOrder α] {l : List α}
    (hle : l.Pairwise (· ≤ ·)) (hnodup : l.Nodup) : l.Pairwise (· < ·) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hle ⊢
    rw [List.nodup_cons] at hnodup
    exact ⟨fun b hb => lt_of_le_of_ne (hle.1 b hb) (fun h => hnodup.1 (h ▸ hb)),
      ih hle.2 hnodup.2⟩

private lemma eq_of_pairwise_lt {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b t₂ =>
      exfalso
      have hb : b ∈ ([] : List α) := (hmem b).mpr (by simp)
      simp at hb
  | cons a t₁ ih =>
    cases l₂ with
    | nil =>
      exfalso
      have ha : a ∈ ([] : List α) := (hmem a).mp (by simp)
      simp at ha
    | cons b t₂ =>
      rw [List.pairwise_cons] at h₁ h₂
      have ha_mem : a ∈ b :: t₂ := (hmem a).mp (by simp)
      have hb_mem : b ∈ a :: t₁ := (hmem b).mpr (by simp)
      have hab : a = b := by
        rcases List.mem_cons.mp ha_mem with rfl | hat₂
        · rfl
        · rcases List.mem_cons.mp hb_mem with rfl | hbt₁
          · rfl
          · exact absurd (lt_trans (h₁.1 b hbt₁) (h₂.1 a hat₂)) (lt_irrefl a)
      subst hab
      congr 1
      refine ih h₁.2 h₂.2 (fun x => ?_)
      constructor <;> intro hx
      · have hne : a ≠ x := ne_of_lt (h₁.1 x hx)
        exact (List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx))).resolve_left hne.symm
      · have hne : a ≠ x := ne_of_lt (h₂.1 x hx)
        exact (List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx))).resolve_left hne.symm

private lemma finset_sort_pairwise_lt {α : Type*} [LinearOrder α] (S : Finset α) :
    (S.sort (· ≤ ·)).Pairwise (· < ·) :=
  pairwise_lt_of_le_nodup (S.pairwise_sort (· ≤ ·)) (S.sort_nodup (· ≤ ·))

private lemma sort_eq_append {α : Type*} [LinearOrder α] {A B : Finset α}
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    (A ∪ B).sort (· ≤ ·) = A.sort (· ≤ ·) ++ B.sort (· ≤ ·) := by
  refine eq_of_pairwise_lt (finset_sort_pairwise_lt _) ?_ ?_
  · rw [List.pairwise_append]
    refine ⟨finset_sort_pairwise_lt A, finset_sort_pairwise_lt B, fun a ha b hb => ?_⟩
    simp only [Finset.mem_sort] at ha hb
    exact hAB a ha b hb
  · intro x
    simp [Finset.mem_sort, Finset.mem_union]

private lemma sort_split_lt_gt_not_mem {α : Type*} [LinearOrder α] (S : Finset α) {m : α}
    (hm : m ∉ S) :
    S.sort (· ≤ ·) = (S.filter (· < m)).sort (· ≤ ·) ++ (S.filter (m < ·)).sort (· ≤ ·) := by
  have hS : S = S.filter (· < m) ∪ S.filter (m < ·) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      rcases lt_trichotomy x m with h | rfl | h
      · exact Or.inl ⟨hx, h⟩
      · exact False.elim (hm hx)
      · exact Or.inr ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  conv_lhs => rw [hS]
  exact sort_eq_append fun a ha b hb =>
    lt_trans (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

private lemma sort_insert_of_not_mem {α : Type*} [LinearOrder α] (S : Finset α) {m : α}
    (hm : m ∉ S) :
    (insert m S).sort (· ≤ ·) =
      (S.filter (· < m)).sort (· ≤ ·) ++ m :: (S.filter (m < ·)).sort (· ≤ ·) := by
  refine eq_of_pairwise_lt (finset_sort_pairwise_lt _) ?_ ?_
  · rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨finset_sort_pairwise_lt _, ⟨fun b hb => ?_, finset_sort_pairwise_lt _⟩, fun a ha b hb => ?_⟩
    · simp only [Finset.mem_sort, Finset.mem_filter] at hb; exact hb.2
    · simp only [Finset.mem_sort, Finset.mem_filter] at ha
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ha.2
      · simp only [Finset.mem_sort, Finset.mem_filter] at hb'
        exact lt_trans ha.2 hb'.2
  · intro x
    simp only [Finset.mem_sort, Finset.mem_insert, List.mem_append, List.mem_cons, Finset.mem_filter]
    constructor
    · rintro (rfl | hx)
      · exact Or.inr (Or.inl rfl)
      · rcases lt_trichotomy x m with h | rfl | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hx, h⟩)
    · rintro (⟨hx, _⟩ | rfl | ⟨hx, _⟩)
      · exact Or.inr hx
      · exact Or.inl rfl
      · exact Or.inr hx

private noncomputable def wedgeFinset (R : Type*) [CommRing R] {n : ℕ} (S : Finset (Fin n)) :
    ExtAlg R n :=
  wedgeList R (S.sort (· ≤ ·))

private lemma eVec_mul_wedgeFinset_of_mem (R : Type*) [CommRing R] {n : ℕ} {j : Fin n}
    {S : Finset (Fin n)} (hj : j ∈ S) :
    eVec R j * wedgeFinset R S = 0 :=
  eVec_mul_wedgeList_mem R ((Finset.mem_sort _).mpr hj)

private lemma eVec_mul_wedgeFinset_of_not_mem (R : Type*) [CommRing R] {n : ℕ} {j : Fin n}
    {S : Finset (Fin n)} (hj : j ∉ S) :
    eVec R j * wedgeFinset R S =
      (-1 : R) ^ (S.filter (· < j)).card • wedgeFinset R (insert j S) := by
  rw [wedgeFinset, sort_split_lt_gt_not_mem S hj, wedgeList_append,
    wedgeFinset, sort_insert_of_not_mem S hj, wedgeList_append, wedgeList_cons]
  rw [← mul_assoc, eVec_mul_wedgeList_comm, Finset.length_sort, smul_mul_assoc, mul_assoc]

private lemma contract_wedgeList_of_not_mem (R : Type*) [CommRing R] {n : ℕ} {m : Fin n}
    {l : List (Fin n)} (hm : m ∉ l) :
    contract R m (wedgeList R l) = 0 := by
  induction l with
  | nil => simpa [wedgeList] using contract_algebraMap R m 1
  | cons a t ih =>
    rw [wedgeList_cons, contract_mul]
    have hne : m ≠ a := fun h => hm (h ▸ List.mem_cons.mpr (Or.inl rfl))
    have hmt : m ∉ t := fun h => hm (List.mem_cons_of_mem a h)
    simp [contract_eVec, hne, ih hmt]

private lemma contract_wedgeFinset_of_not_mem (R : Type*) [CommRing R] {n : ℕ} {m : Fin n}
    {S : Finset (Fin n)} (hm : m ∉ S) :
    contract R m (wedgeFinset R S) = 0 :=
  contract_wedgeList_of_not_mem R (by simpa [Finset.mem_sort] using hm)

private lemma contract_wedgeFinset_of_mem (R : Type*) [CommRing R] {n : ℕ} {m : Fin n}
    {S : Finset (Fin n)} (hm : m ∈ S) :
    contract R m (wedgeFinset R S) =
      (-1 : R) ^ (S.filter (· < m)).card • wedgeFinset R (S.erase m) := by
  have hm' : m ∉ S.erase m := Finset.notMem_erase m S
  have hS : insert m (S.erase m) = S := Finset.insert_erase hm
  have hL : (S.erase m).filter (· < m) = S.filter (· < m) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hx⟩, hlt⟩ => ⟨hx, hlt⟩, fun ⟨hx, hlt⟩ => ⟨⟨ne_of_lt hlt, hx⟩, hlt⟩⟩
  have hU : (S.erase m).filter (m < ·) = S.filter (m < ·) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hx⟩, hlt⟩ => ⟨hx, hlt⟩, fun ⟨hx, hlt⟩ => ⟨⟨ne_of_gt hlt, hx⟩, hlt⟩⟩
  have h1 : S.sort (· ≤ ·) =
      (S.filter (· < m)).sort (· ≤ ·) ++ m :: (S.filter (m < ·)).sort (· ≤ ·) := by
    conv_lhs => rw [← hS]
    rw [sort_insert_of_not_mem _ hm', hL, hU]
  have h2 : (S.erase m).sort (· ≤ ·) =
      (S.filter (· < m)).sort (· ≤ ·) ++ (S.filter (m < ·)).sort (· ≤ ·) := by
    rw [sort_split_lt_gt_not_mem _ hm', hL, hU]
  rw [wedgeFinset, h1, wedgeList_append, wedgeList_cons, contract_mul]
  have hmL : m ∉ (S.filter (· < m)).sort (· ≤ ·) := by simp [Finset.mem_sort]
  have hmU : m ∉ (S.filter (m < ·)).sort (· ≤ ·) := by simp [Finset.mem_sort]
  rw [contract_wedgeList_of_not_mem R hmL, zero_mul, zero_add, parityAut_wedgeList,
    Finset.length_sort, contract_mul, contract_eVec, if_pos rfl, one_mul,
    contract_wedgeList_of_not_mem R hmU, mul_zero, add_zero, smul_mul_assoc,
    wedgeFinset, h2, wedgeList_append]

end Wedge

section ContractList

@[simp]
private lemma contractList_nil (R : Type*) [CommRing R] {n : ℕ} (w : ExtAlg R n) :
    contractList R [] w = w := rfl

@[simp]
private lemma contractList_cons (R : Type*) [CommRing R] {n : ℕ} (m : Fin n) (t : List (Fin n))
    (w : ExtAlg R n) :
    contractList R (m :: t) w = contract R m (contractList R t w) := rfl

private lemma contractList_add (R : Type*) [CommRing R] {n : ℕ} (l : List (Fin n))
    (u v : ExtAlg R n) :
    contractList R l (u + v) = contractList R l u + contractList R l v := by
  induction l with
  | nil => rfl
  | cons m t ih => simp [ih, map_add]

private lemma contractList_smul (R : Type*) [CommRing R] {n : ℕ} (l : List (Fin n)) (c : R)
    (w : ExtAlg R n) :
    contractList R l (c • w) = c • contractList R l w := by
  induction l with
  | nil => rfl
  | cons m t ih => simp [ih, map_smul]

private noncomputable def contractListLM (R : Type*) [CommRing R] {n : ℕ} (l : List (Fin n)) :
    ExtAlg R n →ₗ[R] ExtAlg R n where
  toFun := contractList R l
  map_add' := contractList_add R l
  map_smul' := contractList_smul R l

private lemma contractList_sum {ι : Type*} (R : Type*) [CommRing R] {n : ℕ} (l : List (Fin n))
    (s : Finset ι) (f : ι → ExtAlg R n) :
    contractList R l (∑ x ∈ s, f x) = ∑ x ∈ s, contractList R l (f x) :=
  map_sum (contractListLM R l) f s

private lemma contract_contractList_eq_zero (R : Type*) [CommRing R] {n : ℕ} (m : Fin n)
    {w : ExtAlg R n} (hw : contract R m w = 0) (l : List (Fin n)) :
    contract R m (contractList R l w) = 0 := by
  induction l with
  | nil => exact hw
  | cons a t ih =>
    rw [contractList_cons, contract_anticomm, ih, map_zero, neg_zero]

private lemma contractList_wedgeFinset_of_not_subset (R : Type*) [CommRing R] {n : ℕ}
    (l : List (Fin n)) (S : Finset (Fin n)) (hsub : ¬l.toFinset ⊆ S) :
    contractList R l (wedgeFinset R S) = 0 := by
  induction l with
  | nil => exact absurd (Finset.empty_subset S) hsub
  | cons a t ih =>
    rw [contractList_cons]
    by_cases ht : t.toFinset ⊆ S
    · have ha : a ∉ S := fun haS => hsub (by
        intro x hx
        simp only [List.toFinset_cons, Finset.mem_insert] at hx
        rcases hx with rfl | hxt
        · exact haS
        · exact ht hxt)
      exact contract_contractList_eq_zero R a (contract_wedgeFinset_of_not_mem R ha) t
    · rw [ih ht, map_zero]

private lemma contractList_wedgeFinset_of_subset (R : Type*) [CommRing R] {n : ℕ}
    {l : List (Fin n)} (hl : l.Pairwise (· < ·)) {S : Finset (Fin n)} (hsub : l.toFinset ⊆ S) :
    contractList R l (wedgeFinset R S) =
      (-1 : R) ^ (∑ a ∈ l.toFinset, (S.filter (· < a)).card) •
        wedgeFinset R (S \ l.toFinset) := by
  induction l with
  | nil => simp [wedgeFinset]
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    have ht_sub : t.toFinset ⊆ S := Finset.Subset.trans (by
      intro x hx; simp [hx]) hsub
    have ha_mem : a ∈ S := hsub (by simp)
    have ha_nmem_t : a ∉ t.toFinset := by
      intro h
      rw [List.mem_toFinset] at h
      exact lt_irrefl a (hl.1 a h)
    have ha_sdiff : a ∈ S \ t.toFinset := Finset.mem_sdiff.mpr ⟨ha_mem, ha_nmem_t⟩
    rw [contractList_cons, ih hl.2 ht_sub, map_smul, contract_wedgeFinset_of_mem R ha_sdiff]
    have hfilter : (S \ t.toFinset).filter (· < a) = S.filter (· < a) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_sdiff, List.mem_toFinset]
      refine ⟨fun ⟨⟨hxS, _⟩, hlt⟩ => ⟨hxS, hlt⟩, fun ⟨hxS, hlt⟩ => ⟨⟨hxS, ?_⟩, hlt⟩⟩
      intro hxt
      exact lt_asymm hlt (hl.1 x hxt)
    have hsdiff : (S \ t.toFinset).erase a = S \ (a :: t).toFinset := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert]
      tauto
    rw [hfilter, hsdiff, smul_smul, List.toFinset_cons, Finset.sum_insert ha_nmem_t, pow_add,
      mul_comm ((-1 : R) ^ _)]

private noncomputable def sumLt {n : ℕ} (I : Finset (Fin n)) : ℕ :=
  ∑ a ∈ I, (I.filter (· < a)).card

private lemma contractList_sort_wedgeFinset_insert (R : Type*) [CommRing R] {n : ℕ}
    {I : Finset (Fin n)} {j : Fin n} (hj : j ∉ I) :
    contractList R (I.sort (· ≤ ·)) (wedgeFinset R (insert j I)) =
      (-1 : R) ^ (sumLt I + (I.filter (· > j)).card) • eVec R j := by
  have hl : (I.sort (· ≤ ·)).Pairwise (· < ·) := finset_sort_pairwise_lt I
  have hto : (I.sort (· ≤ ·)).toFinset = I := by
    ext x; simp
  have hsub : (I.sort (· ≤ ·)).toFinset ⊆ insert j I := by
    rw [hto]; exact Finset.subset_insert j I
  rw [contractList_wedgeFinset_of_subset R hl hsub, hto]
  have hsdiff : insert j I \ I = {j} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hxI, hxnot⟩
      · rfl
      · exact False.elim (hxnot hxI)
    · rintro rfl
      exact ⟨Or.inl rfl, hj⟩
  have hwedge : wedgeFinset R ({j} : Finset (Fin n)) = eVec R j := by
    simp [wedgeFinset, Finset.sort_singleton]
  have hexp : (∑ a ∈ I, ((insert j I).filter (· < a)).card) =
      sumLt I + (I.filter (· > j)).card := by
    have hterm : ∀ a ∈ I, ((insert j I).filter (· < a)).card =
        (I.filter (· < a)).card + (if j < a then 1 else 0) := by
      intro a _
      by_cases hlt : j < a
      · have heq : (insert j I).filter (· < a) = insert j (I.filter (· < a)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨hx, hxa⟩ => hx.imp id fun hxI => ⟨hxI, hxa⟩,
            fun hx => hx.elim (by rintro rfl; exact ⟨Or.inl rfl, hlt⟩)
              fun ⟨hxI, hxa⟩ => ⟨Or.inr hxI, hxa⟩⟩
        have hjnot : j ∉ I.filter (· < a) := fun h => hj (Finset.mem_filter.mp h).1
        rw [heq, Finset.card_insert_of_notMem hjnot, if_pos hlt]
      · have heq : (insert j I).filter (· < a) = I.filter (· < a) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨hx, hxa⟩ => hx.elim (fun h => False.elim (hlt (h ▸ hxa)))
            fun hxI => ⟨hxI, hxa⟩, fun ⟨hxI, hxa⟩ => ⟨Or.inr hxI, hxa⟩⟩
        rw [heq, if_neg hlt, add_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, sumLt]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsdiff, hwedge, hexp]

end ContractList

section ExteriorPowerPlucker

open exteriorPower OMA.S_mo_506874

private lemma ofFinEmbEquiv_symm_list {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k)
    (f : Fin k ↪o Fin n) (hf : Set.powersetCard.ofFinEmbEquiv f = ⟨S, hS⟩) :
    List.ofFn (fun i => f i) = S.sort (· ≤ ·) := by
  refine eq_of_pairwise_lt ?_ (finset_sort_pairwise_lt S) ?_
  · rw [List.pairwise_ofFn]
    intro i j hij
    exact f.strictMono hij
  · intro x
    rw [Finset.mem_sort, List.mem_ofFn]
    have hmem : x ∈ (Set.powersetCard.ofFinEmbEquiv f).1 ↔ x ∈ S := by rw [hf]
    have hmem' : x ∈ (Set.powersetCard.ofFinEmbEquiv f).1 ↔ ∃ i, f i = x := by
      dsimp [Set.powersetCard.ofFinEmbEquiv]
      simp
    exact hmem'.symm.trans hmem

private lemma basis_exteriorPower_coe (R : Type*) [CommRing R] {n k : ℕ}
    (S : Finset (Fin n)) (hS : S.card = k) :
    (((Pi.basisFun R (Fin n)).exteriorPower k ⟨S, hS⟩ : ⋀[R]^k (Fin n → R)) :
      ExtAlg R n) = wedgeFinset R S := by
  have h1 : (((Pi.basisFun R (Fin n)).exteriorPower k ⟨S, hS⟩ : ⋀[R]^k (Fin n → R)) :
      ExtAlg R n) =
      (List.ofFn fun i =>
        ExteriorAlgebra.ι R
          (Pi.single ((Set.powersetCard.ofFinEmbEquiv.symm ⟨S, hS⟩) i) (1 : R))).prod := by
    simp [Module.Basis.exteriorPower, ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply]
  let f : Fin k ↪o Fin n := Set.powersetCard.ofFinEmbEquiv.symm ⟨S, hS⟩
  have hf : Set.powersetCard.ofFinEmbEquiv f = ⟨S, hS⟩ :=
    Equiv.apply_symm_apply _ _
  have hlist : List.ofFn (fun i => f i) = S.sort (· ≤ ·) :=
    ofFinEmbEquiv_symm_list S hS f hf
  rw [h1]
  change (List.ofFn (fun i => eVec R (f i))).prod = wedgeFinset R S
  rw [wedgeFinset, wedgeList, ← hlist]
  simp [List.map_ofFn, Function.comp_def]

private lemma exteriorPower_coe_sum (R : Type*) [CommRing R] {n k : ℕ}
    (w : ⋀[R]^k (Fin n → R)) :
    (w : ExtAlg R n) =
      ∑ S ∈ Finset.univ.powersetCard k, pluckerCoord n k w S • wedgeFinset R S := by
  have h := congrArg (fun x : ⋀[R]^k (Fin n → R) => (x : ExtAlg R n))
    (((Pi.basisFun R (Fin n)).exteriorPower k).sum_repr w)
  rw [Submodule.coe_sum] at h
  rw [← h]
  refine Finset.sum_bij (fun s _ => s.1) ?_ ?_ ?_ ?_
  · intro s _
    have hs : s.1.card = k := by simp
    exact Finset.mem_powersetCard_univ.mpr hs
  · intro s₁ _ s₂ _ h12
    exact Subtype.ext h12
  · intro S hS
    have hcard : S.card = k := Finset.mem_powersetCard_univ.mp hS
    exact ⟨⟨S, hcard⟩, Finset.mem_univ _, rfl⟩
  · intro s _
    have hs : s.1.card = k := by simp
    rw [Submodule.coe_smul_of_tower, pluckerCoord, dif_pos hs, basis_exteriorPower_coe R s.1 hs]

private lemma parityAut_exteriorPower (R : Type*) [CommRing R] {n k : ℕ}
    (w : ⋀[R]^k (Fin n → R)) :
    parityAut R (w : ExtAlg R n) = (-1 : R) ^ k • (w : ExtAlg R n) := by
  rw [exteriorPower_coe_sum R w, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hcard : S.card = k := Finset.mem_powersetCard_univ.mp hS
  rw [map_smul, wedgeFinset, parityAut_wedgeList, Finset.length_sort, hcard, smul_comm]

private lemma contractList_exteriorPower_gt (R : Type*) [CommRing R] {n k : ℕ}
    (w : ⋀[R]^k (Fin n → R)) {l : List (Fin n)} (hl : l.Nodup) (hlen : k < l.length) :
    contractList R l (w : ExtAlg R n) = 0 := by
  rw [exteriorPower_coe_sum R w, contractList_sum]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hcard : S.card = k := Finset.mem_powersetCard_univ.mp hS
  have hnot : ¬l.toFinset ⊆ S := by
    intro hsub
    have hle := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hl, hcard] at hle
    omega
  rw [contractList_smul, contractList_wedgeFinset_of_not_subset R l S hnot, smul_zero]

private lemma nodup_of_pairwise_lt {α : Type*} [LinearOrder α] {l : List α}
    (hl : l.Pairwise (· < ·)) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    exact List.nodup_cons.mpr ⟨fun h => lt_irrefl a (hl.1 a h), ih hl.2⟩

private lemma contractList_exteriorPower_eq (R : Type*) [CommRing R] {n k : ℕ}
    (w : ⋀[R]^k (Fin n → R)) {l : List (Fin n)} (hl : l.Pairwise (· < ·)) (hlen : l.length = k) :
    ∃ r : R, contractList R l (w : ExtAlg R n) = algebraMap R (ExtAlg R n) r := by
  rw [exteriorPower_coe_sum R w, contractList_sum]
  have hterm : ∀ S ∈ Finset.univ.powersetCard k,
      ∃ r : R, contractList R l (pluckerCoord n k w S • wedgeFinset R S) =
        algebraMap R (ExtAlg R n) r := by
    intro S hS
    have hcard : S.card = k := Finset.mem_powersetCard_univ.mp hS
    by_cases hsub : l.toFinset ⊆ S
    · have hl_nodup : l.Nodup := nodup_of_pairwise_lt hl
      have hcard_eq : l.toFinset.card = S.card := by
        rw [List.toFinset_card_of_nodup hl_nodup, hlen, hcard]
      have hEq : l.toFinset = S := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
      have hsdiff : S \ l.toFinset = ∅ := by rw [hEq, Finset.sdiff_self]
      rw [contractList_smul, contractList_wedgeFinset_of_subset R hl hsub, hsdiff]
      have hw0 : wedgeFinset R (∅ : Finset (Fin n)) = 1 := by simp [wedgeFinset]
      rw [hw0, smul_smul, Algebra.smul_def, mul_one]
      exact ⟨_, rfl⟩
    · rw [contractList_smul, contractList_wedgeFinset_of_not_subset R l S hsub, smul_zero]
      exact ⟨0, by simp⟩
  choose f hf using hterm
  refine ⟨∑ S ∈ (Finset.univ.powersetCard k).attach, f S.1 S.2, ?_⟩
  rw [map_sum, ← Finset.sum_attach (Finset.univ.powersetCard k)
    (fun S => contractList R l (pluckerCoord n k w S • wedgeFinset R S))]
  refine Finset.sum_congr rfl fun S _ => hf S.1 S.2

private lemma eVec_mul_exteriorPower_comm (R : Type*) [CommRing R] {n i : ℕ} (a : Fin n)
    (u : ⋀[R]^i (Fin n → R)) :
    eVec R a * (u : ExtAlg R n) = (-1 : R) ^ i • ((u : ExtAlg R n) * eVec R a) := by
  rw [exteriorPower_coe_sum R u, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hcard : S.card = i := Finset.mem_powersetCard_univ.mp hS
  rw [mul_smul_comm, smul_mul_assoc, wedgeFinset, eVec_mul_wedgeList_comm, Finset.length_sort,
    hcard, smul_comm]

private lemma contractList_sort_exteriorPower_eq (R : Type*) [CommRing R] {n k : ℕ}
    (w : ⋀[R]^k (Fin n → R)) {I : Finset (Fin n)} (hI : I.card + 1 = k) :
    contractList R (I.sort (· ≤ ·)) (w : ExtAlg R n) =
      (-1 : R) ^ sumLt I •
        ∑ j ∈ Finset.univ \ I,
          ((-1 : R) ^ (I.filter (· > j)).card * pluckerCoord n k w (insert j I)) • eVec R j := by
  rw [exteriorPower_coe_sum R w, contractList_sum, Finset.smul_sum]
  have hsplit : ∀ S ∈ Finset.univ.powersetCard k,
      contractList R (I.sort (· ≤ ·)) (pluckerCoord n k w S • wedgeFinset R S) =
        if I ⊆ S then
          contractList R (I.sort (· ≤ ·)) (pluckerCoord n k w S • wedgeFinset R S)
        else 0 := by
    intro S _
    split_ifs with hsub
    · rfl
    · have hto : (I.sort (· ≤ ·)).toFinset = I := by ext x; simp
      rw [contractList_smul, contractList_wedgeFinset_of_not_subset R _ S (by rwa [hto]),
        smul_zero]
  rw [Finset.sum_congr rfl hsplit, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun j _ => insert j I) ?_ ?_ ?_ ?_
  · intro j hj
    have hjI : j ∉ I := (Finset.mem_sdiff.mp hj).2
    rw [Finset.mem_filter, Finset.mem_powersetCard_univ]
    exact ⟨by rw [Finset.card_insert_of_notMem hjI, hI], Finset.subset_insert j I⟩
  · intro j₁ hj₁ j₂ hj₂ h12
    have hj₁I : j₁ ∉ I := (Finset.mem_sdiff.mp hj₁).2
    have hmem : j₁ ∈ insert j₂ I := h12 ▸ Finset.mem_insert_self j₁ I
    exact (Finset.mem_insert.mp hmem).resolve_right hj₁I
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard_univ] at hS
    have hcard : (S \ I).card = 1 := by
      rw [Finset.card_sdiff_of_subset hS.2, hS.1]
      omega
    rcases Finset.card_eq_one.mp hcard with ⟨j, hj_eq⟩
    have hjSdiff : j ∈ S \ I := hj_eq ▸ Finset.mem_singleton_self j
    have hjS : j ∈ S := (Finset.mem_sdiff.mp hjSdiff).1
    have hjI : j ∉ I := (Finset.mem_sdiff.mp hjSdiff).2
    refine ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjI⟩, ?_⟩
    ext x
    simp only [Finset.mem_insert]
    constructor
    · rintro (rfl | hxI)
      · exact hjS
      · exact hS.2 hxI
    · intro hxS
      by_cases hxI : x ∈ I
      · exact Or.inr hxI
      · have hxs : x ∈ S \ I := Finset.mem_sdiff.mpr ⟨hxS, hxI⟩
        rw [hj_eq, Finset.mem_singleton] at hxs
        exact Or.inl hxs
  · intro j hj
    have hjI : j ∉ I := (Finset.mem_sdiff.mp hj).2
    rw [contractList_smul, contractList_sort_wedgeFinset_insert R hjI, smul_smul, smul_smul,
      pow_add]
    congr 1
    ring

private lemma contractList_sort_mul_self (R : Type*) [CommRing R] {n k : ℕ}
    (w : ⋀[R]^k (Fin n → R)) {I : Finset (Fin n)} (hI : I.card + 1 = k) :
    contractList R (I.sort (· ≤ ·)) (w : ExtAlg R n) * (w : ExtAlg R n) =
      (-1 : R) ^ sumLt I •
        ∑ J ∈ Finset.univ.powersetCard (k + 1),
          (∑ j ∈ J \ I,
            (-1 : R) ^ ((I.filter (· > j)).card + (J.filter (· < j)).card) *
              pluckerCoord n k w (insert j I) * pluckerCoord n k w (J.erase j)) •
            wedgeFinset R J := by
  rw [contractList_sort_exteriorPower_eq R w hI, smul_mul_assoc]
  congr 1
  conv_lhs => rhs; rw [exteriorPower_coe_sum R w]
  rw [Finset.sum_mul]
  have hrow : ∀ j ∈ Finset.univ \ I,
      (((-1 : R) ^ (I.filter (· > j)).card * pluckerCoord n k w (insert j I)) • eVec R j) *
        (∑ T ∈ Finset.univ.powersetCard k, pluckerCoord n k w T • wedgeFinset R T) =
      ∑ T ∈ Finset.univ.powersetCard k, ∑ J ∈ Finset.univ.powersetCard (k + 1),
        if hjT : j ∈ T then (0 : ExtAlg R n) else
          if insert j T = J then
            ((-1 : R) ^ ((I.filter (· > j)).card + (T.filter (· < j)).card) *
              pluckerCoord n k w (insert j I) * pluckerCoord n k w T) • wedgeFinset R J
          else 0 := by
    intro j _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTcard : T.card = k := Finset.mem_powersetCard_univ.mp hT
    rw [smul_mul_assoc, mul_smul_comm]
    by_cases hjT : j ∈ T
    · rw [eVec_mul_wedgeFinset_of_mem R hjT, smul_zero, smul_zero]
      symm
      exact Finset.sum_eq_zero fun J _ => dif_pos hjT
    · rw [eVec_mul_wedgeFinset_of_not_mem R hjT, smul_smul, smul_smul]
      have hins : insert j T ∈ Finset.univ.powersetCard (k + 1) := by
        rw [Finset.mem_powersetCard_univ, Finset.card_insert_of_notMem hjT, hTcard]
      have hrhs : (∑ J ∈ Finset.univ.powersetCard (k + 1),
          if hjT' : j ∈ T then (0 : ExtAlg R n) else
            if insert j T = J then
              ((-1 : R) ^ ((I.filter (· > j)).card + (T.filter (· < j)).card) *
                pluckerCoord n k w (insert j I) * pluckerCoord n k w T) • wedgeFinset R J
            else 0) =
          ((-1 : R) ^ ((I.filter (· > j)).card + (T.filter (· < j)).card) *
            pluckerCoord n k w (insert j I) * pluckerCoord n k w T) •
            wedgeFinset R (insert j T) := by
        rw [Finset.sum_congr rfl (fun J _ => dif_neg hjT)]
        refine (Finset.sum_eq_single (insert j T)
          (fun J _ hJ => if_neg (Ne.symm hJ)) (fun h => absurd hins h)).trans ?_
        rw [if_pos rfl]
      rw [hrhs]
      congr 1
      rw [pow_add]
      ring
  rw [Finset.sum_congr rfl hrow]
  rw [Finset.sum_congr rfl (fun j _ => Finset.sum_comm), Finset.sum_comm]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hJcard : J.card = k + 1 := Finset.mem_powersetCard_univ.mp hJ
  have hinner : ∀ j ∈ Finset.univ \ I,
      (∑ T ∈ Finset.univ.powersetCard k,
        if hjT : j ∈ T then (0 : ExtAlg R n) else
          if insert j T = J then
            ((-1 : R) ^ ((I.filter (· > j)).card + (T.filter (· < j)).card) *
              pluckerCoord n k w (insert j I) * pluckerCoord n k w T) • wedgeFinset R J
          else 0) =
      if j ∈ J then
        ((-1 : R) ^ ((I.filter (· > j)).card + (J.filter (· < j)).card) *
          pluckerCoord n k w (insert j I) * pluckerCoord n k w (J.erase j)) • wedgeFinset R J
      else 0 := by
    intro j _
    by_cases hjJ : j ∈ J
    · rw [if_pos hjJ]
      have herase : J.erase j ∈ Finset.univ.powersetCard k := by
        rw [Finset.mem_powersetCard_univ, Finset.card_erase_of_mem hjJ, hJcard]
        omega
      refine (Finset.sum_eq_single (J.erase j) ?_ (fun h => absurd herase h)).trans ?_
      · intro T _ hTne
        by_cases hjT : j ∈ T
        · exact dif_pos hjT
        · rw [dif_neg hjT]
          split_ifs with heq
          · exfalso
            apply hTne
            rw [← heq, Finset.erase_insert hjT]
          · rfl
      · have hjnot : j ∉ J.erase j := Finset.notMem_erase j J
        rw [dif_neg hjnot, if_pos (Finset.insert_erase hjJ)]
        have hflt : (J.erase j).filter (· < j) = J.filter (· < j) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hx⟩, hlt⟩ => ⟨hx, hlt⟩, fun ⟨hx, hlt⟩ => ⟨⟨ne_of_lt hlt, hx⟩, hlt⟩⟩
        rw [hflt]
    · rw [if_neg hjJ]
      refine Finset.sum_eq_zero fun T _ => ?_
      by_cases hjT : j ∈ T
      · exact dif_pos hjT
      · rw [dif_neg hjT]
        split_ifs with heq
        · exfalso
          exact hjJ (heq ▸ Finset.mem_insert_self j T)
        · rfl
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_smul]
  congr 1
  have hf : (Finset.univ \ I).filter (· ∈ J) = J \ I := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  rw [hf]

private lemma satisfiesGP_iff_contractList (R : Type*) [CommRing R] {n k : ℕ}
    (w : ⋀[R]^k (Fin n → R)) :
    SatisfiesGrassmannPlucker w ↔
      ∀ I : Finset (Fin n), I.card + 1 = k →
        contractList R (I.sort (· ≤ ·)) (w : ExtAlg R n) * (w : ExtAlg R n) = 0 := by
  constructor
  · intro hw I hI
    rw [contractList_sort_mul_self R w hI]
    have hsum : (∑ J ∈ Finset.univ.powersetCard (k + 1),
        (∑ j ∈ J \ I,
          (-1 : R) ^ ((I.filter (· > j)).card + (J.filter (· < j)).card) *
            pluckerCoord n k w (insert j I) * pluckerCoord n k w (J.erase j)) •
          wedgeFinset R J) = 0 := by
      refine Finset.sum_eq_zero fun J hJ => ?_
      have hJcard : J.card = k + 1 := Finset.mem_powersetCard_univ.mp hJ
      rw [hw I J hI hJcard, zero_smul]
    rw [hsum, smul_zero]
  · intro hw I J hI hJ
    have hzero := hw I hI
    rw [contractList_sort_mul_self R w hI] at hzero
    let b' := (Pi.basisFun R (Fin n)).exteriorPower (k + 1)
    let coeff : Finset (Fin n) → R := fun J' =>
      ∑ j ∈ J' \ I,
        (-1 : R) ^ ((I.filter (· > j)).card + (J'.filter (· < j)).card) *
          pluckerCoord n k w (insert j I) * pluckerCoord n k w (J'.erase j)
    let elem : ⋀[R]^(k + 1) (Fin n → R) :=
      (-1 : R) ^ sumLt I • ∑ s, coeff s.1 • b' s
    have hcoe : (elem : ExtAlg R n) = 0 := by
      rw [← hzero]
      simp only [elem, Submodule.coe_smul_of_tower, Submodule.coe_sum]
      congr 1
      refine Finset.sum_bij (fun s _ => s.1) ?_ ?_ ?_ ?_
      · intro s _
        have hs : s.1.card = k + 1 := by simp
        exact Finset.mem_powersetCard_univ.mpr hs
      · intro s₁ _ s₂ _ h12
        exact Subtype.ext h12
      · intro J' hJ'
        have hcard : J'.card = k + 1 := Finset.mem_powersetCard_univ.mp hJ'
        exact ⟨⟨J', hcard⟩, Finset.mem_univ _, rfl⟩
      · intro s _
        have hs : s.1.card = k + 1 := by simp
        rw [basis_exteriorPower_coe R s.1 hs]
    have helem : elem = 0 := Subtype.coe_injective hcoe
    have hsJ : ∃ s, b'.repr (b' s) s = 1 ∧ s.1 = J := by
      refine ⟨⟨J, hJ⟩, ?_, rfl⟩
      simp [b'.repr_self]
    rcases hsJ with ⟨sJ, _, hsJ_eq⟩
    have hrepr := congrArg (fun x => b'.repr x sJ) helem
    simp only [elem, map_smul, map_sum, Finsupp.coe_smul, Finsupp.coe_finsetSum,
      Pi.smul_apply, Finset.sum_apply, smul_eq_mul, b'.repr_self, Finsupp.single_apply,
      map_zero, Finsupp.coe_zero, Pi.zero_apply, mul_ite, mul_one, mul_zero] at hrepr
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), hsJ_eq] at hrepr
    have hcancel : (-1 : R) ^ sumLt I * (-1 : R) ^ sumLt I = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hres := congrArg ((-1 : R) ^ sumLt I * ·) hrepr
    rw [← mul_assoc, hcancel, one_mul, mul_zero] at hres
    exact hres

private lemma contractList_sort_mul_exteriorPower_comm (R : Type*) [CommRing R] {n i j : ℕ}
    (u : ⋀[R]^i (Fin n → R)) (v : ⋀[R]^j (Fin n → R))
    {l : List (Fin n)} (hl : l.Pairwise (· < ·)) (hlen : l.length + 1 = j) :
    contractList R l (v : ExtAlg R n) * (u : ExtAlg R n) =
      (-1 : R) ^ i • ((u : ExtAlg R n) * contractList R l (v : ExtAlg R n)) := by
  have hl_eq : l = l.toFinset.sort (· ≤ ·) :=
    eq_of_pairwise_lt hl (finset_sort_pairwise_lt l.toFinset) (fun x => by simp)
  have hl_nodup : l.Nodup := nodup_of_pairwise_lt hl
  have hcard : l.toFinset.card + 1 = j := by
    rw [List.toFinset_card_of_nodup hl_nodup, hlen]
  rw [hl_eq, contractList_sort_exteriorPower_eq R v hcard]
  rw [smul_mul_assoc, mul_smul_comm, smul_comm ((-1 : R) ^ i)]
  congr 1
  rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, eVec_mul_exteriorPower_comm R a u, smul_comm]

private lemma parityAut_contractList_eq (R : Type*) [CommRing R] {n : ℕ} {u : ExtAlg R n} {c : R}
    (hc : parityAut R u = c • u) (l : List (Fin n)) :
    parityAut R (contractList R l u) = ((-1 : R) ^ l.length * c) • contractList R l u := by
  induction l with
  | nil => simpa using hc
  | cons m t ih =>
    have h1 : contract R m (parityAut R (contractList R t u)) =
        -parityAut R (contract R m (contractList R t u)) :=
      contract_parityAut R m _
    rw [ih, map_smul] at h1
    calc parityAut R (contractList R (m :: t) u)
        = -(-parityAut R (contract R m (contractList R t u))) := by
            rw [contractList_cons, neg_neg]
      _ = -(((-1 : R) ^ t.length * c) • contract R m (contractList R t u)) := by rw [← h1]
      _ = ((-1 : R) ^ (m :: t).length * c) • contractList R (m :: t) u := by
          rw [contractList_cons, List.length_cons, pow_succ, ← neg_smul]
          congr 1
          ring

private noncomputable def SplitTerms (R : Type*) [CommRing R] {n : ℕ} (l : List (Fin n))
    (u v : ExtAlg R n) : Submodule R (ExtAlg R n) :=
  Submodule.span R
    { x | ∃ l₁ l₂ : List (Fin n), List.Sublist l₁ l ∧ List.Sublist l₂ l ∧
      l₁.length + l₂.length = l.length ∧
      x = contractList R l₁ u * contractList R l₂ v }

private lemma contractList_mul_mem_splitTerms (R : Type*) [CommRing R] {n : ℕ}
    {u : ExtAlg R n} {c : R} (hc : parityAut R u = c • u) (v : ExtAlg R n) (l : List (Fin n)) :
    contractList R l (u * v) ∈ SplitTerms R l u v := by
  induction l with
  | nil =>
    apply Submodule.subset_span
    exact ⟨[], [], List.Sublist.refl _, List.Sublist.refl _, rfl, rfl⟩
  | cons m t ih =>
    rw [contractList_cons]
    have hle : Submodule.map (contract R m) (SplitTerms R t u v) ≤ SplitTerms R (m :: t) u v := by
      rw [SplitTerms, Submodule.map_span_le]
      rintro x ⟨l₁, l₂, hl₁, hl₂, hlen, rfl⟩
      simp only [SplitTerms]
      rw [contract_mul, parityAut_contractList_eq R hc l₁, smul_mul_assoc]
      refine Submodule.add_mem _ (Submodule.subset_span ?_)
        (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
      · exact ⟨m :: l₁, l₂, hl₁.cons_cons m, hl₂.cons m,
          by rw [List.length_cons, List.length_cons]; omega, rfl⟩
      · exact ⟨l₁, m :: l₂, hl₁.cons m, hl₂.cons_cons m,
          by rw [List.length_cons, List.length_cons]; omega, rfl⟩
    exact hle (Submodule.mem_map_of_mem ih)

private noncomputable def leftAnn (R : Type*) [CommRing R] {n : ℕ} (z : ExtAlg R n) :
    Submodule R (ExtAlg R n) where
  carrier := { x | x * z = 0 }
  zero_mem' := by simp
  add_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [add_mul, ha, hb, add_zero]
  smul_mem' c {a} ha := by simp only [Set.mem_ofPred_eq] at ha ⊢; rw [smul_mul_assoc, ha, smul_zero]

end ExteriorPowerPlucker

end OMA.P_mo_506874

open exteriorPower OMA.S_mo_506874 OMA.P_mo_506874

theorem OMA.solution : type_of% @OMA.S_mo_506874.main := by
  intro R _ n i j u v hu hv
  rw [satisfiesGP_iff_contractList]
  intro I hI
  have hu' := (satisfiesGP_iff_contractList R u).mp hu
  have hv' := (satisfiesGP_iff_contractList R v).mp hv
  let l := I.sort (· ≤ ·)
  have hl_pair : l.Pairwise (· < ·) := finset_sort_pairwise_lt I
  have hlen : l.length + 1 = i + j := by
    simpa [l, Finset.length_sort] using hI
  have hmem : contractList R l ((join u v : ⋀[R]^(i + j) (Fin n → R)) : ExtAlg R n) ∈
      SplitTerms R l (u : ExtAlg R n) (v : ExtAlg R n) := by
    change contractList R l ((u : ExtAlg R n) * (v : ExtAlg R n)) ∈ _
    exact contractList_mul_mem_splitTerms R (parityAut_exteriorPower R u) (v : ExtAlg R n) l
  have hle : SplitTerms R l (u : ExtAlg R n) (v : ExtAlg R n) ≤
      leftAnn R ((join u v : ⋀[R]^(i + j) (Fin n → R)) : ExtAlg R n) := by
    rw [SplitTerms, Submodule.span_le]
    rintro x ⟨l₁, l₂, hl₁, hl₂, hsum, rfl⟩
    change (contractList R l₁ (u : ExtAlg R n) * contractList R l₂ (v : ExtAlg R n)) *
      ((u : ExtAlg R n) * (v : ExtAlg R n)) = 0
    have hl₁_pair : l₁.Pairwise (· < ·) := hl_pair.sublist hl₁
    have hl₂_pair : l₂.Pairwise (· < ·) := hl_pair.sublist hl₂
    have hl₁_nodup : l₁.Nodup := nodup_of_pairwise_lt hl₁_pair
    have hl₂_nodup : l₂.Nodup := nodup_of_pairwise_lt hl₂_pair
    by_cases hgt : i < l₁.length
    · rw [contractList_exteriorPower_gt R u hl₁_nodup hgt, zero_mul, zero_mul]
    · by_cases hlt : l₁.length + 1 < i
      · have hgt2 : j < l₂.length := by omega
        rw [contractList_exteriorPower_gt R v hl₂_nodup hgt2, mul_zero, zero_mul]
      · by_cases heq1 : l₁.length + 1 = i
        · have heq2 : l₂.length = j := by omega
          rcases contractList_exteriorPower_eq R v hl₂_pair heq2 with ⟨r, hr⟩
          rw [hr, mul_assoc]
          have hcomm : algebraMap R (ExtAlg R n) r * ((u : ExtAlg R n) * (v : ExtAlg R n)) =
              r • ((u : ExtAlg R n) * (v : ExtAlg R n)) := by
            rw [← Algebra.smul_def]
          rw [hcomm, mul_smul_comm, ← mul_assoc]
          have hl₁_sort : l₁ = l₁.toFinset.sort (· ≤ ·) :=
            eq_of_pairwise_lt hl₁_pair (finset_sort_pairwise_lt l₁.toFinset) (fun y => by simp)
          have hl₁_card : l₁.toFinset.card + 1 = i := by
            rw [List.toFinset_card_of_nodup hl₁_nodup, heq1]
          have hzero : contractList R l₁ (u : ExtAlg R n) * (u : ExtAlg R n) = 0 := by
            rw [hl₁_sort]
            exact hu' l₁.toFinset hl₁_card
          rw [hzero, zero_mul, smul_zero]
        · have heq1' : l₁.length = i := by omega
          have heq2 : l₂.length + 1 = j := by omega
          rcases contractList_exteriorPower_eq R u hl₁_pair heq1' with ⟨r, hr⟩
          rw [hr, ← Algebra.smul_def, smul_mul_assoc]
          rw [← mul_assoc (contractList R l₂ (v : ExtAlg R n)) (u : ExtAlg R n) (v : ExtAlg R n)]
          rw [contractList_sort_mul_exteriorPower_comm R u v hl₂_pair heq2, smul_mul_assoc,
            mul_assoc]
          have hl₂_sort : l₂ = l₂.toFinset.sort (· ≤ ·) :=
            eq_of_pairwise_lt hl₂_pair (finset_sort_pairwise_lt l₂.toFinset) (fun y => by simp)
          have hl₂_card : l₂.toFinset.card + 1 = j := by
            rw [List.toFinset_card_of_nodup hl₂_nodup, heq2]
          have hzero : contractList R l₂ (v : ExtAlg R n) * (v : ExtAlg R n) = 0 := by
            rw [hl₂_sort]
            exact hv' l₂.toFinset hl₂_card
          rw [hzero, mul_zero, smul_zero, smul_zero]
  exact hle hmem
