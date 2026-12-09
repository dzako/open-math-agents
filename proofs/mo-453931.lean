import OMAStatements.S_mo_453931
import Mathlib

/-!
Sorted real roots are continuous: the map sending an antitone root vector to the values of its
monic polynomial at the nodes `I * (j + 1)` is continuous, injective and proper (the value at `I`
bounds every real root), hence a closed embedding; the sorted roots of `p t` are its inverse
applied to the continuous family of values `(p t).eval (I * (j + 1))`.
-/

open Polynomial

namespace OMA.S_mo_453931.Pf

noncomputable def P {n : ℕ} (r : Fin n → ℝ) : ℂ[X] := ∏ i, (X - C (r i : ℂ))

noncomputable def node {n : ℕ} (j : Fin (n + 1)) : ℂ := Complex.I * (((j : ℕ) : ℂ) + 1)

noncomputable def Φ (n : ℕ) (r : {r : Fin n → ℝ // Antitone r}) : Fin (n + 1) → ℂ :=
  fun j => (P r.1).eval (node j)

theorem eval_P {n : ℕ} (r : Fin n → ℝ) (z : ℂ) : (P r).eval z = ∏ i, (z - (r i : ℂ)) := by
  simp [P, eval_prod]

theorem continuous_Φ' (n : ℕ) :
    Continuous (fun r : Fin n → ℝ => fun j : Fin (n + 1) => (P r).eval (node j)) := by
  apply continuous_pi
  intro j
  simp only [eval_P]
  apply continuous_finset_prod
  intro i _
  exact continuous_const.sub (Complex.continuous_ofReal.comp (continuous_apply i))

theorem continuous_Φ (n : ℕ) : Continuous (Φ n) :=
  (continuous_Φ' n).comp continuous_subtype_val

theorem node_injective (n : ℕ) : Function.Injective (node (n := n)) := by
  intro a b h
  unfold node at h
  have h2 := mul_left_cancel₀ Complex.I_ne_zero h
  have h3 : ((a : ℕ) : ℂ) = ((b : ℕ) : ℂ) := by linear_combination h2
  exact Fin.ext (by exact_mod_cast h3)

theorem roots_P {n : ℕ} (q : Fin n → ℝ) :
    (P q).roots = Multiset.map (fun x : ℝ => (x : ℂ)) (Multiset.map q Finset.univ.val) := by
  have : P q = ((Multiset.map (fun x : ℝ => (x : ℂ)) (Multiset.map q Finset.univ.val)).map
      (fun a => X - C a)).prod := by
    rw [Multiset.map_map, Multiset.map_map]; rfl
  rw [this, roots_multiset_prod_X_sub_C]

theorem P_inj {n : ℕ} (r s : Fin n → ℝ) (hr : Antitone r) (hs : Antitone s) (h : P r = P s) :
    r = s := by
  have h1 : (P r).roots = (P s).roots := by rw [h]
  rw [roots_P, roots_P] at h1
  have h2 := Multiset.map_injective Complex.ofReal_injective h1
  rw [Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe] at h2
  exact List.ofFn_injective (List.Perm.eq_of_sortedGE hr.sortedGE_ofFn hs.sortedGE_ofFn h2)

theorem natDegree_P {n : ℕ} (r : Fin n → ℝ) : (P r).natDegree = n := by
  simp [P]

theorem Φ_inj (n : ℕ) : Function.Injective (Φ n) := by
  intro r s h
  apply Subtype.ext
  apply P_inj r.1 s.1 r.2 s.2
  apply Polynomial.eq_of_degree_sub_lt_of_eval_index_eq (Finset.univ : Finset (Fin (n + 1)))
    (v := node) (node_injective n).injOn
  · have h1 : (P r.1).degree ≤ n := by
      have := degree_le_natDegree (p := P r.1); rwa [natDegree_P] at this
    have h2 : (P s.1).degree ≤ n := by
      have := degree_le_natDegree (p := P s.1); rwa [natDegree_P] at this
    calc (P r.1 - P s.1).degree ≤ max (P r.1).degree (P s.1).degree := degree_sub_le _ _
      _ ≤ n := max_le h1 h2
      _ < ((Finset.univ : Finset (Fin (n + 1))).card : WithBot ℕ) := by
        rw [Finset.card_univ, Fintype.card_fin]; exact_mod_cast Nat.lt_succ_self n
  · intro i _
    exact congrFun h i

theorem abs_le_norm_eval {n : ℕ} (r : Fin n → ℝ) (k : Fin n) :
    |r k| ≤ ‖(P r).eval Complex.I‖ := by
  rw [eval_P, norm_prod]
  have h1 : ∀ i ∈ Finset.univ.erase k, 1 ≤ ‖Complex.I - (r i : ℂ)‖ := fun i _ => by
    have := Complex.abs_im_le_norm (Complex.I - (r i : ℂ)); simpa using this
  have h2 : |r k| ≤ ‖Complex.I - (r k : ℂ)‖ := by
    have := Complex.abs_re_le_norm (Complex.I - (r k : ℂ)); simpa using this
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  calc |r k| ≤ ‖Complex.I - (r k : ℂ)‖ := h2
    _ ≤ ‖Complex.I - (r k : ℂ)‖ * ∏ i ∈ Finset.univ.erase k, ‖Complex.I - (r i : ℂ)‖ :=
      le_mul_of_one_le_right (norm_nonneg _) (Finset.one_le_prod h1)

theorem proper (n : ℕ) : IsProperMap (Φ n) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_Φ n, fun K hK => ?_⟩
  rw [Subtype.isCompact_iff]
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  have himg : ((↑) '' (Φ n ⁻¹' K) : Set (Fin n → ℝ)) =
      {r | Antitone r} ∩ (fun r : Fin n → ℝ => fun j : Fin (n + 1) => (P r).eval (node j)) ⁻¹' K := by
    ext r
    constructor
    · rintro ⟨r', hr', rfl⟩
      exact ⟨r'.2, hr'⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨r, h1⟩, h2, rfl⟩
  apply Metric.isCompact_of_isClosed_isBounded
  · rw [himg]
    exact isClosed_antitone.inter (hK.isClosed.preimage (continuous_Φ' n))
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨B, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have hB' : ‖Φ n r‖ ≤ B := hB _ hr
    refine (pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg _) hB')).2 fun k => ?_
    rw [Real.norm_eq_abs]
    have h0 : Φ n r 0 = (P r.1).eval Complex.I := by
      simp [Φ, node]
    calc |r.1 k| ≤ ‖(P r.1).eval Complex.I‖ := abs_le_norm_eval _ _
      _ = ‖Φ n r 0‖ := by rw [h0]
      _ ≤ ‖Φ n r‖ := norm_le_pi_norm _ 0
      _ ≤ B := hB'

theorem emb (n : ℕ) : Topology.IsClosedEmbedding (Φ n) :=
  .of_continuous_injective_isClosedMap (continuous_Φ n) (Φ_inj n) (proper n).isClosedMap

theorem part1 (T : Type) [TopologicalSpace T] (n : ℕ) (p : T → ℂ[X])
    (hc : ∀ w : ℂ, Continuous (fun t => (p t).eval w))
    (hr : ∀ t, ∃ r : Fin n → ℝ, p t = ∏ i, (X - C (r i : ℂ))) :
    ∃ r : T → Fin n → ℝ, Continuous r ∧
      (∀ t, Antitone (r t)) ∧ ∀ t, p t = ∏ i, (X - C (r t i : ℂ)) := by
  have hs : ∀ t, ∃ r : {r : Fin n → ℝ // Antitone r}, p t = P r.1 := by
    intro t
    obtain ⟨r, hr⟩ := hr t
    refine ⟨⟨r ∘ Tuple.sort r ∘ Fin.rev, ?_⟩, ?_⟩
    · exact (Tuple.monotone_sort r).comp_antitone Fin.rev_anti
    · rw [hr, P]
      exact (Equiv.prod_comp (Fin.revPerm.trans (Tuple.sort r)) (fun i => X - C (r i : ℂ))).symm
  choose R hR using hs
  have hcont : Continuous R := by
    rw [(emb n).isInducing.continuous_iff]
    apply continuous_pi
    intro j
    have : (fun t => (Φ n ∘ R) t j) = fun t => (p t).eval (node j) := by
      funext t
      simp only [Function.comp, Φ, ← hR t]
    rw [this]
    exact hc _
  exact ⟨fun t => (R t).1, continuous_subtype_val.comp hcont, fun t => (R t).2, fun t => hR t⟩

end OMA.S_mo_453931.Pf

theorem OMA.solution : type_of% @OMA.S_mo_453931.main := by
  intro T _ n
  refine ⟨OMA.S_mo_453931.Pf.part1 T n, ?_⟩
  intro a ha hH
  apply OMA.S_mo_453931.Pf.part1 T n (fun t => (a t).charpoly)
  · intro w
    simp only [Matrix.eval_charpoly]
    exact (continuous_const.sub ha).matrix_det
  · intro t
    exact ⟨(hH t).eigenvalues, (hH t).charpoly_eq⟩
