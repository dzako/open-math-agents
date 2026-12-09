import OMAStatements.S_mo_253135
import Mathlib

namespace OMA.Mo253135

open scoped BigOperators

section Helpers

/-- Trace of any linear endomorphism whose `n`-th power is `1` (`0 < n`) is an algebraic integer. -/
lemma trace_isIntegral_of_pow_eq_one (n : ℕ) (hn : 0 < n) :
    ∀ (m : ℕ) (U : Type) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U],
    Module.finrank ℂ U = m →
    ∀ (A : U →ₗ[ℂ] U), A ^ n = 1 → IsIntegral ℤ (LinearMap.trace ℂ U A) := by
  intro m
  induction m with
  | zero =>
    intro U _ _ _ hm A _
    haveI : Subsingleton U := Module.finrank_zero_iff.mp hm
    have hA0 : A = 0 := Subsingleton.elim _ _
    rw [hA0, map_zero]
    exact isIntegral_zero
  | succ m ih =>
    intro U _ _ _ hm A hAn
    have : Nontrivial U := Module.finrank_pos_iff.mp (by rw [hm]; exact Nat.succ_pos m)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue A
    rw [Module.End.HasEigenvalue] at hμ
    obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
    have hAu : A u = μ • u := Module.End.mem_eigenspace_iff.mp hu_mem
    have hpow : ∀ k : ℕ, (A ^ k) u = (μ ^ k) • u := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ', Module.End.mul_apply, ihk, map_smul, hAu, smul_smul, pow_succ', mul_comm]
    have hμn : μ ^ n = 1 := by
      have h1 := hpow n
      rw [hAn, Module.End.one_apply] at h1
      have h2 : (μ ^ n - 1 : ℂ) • u = 0 := by
        rw [sub_smul, one_smul, ← h1, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hu_ne)
    have hμ_int : IsIntegral ℤ μ := by
      refine ⟨Polynomial.X ^ n - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hn.ne', ?_⟩
      simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, hμn]
    let S : Submodule ℂ U := Submodule.span ℂ {u}
    have hS_inv : ∀ x ∈ S, A x ∈ S := by
      rintro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul, hAu, smul_smul]
      exact Submodule.smul_mem S _ (Submodule.subset_span (Set.mem_singleton u))
    obtain ⟨Q, hSQ⟩ := S.exists_isCompl
    have hS_rank : Module.finrank ℂ S = 1 := finrank_span_singleton hu_ne
    have hQ_rank : Module.finrank ℂ Q = m := by
      have hadd := Submodule.finrank_add_eq_of_isCompl hSQ
      linarith
    let cop : S × Q →ₗ[ℂ] U := S.subtype.coprod Q.subtype
    have hcop_inj : Function.Injective cop := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨⟨s, hs⟩, ⟨q, hq⟩⟩ hmem
      rw [LinearMap.mem_ker] at hmem
      change s + q = 0 at hmem
      have hs_eq : s = -q := eq_neg_of_add_eq_zero_left hmem
      have hsQ : s ∈ Q := hs_eq ▸ Q.neg_mem hq
      have hs0 : s = 0 := by
        have := Submodule.mem_inf.mpr ⟨hs, hsQ⟩
        rw [hSQ.inf_eq_bot, Submodule.mem_bot] at this
        exact this
      have hq0 : q = 0 := by rw [hs0, zero_add] at hmem; exact hmem
      ext <;> simp [hs0, hq0]
    have hcop_surj : Function.Surjective cop := by
      intro x
      have hx : x ∈ S ⊔ Q := hSQ.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨s, hs, q, hq, hsq⟩ := Submodule.mem_sup.mp hx
      exact ⟨(⟨s, hs⟩, ⟨q, hq⟩), hsq⟩
    let eSQ : (↥S × ↥Q) ≃ₗ[ℂ] U := LinearEquiv.ofBijective cop ⟨hcop_inj, hcop_surj⟩
    let projS : U →ₗ[ℂ] S := (LinearMap.fst ℂ S Q).comp eSQ.symm.toLinearMap
    let projQ : U →ₗ[ℂ] Q := (LinearMap.snd ℂ S Q).comp eSQ.symm.toLinearMap
    have hdecomp_sq : ∀ x : U, (projS x : U) + (projQ x : U) = x := by
      intro x
      have h := eSQ.apply_symm_apply x
      change cop (eSQ.symm x) = x at h
      simpa [cop, projS, projQ] using h
    let B : Q →ₗ[ℂ] Q := projQ.comp (A.comp Q.subtype)
    have hpow_diff : ∀ k : ℕ, ∀ q : Q, (A ^ k) (q : U) - (((B ^ k) q : Q) : U) ∈ S := by
      intro k
      induction k with
      | zero =>
        intro q
        simp
      | succ k ihk =>
        intro q
        have hs := ihk q
        have hdec : (projS (A (((B ^ k) q : Q) : U)) : U) + ((B ((B ^ k) q) : Q) : U) =
            A (((B ^ k) q : Q) : U) :=
          hdecomp_sq (A (((B ^ k) q : Q) : U))
        have hB_eq : ((B ((B ^ k) q) : Q) : U) =
            A (((B ^ k) q : Q) : U) - (projS (A (((B ^ k) q : Q) : U)) : U) :=
          eq_sub_of_add_eq' hdec
        have h1 : (A ^ (k + 1)) (q : U) - (((B ^ (k + 1)) q : Q) : U) =
            A ((A ^ k) (q : U) - (((B ^ k) q : Q) : U)) +
              (projS (A (((B ^ k) q : Q) : U)) : U) := by
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hB_eq, map_sub]
          abel
        rw [h1]
        exact S.add_mem (hS_inv _ hs) (projS _).2
    have hBn : B ^ n = 1 := by
      ext q
      have hdiff := hpow_diff n q
      rw [hAn, Module.End.one_apply] at hdiff
      have hmemQ : (q : U) - (((B ^ n) q : Q) : U) ∈ Q :=
        Q.sub_mem q.2 (Submodule.coe_mem _)
      have hzero : (q : U) - (((B ^ n) q : Q) : U) = 0 := by
        have := Submodule.mem_inf.mpr ⟨hdiff, hmemQ⟩
        rw [hSQ.inf_eq_bot, Submodule.mem_bot] at this
        exact this
      have heq : (((B ^ n) q : Q) : U) = (q : U) := (sub_eq_zero.mp hzero).symm
      simpa [Module.End.one_apply] using heq
    have hB_int : IsIntegral ℤ (LinearMap.trace ℂ Q B) := ih Q hQ_rank B hBn
    let bQ : Module.Basis (Fin m) ℂ Q := Module.finBasisOfFinrankEq ℂ Q hQ_rank
    let e : Option (Fin m) → U := fun
      | none => u
      | some j => (bQ j : U)
    have he_li : LinearIndependent ℂ e := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h_in_S : c none • u ∈ S :=
        Submodule.smul_mem S _ (Submodule.subset_span (Set.mem_singleton u))
      have h_in_Q : (∑ j : Fin m, c (some j) • (bQ j : U)) ∈ Q :=
        Submodule.sum_mem Q fun j _ => Submodule.smul_mem Q _ (bQ j).2
      have hsum : c none • u + (∑ j : Fin m, c (some j) • (bQ j : U)) = 0 := by
        simpa [e, Fintype.sum_option] using hc
      have hS0 : c none • u = 0 := by
        have hmem : c none • u ∈ Q := by
          have : c none • u = -(∑ j : Fin m, c (some j) • (bQ j : U)) := eq_neg_of_add_eq_zero_left hsum
          rw [this]; exact Q.neg_mem h_in_Q
        have hmem_inf : c none • u ∈ S ⊓ Q := ⟨h_in_S, hmem⟩
        rw [hSQ.inf_eq_bot, Submodule.mem_bot] at hmem_inf
        exact hmem_inf
      have hQ0 : (∑ j : Fin m, c (some j) • bQ j) = 0 := by
        apply Subtype.ext
        have h1 : (∑ j : Fin m, c (some j) • (bQ j : U)) = 0 := by
          rw [hS0, zero_add] at hsum; exact hsum
        simpa using h1
      intro x
      cases x with
      | none => exact (smul_eq_zero.mp hS0).resolve_right hu_ne
      | some j =>
        exact (Fintype.linearIndependent_iff.mp bQ.linearIndependent) _ hQ0 j
    have he_span : ⊤ ≤ Submodule.span ℂ (Set.range e) := by
      intro x _
      let Sp := Submodule.span ℂ (Set.range e)
      change x ∈ Sp
      rw [← hdecomp_sq x]
      refine Submodule.add_mem Sp ?_ ?_
      · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (projS x).2
        have h1 : (projS x : U) = c • e none := by simpa [e] using hc.symm
        rw [h1]
        exact Submodule.smul_mem Sp _ (Submodule.subset_span ⟨none, rfl⟩)
      · have hq : projQ x = ∑ j : Fin m, bQ.repr (projQ x) j • bQ j := (bQ.sum_repr _).symm
        have h1 : (projQ x : U) = ∑ j : Fin m, bQ.repr (projQ x) j • e (some j) := by
          have hc := congrArg Q.subtype hq
          simp only [map_sum, map_smul, Submodule.subtype_apply] at hc
          exact hc
        rw [h1]
        exact Submodule.sum_mem Sp fun j _ => Submodule.smul_mem Sp _ (Submodule.subset_span ⟨some j, rfl⟩)
    let bU : Module.Basis (Option (Fin m)) ℂ U := Module.Basis.mk he_li he_span
    have htr_eq : LinearMap.trace ℂ U A = μ + LinearMap.trace ℂ Q B := by
      rw [LinearMap.trace_eq_matrix_trace ℂ bU A, LinearMap.trace_eq_matrix_trace ℂ bQ B,
        Matrix.trace, Matrix.trace, Fintype.sum_option]
      congr 1
      · have hAnone : A (bU none) = μ • bU none := by simpa [bU, e] using hAu
        simp [LinearMap.toMatrix_apply, hAnone]
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hdec := (hdecomp_sq (A (bQ j : U))).symm
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (projS (A (bQ j : U))).2
        have hQrep : projQ (A (bQ j : U)) = ∑ k : Fin m, bQ.repr (B (bQ j)) k • bQ k :=
          (bQ.sum_repr (B (bQ j))).symm
        have hQcoe : (projQ (A (bQ j : U)) : U) = ∑ k : Fin m, bQ.repr (B (bQ j)) k • (bQ k : U) := by
          have hc' := congrArg Q.subtype hQrep
          simp only [map_sum, map_smul, Submodule.subtype_apply] at hc'
          exact hc'
        have hAeq : A (bU (some j)) =
            c • bU none + ∑ k : Fin m, bQ.repr (B (bQ j)) k • bU (some k) := by
          simp only [bU, Module.Basis.mk_apply, e]
          rw [hdec, ← hc, hQcoe]
        simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, hAeq, map_add, map_sum, map_smul,
          Module.Basis.repr_self, Finsupp.coe_add, Finsupp.coe_finsetSum, Finsupp.coe_smul,
          Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have h_none : (Finsupp.single (none : Option (Fin m)) (1 : ℂ)) (some j) = 0 :=
          Finsupp.single_eq_of_ne (by simp)
        rw [h_none, mul_zero, zero_add]
        trans (∑ k : Fin m, if k = j then bQ.repr (B (bQ j)) k else 0)
        · refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hkj : k = j
          · subst hkj; simp
          · rw [Finsupp.single_eq_of_ne (by simp [Ne.symm hkj]), mul_zero, if_neg hkj]
        · simp
    rw [htr_eq]
    exact hμ_int.add hB_int

/-- Convert a reflexive transitive closure path into a list of consecutive steps. -/
lemma reflTransGen_to_list {α : Type*} (r : α → α → Prop) {x y : α}
    (h : Relation.ReflTransGen r x y) :
    ∃ L : List α,
      (∀ t : Fin L.length, r (if h0 : t.1 = 0 then x else L[t.1 - 1]) L[t.1]) ∧
      (if h0 : L.length = 0 then x else L[L.length - 1]) = y := by
  induction h with
  | refl =>
    exact ⟨[], fun t => Fin.elim0 t, rfl⟩
  | @tail b d _ hbd ih =>
    obtain ⟨L, hL, hlast⟩ := ih
    refine ⟨L ++ [d], ?_, ?_⟩
    · intro t
      have ht : t.1 < L.length + 1 := by simpa using t.2
      by_cases hlast_t : t.1 = L.length
      · have heq1 : (if h0 : t.1 = 0 then x else (L ++ [d])[t.1 - 1]) = b := by
          by_cases hL0 : L.length = 0
          · rw [dif_pos hL0] at hlast
            have ht0 : t.1 = 0 := by omega
            rw [dif_pos ht0, hlast]
          · rw [dif_neg hL0] at hlast
            have ht_ne0 : t.1 ≠ 0 := by omega
            rw [dif_neg ht_ne0, List.getElem_append_left (by omega)]
            simpa [hlast_t] using hlast
        have heq2 : (L ++ [d])[t.1]'t.2 = d := by
          simp [hlast_t]
        rw [heq1, heq2]
        exact hbd
      · have hlt : t.1 < L.length := by omega
        have hstep := hL ⟨t.1, hlt⟩
        have heq1 : (if h0 : t.1 = 0 then x else (L ++ [d])[t.1 - 1]) =
            (if h0 : t.1 = 0 then x else L[t.1 - 1]) := by
          split_ifs with h0
          · rfl
          · exact List.getElem_append_left (by omega)
        have heq2 : (L ++ [d])[t.1]'t.2 = L[t.1]'hlt := List.getElem_append_left hlt
        rw [heq1, heq2]
        exact hstep
    · simp

end Helpers

section RepTheory

variable {G V : Type} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
include ρ

/-- An invariant subspace of an irreducible representation is `⊥` or `⊤`. -/
lemma inv_sub_eq_bot_or_top [hρ : ρ.IsIrreducible] (W : Submodule ℂ V)
    (hW : ∀ g : G, ∀ x ∈ W, ρ g x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  let S : Subrepresentation ρ := ⟨W, fun g x hx => hW g x hx⟩
  rcases eq_bot_or_eq_top S with h | h
  · left; exact congrArg Subrepresentation.toSubmodule h
  · right; exact congrArg Subrepresentation.toSubmodule h

/-- Schur's lemma: any endomorphism commuting with `ρ` is a scalar multiple of `1`. -/
lemma schur_scalar [hρ : ρ.IsIrreducible] [Nontrivial V] (T : V →ₗ[ℂ] V)
    (hT : ∀ g : G, T.comp (ρ g) = (ρ g).comp T) :
    ∃ μ : ℂ, T = μ • LinearMap.id := by
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
  rw [Module.End.HasEigenvalue] at hμ
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  have hu_ev : T u = μ • u := Module.End.mem_eigenspace_iff.mp hu_mem
  refine ⟨μ, ?_⟩
  let K : Submodule ℂ V := LinearMap.ker (T - μ • LinearMap.id)
  have hK_inv : ∀ g : G, ∀ x ∈ K, ρ g x ∈ K := by
    intro g x hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at hx ⊢
    have hcomm := congrArg (fun f => f x) (hT g)
    simp only [LinearMap.comp_apply] at hcomm
    rw [hcomm]
    have hx' : T x = μ • x := sub_eq_zero.mp hx
    rw [hx', map_smul, sub_self]
  have hK_ne : K ≠ ⊥ := by
    intro hbot
    have huK : u ∈ K := by simp [K, hu_ev]
    rw [hbot, Submodule.mem_bot] at huK
    exact hu_ne huK
  have hK_top : K = ⊤ := (inv_sub_eq_bot_or_top ρ K hK_inv).resolve_left hK_ne
  ext x
  have hx : x ∈ K := hK_top ▸ Submodule.mem_top
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at hx
  simpa using hx

section InnerProduct

noncomputable def ip₀ (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V) (x y : V) : ℂ :=
  ∑ i, starRingEnd ℂ (b.repr x i) * b.repr y i

noncomputable def ip (x y : V) : ℂ :=
  let b := Module.finBasis ℂ V
  ∑ g : G, ip₀ b (ρ g x) (ρ g y)

lemma ip_add_right (x y z : V) : ip ρ x (y + z) = ip ρ x y + ip ρ x z := by
  simp only [ip, ip₀, map_add, Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma ip_sum_right {ι : Type*} (s : Finset ι) (x : V) (f : ι → V) :
    ip ρ x (∑ i ∈ s, f i) = ∑ i ∈ s, ip ρ x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ip, ip₀]
  | insert a s ha ih => rw [Finset.sum_insert ha, ip_add_right, ih, Finset.sum_insert ha]

lemma ip_smul_right (c : ℂ) (x y : V) : ip ρ x (c • y) = c * ip ρ x y := by
  simp only [ip, ip₀, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => ?_
  ring

lemma ip_conj_symm (x y : V) : ip ρ y x = starRingEnd ℂ (ip ρ x y) := by
  simp only [ip, ip₀, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma ip_add_left (x y z : V) : ip ρ (x + y) z = ip ρ x z + ip ρ y z := by
  rw [ip_conj_symm, ip_add_right, map_add, ← ip_conj_symm, ← ip_conj_symm]

lemma ip_sub_right (x y z : V) : ip ρ x (y - z) = ip ρ x y - ip ρ x z := by
  rw [sub_eq_add_neg, ip_add_right, ← neg_one_smul ℂ z, ip_smul_right]
  ring

lemma ip_smul_left (c : ℂ) (x y : V) : ip ρ (c • x) y = starRingEnd ℂ c * ip ρ x y := by
  rw [ip_conj_symm, ip_smul_right, map_mul, ← ip_conj_symm]

lemma ip_invariant (h : G) (x y : V) : ip ρ (ρ h x) (ρ h y) = ip ρ x y := by
  simp only [ip]
  have h1 : ∀ g : G, ip₀ (Module.finBasis ℂ V) (ρ g (ρ h x)) (ρ g (ρ h y)) =
      ip₀ (Module.finBasis ℂ V) (ρ (g * h) x) (ρ (g * h) y) := by
    intro g; simp [ρ.map_mul]
  simp_rw [h1]
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun _ => rfl

lemma ip_self_eq_re (x : V) : ip ρ x x = ((ip ρ x x).re : ℂ) := by
  apply Complex.ext
  · rfl
  · have hconj := ip_conj_symm ρ x x
    have him := congrArg Complex.im hconj
    simp only [Complex.conj_im, Complex.ofReal_im] at him ⊢
    linarith

lemma ip_self_re_nonneg (x : V) : 0 ≤ (ip ρ x x).re := by
  simp only [ip, ip₀, Complex.re_sum]
  refine Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun i _ => ?_
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  positivity

lemma ip_self_re_pos {x : V} (hx : x ≠ 0) : 0 < (ip ρ x x).re := by
  simp only [ip, ip₀, Complex.re_sum]
  have h_nn : ∀ g : G, 0 ≤ ∑ i, (starRingEnd ℂ ((Module.finBasis ℂ V).repr (ρ g x) i) *
      (Module.finBasis ℂ V).repr (ρ g x) i).re := by
    intro g
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    positivity
  have h_one_pos : 0 < ∑ i, (starRingEnd ℂ ((Module.finBasis ℂ V).repr (ρ 1 x) i) *
      (Module.finBasis ℂ V).repr (ρ 1 x) i).re := by
    rw [map_one]
    have hrep : (Module.finBasis ℂ V).repr x ≠ 0 := by
      intro h0
      apply hx
      exact (Module.finBasis ℂ V).repr.injective (by simpa using h0)
    obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.mp hrep
    rw [Finsupp.coe_zero, Pi.zero_apply] at hi₀
    refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
    · rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]; positivity
    · rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      exact sq_pos_of_pos (norm_pos_iff.mpr hi₀)
  exact Finset.sum_pos' (fun g _ => h_nn g) ⟨1, Finset.mem_univ _, h_one_pos⟩

/-- Construct an orthonormal basis for any submodule `W` of `V` with respect to `ip`. -/
lemma exists_orthonormal_basis_submodule :
    ∀ (r : ℕ) (W : Submodule ℂ V), Module.finrank ℂ W = r →
    ∃ e : Fin r → V, (∀ i, e i ∈ W) ∧
      (∀ i j, ip ρ (e i) (e j) = if i = j then 1 else 0) ∧
      Submodule.span ℂ (Set.range e) = W := by
  intro r
  induction r with
  | zero =>
    intro W hr
    refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    have hW : W = ⊥ := Submodule.finrank_eq_zero.mp hr
    simp [hW, Set.range_eq_empty]
  | succ r ih =>
    intro W hr
    let bw : Module.Basis (Fin (r + 1)) ℂ W := Module.finBasisOfFinrankEq ℂ W hr
    let v : Fin (r + 1) → V := fun i => (bw i : V)
    let v' : Fin r → V := fun j => v (Fin.castSucc j)
    let W' : Submodule ℂ V := Submodule.span ℂ (Set.range v')
    have hv'_li : LinearIndependent ℂ v' := by
      have h1 : LinearIndependent ℂ (fun j : Fin r => bw (Fin.castSucc j)) :=
        bw.linearIndependent.comp Fin.castSucc (Fin.castSucc_injective r)
      exact (W.subtype.linearIndependent_iff W.ker_subtype).mpr h1
    have hr' : Module.finrank ℂ W' = r := by
      simpa [W', Fintype.card_fin] using finrank_span_eq_card hv'_li
    obtain ⟨e', he'_mem, he'_ortho, he'_span⟩ := ih W' hr'
    let vn : V := v (Fin.last r)
    let u : V := vn - ∑ j : Fin r, ip ρ (e' j) vn • e' j
    have hW'le : W' ≤ W := Submodule.span_le.mpr <| by
      rintro x ⟨k, rfl⟩
      exact (bw (Fin.castSucc k)).2
    have hu_mem : u ∈ W := by
      have hvn : vn ∈ W := (bw (Fin.last r)).2
      have hsum : (∑ j : Fin r, ip ρ (e' j) vn • e' j) ∈ W :=
        Submodule.sum_mem W fun j _ => Submodule.smul_mem W _ (hW'le (he'_mem j))
      exact W.sub_mem hvn hsum
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hvn_eq : vn = ∑ j : Fin r, ip ρ (e' j) vn • e' j := sub_eq_zero.mp hu0
      have hvn_in_W' : vn ∈ W' := by
        rw [hvn_eq]
        exact Submodule.sum_mem W' fun j _ => Submodule.smul_mem W' _ (he'_mem j)
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hvn_in_W'
      have hc' : (∑ j : Fin r, c j • v' j) = vn := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hc
      have hbw_eq : (∑ j : Fin r, c j • bw (Fin.castSucc j)) = bw (Fin.last r) := by
        apply Subtype.ext
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
        exact hc'
      have hrepr := congrArg (fun x => bw.repr x (Fin.last r)) hbw_eq
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self] at hrepr
      have hzero : (∑ j : Fin r, c j * (Finsupp.single (Fin.castSucc j) (1 : ℂ) (Fin.last r))) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Finsupp.single_apply, if_neg (Fin.castSucc_lt_last j).ne, mul_zero]
      rw [hzero, Finsupp.single_eq_same] at hrepr
      exact zero_ne_one hrepr
    let s : ℝ := Real.sqrt (ip ρ u u).re
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (ip_self_re_pos ρ hu_ne)
    have hs_sq : (s : ℂ) * (s : ℂ) = ip ρ u u := by
      have h1 : (s : ℂ) * (s : ℂ) = ((s * s : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, Real.mul_self_sqrt (ip_self_re_nonneg ρ u), ← ip_self_eq_re]
    let e_last : V := ((s : ℂ)⁻¹) • u
    let e : Fin (r + 1) → V := Fin.snoc e' e_last
    have he_last_mem : e_last ∈ W := W.smul_mem _ hu_mem
    have hu_ortho : ∀ j : Fin r, ip ρ (e' j) u = 0 := by
      intro j
      rw [ip_sub_right, ip_sum_right]
      have hsum : (∑ k : Fin r, ip ρ (e' j) (ip ρ (e' k) vn • e' k)) = ip ρ (e' j) vn := by
        simp_rw [ip_smul_right, he'_ortho]
        simp
      rw [hsum, sub_self]
    refine ⟨e, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases (by simpa [e] using he_last_mem)
        (fun j => by simpa [e] using hW'le (he'_mem j)) i
    · intro i j
      refine Fin.lastCases ?_ ?_ i
      · refine Fin.lastCases ?_ ?_ j
        · simp only [e, Fin.snoc_last, ↓reduceIte]
          rw [ip_smul_right, ip_smul_left]
          have hstar : starRingEnd ℂ ((s : ℂ)⁻¹) = (s : ℂ)⁻¹ := by
            simp [map_inv₀, Complex.conj_ofReal]
          rw [hstar]
          have hmul : (s : ℂ)⁻¹ * ((s : ℂ)⁻¹ * ip ρ u u) = ((s : ℂ) * (s : ℂ))⁻¹ * ip ρ u u := by
            ring
          rw [hmul, hs_sq, inv_mul_cancel₀]
          intro h0
          rw [h0] at hs_sq
          have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
          exact mul_ne_zero hs_ne hs_ne hs_sq
        · intro k
          rw [if_neg (Fin.castSucc_lt_last k).ne.symm]
          simp only [e, Fin.snoc_last, Fin.snoc_castSucc]
          rw [ip_conj_symm, ip_smul_right, hu_ortho k, mul_zero, map_zero]
      · intro k
        refine Fin.lastCases ?_ ?_ j
        · rw [if_neg (Fin.castSucc_lt_last k).ne]
          simp only [e, Fin.snoc_castSucc, Fin.snoc_last]
          rw [ip_smul_right, hu_ortho k, mul_zero]
        · intro l
          simp only [e, Fin.snoc_castSucc, Fin.castSucc_inj]
          exact he'_ortho k l
    · apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro x ⟨i, rfl⟩
        exact Fin.lastCases (by simpa [e] using he_last_mem)
          (fun j => by simpa [e] using hW'le (he'_mem j)) i
      · have hW_span : W = Submodule.span ℂ (Set.range v) := by
          apply le_antisymm
          · intro x hx
            have hbx : (⟨x, hx⟩ : W) = ∑ i : Fin (r + 1), bw.repr ⟨x, hx⟩ i • bw i :=
              (bw.sum_repr ⟨x, hx⟩).symm
            have hx' : x = ∑ i : Fin (r + 1), bw.repr ⟨x, hx⟩ i • v i := by
              have hc' := congrArg W.subtype hbx
              simp only [map_sum, map_smul, Submodule.subtype_apply] at hc'
              exact hc'
            rw [hx']
            exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
          · refine Submodule.span_le.mpr ?_
            rintro x ⟨i, rfl⟩
            exact (bw i).2
        rw [hW_span]
        refine Submodule.span_le.mpr ?_
        rintro x ⟨i, rfl⟩
        have he'_sub : ∀ j : Fin r, e' j ∈ Submodule.span ℂ (Set.range e) := fun j =>
          Submodule.subset_span ⟨Fin.castSucc j, by simp [e]⟩
        have he_last_in : e_last ∈ Submodule.span ℂ (Set.range e) :=
          Submodule.subset_span ⟨Fin.last r, by simp [e]⟩
        refine Fin.lastCases ?_ ?_ i
        · have hvn_eq : vn = (s : ℂ) • e_last + ∑ j : Fin r, ip ρ (e' j) vn • e' j := by
            have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
            have hse : (s : ℂ) • e_last = u := by
              simp [e_last, smul_smul, mul_inv_cancel₀ hs_ne]
            rw [hse]
            dsimp [u]
            abel
          change vn ∈ Submodule.span ℂ (Set.range e)
          rw [hvn_eq]
          refine Submodule.add_mem _ (Submodule.smul_mem _ _ he_last_in)
            (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (he'_sub j))
        · intro j
          have hv'_in_W' : v (Fin.castSucc j) ∈ W' := Submodule.subset_span ⟨j, rfl⟩
          rw [← he'_span] at hv'_in_W'
          have hspan_le : Submodule.span ℂ (Set.range e') ≤ Submodule.span ℂ (Set.range e) :=
            Submodule.span_le.mpr fun y ⟨k, hk⟩ => hk ▸ he'_sub k
          exact hspan_le hv'_in_W'

/-- Linear independence of any orthonormal family wrt `ip`. -/
lemma ortho_linearIndependent {r : ℕ} (e : Fin r → V)
    (he : ∀ i j, ip ρ (e i) (e j) = if i = j then 1 else 0) :
    LinearIndependent ℂ e := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h1 := congrArg (ip ρ (e i)) hc
  rw [ip_sum_right] at h1
  have h2 : ip ρ (e i) (0 : V) = 0 := by
    have := ip_smul_right ρ 0 (e i) (e i)
    simpa using this
  simp_rw [ip_smul_right, he] at h1
  simpa [h2] using h1

/-- Coordinates in an orthonormal basis are given by `ip`. -/
lemma ortho_expand {r : ℕ} (e : Fin r → V)
    (he : ∀ i j, ip ρ (e i) (e j) = if i = j then 1 else 0)
    {x : V} (hx : x ∈ Submodule.span ℂ (Set.range e)) :
    x = ∑ i : Fin r, ip ρ (e i) x • e i := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  have hc' : (∑ i : Fin r, c i • e i) = x := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hc
  rw [← hc']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ip_sum_right]
  simp_rw [ip_smul_right, he]
  simp

lemma ortho_parseval {r : ℕ} (e : Fin r → V)
    (he : ∀ i j, ip ρ (e i) (e j) = if i = j then 1 else 0)
    (x : V) {y : V} (hy : y ∈ Submodule.span ℂ (Set.range e)) :
    ip ρ x y = ∑ i : Fin r, ip ρ x (e i) * ip ρ (e i) y := by
  conv_lhs => rw [ortho_expand ρ e he hy]
  rw [ip_sum_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ip_smul_right, mul_comm]

/-- Trace of any linear endomorphism computed via an orthonormal basis of `⊤`. -/
lemma trace_eq_sum_ip {d : ℕ} (f : Fin d → V)
    (hf_ortho : ∀ i j, ip ρ (f i) (f j) = if i = j then 1 else 0)
    (hf_span : Submodule.span ℂ (Set.range f) = ⊤) (A : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ V A = ∑ i : Fin d, ip ρ (f i) (A (f i)) := by
  let bf : Module.Basis (Fin d) ℂ V :=
    Module.Basis.mk (ortho_linearIndependent ρ f hf_ortho) (le_of_eq hf_span.symm)
  rw [LinearMap.trace_eq_matrix_trace ℂ bf A, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hbf : ∀ x : Fin d, f x = bf x := fun x => (Module.Basis.mk_apply _ _ x).symm
  have hy : A (bf i) = ∑ j : Fin d, ip ρ (f j) (A (f i)) • bf j := by
    have h1 := ortho_expand ρ f hf_ortho (hf_span.symm ▸ Submodule.mem_top : A (f i) ∈ Submodule.span ℂ (Set.range f))
    simpa [hbf] using h1
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  rw [hy]
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
    Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  trans (∑ j : Fin d, if j = i then ip ρ (f j) (A (f i)) else 0)
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji; simp
    · rw [Finsupp.single_eq_of_ne (by simp [Ne.symm hji]), mul_zero, if_neg hji]
  · simp [Finset.sum_ite_eq']

end InnerProduct

section SchurAndDvd

/-- Schur orthogonality sum on rank-one operators. -/
lemma schur_rank_one_sum [hρ : ρ.IsIrreducible] [Nontrivial V] {d : ℕ} (f : Fin d → V)
    (hf_ortho : ∀ i j, ip ρ (f i) (f j) = if i = j then 1 else 0)
    (hf_span : Submodule.span ℂ (Set.range f) = ⊤)
    (hd : Module.finrank ℂ V = d) (a b a' b' : Fin d) :
    (∑ g : G, ip ρ (ρ g (f a)) (f a') * ip ρ (f b') (ρ g (f b))) =
      ((Fintype.card G : ℂ) / (d : ℂ)) * (if a = b then 1 else 0) * (if b' = a' then 1 else 0) := by
  let P : V →ₗ[ℂ] V :=
    { toFun := fun x => ∑ g : G, ip ρ (ρ g (f a)) x • ρ g (f b)
      map_add' := fun x y => by
        simp_rw [ip_add_right, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [RingHom.id_apply, ip_smul_right, mul_smul] }
  have hP_comm : ∀ h : G, P.comp (ρ h) = (ρ h).comp P := by
    intro h
    ext x
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, P, map_sum, map_smul]
    have h1 : ∀ g : G, ip ρ (ρ g (f a)) (ρ h x) • ρ g (f b) =
        ip ρ (ρ (h⁻¹ * g) (f a)) x • ρ h (ρ (h⁻¹ * g) (f b)) := by
      intro g
      have hip : ip ρ (ρ g (f a)) (ρ h x) = ip ρ (ρ h⁻¹ (ρ g (f a))) (ρ h⁻¹ (ρ h x)) :=
        (ip_invariant ρ h⁻¹ _ _).symm
      rw [hip]
      have hg1 : ρ h⁻¹ (ρ g (f a)) = ρ (h⁻¹ * g) (f a) := by
        rw [← Module.End.mul_apply, ← ρ.map_mul]
      have hx1 : ρ h⁻¹ (ρ h x) = x := by
        rw [← Module.End.mul_apply, ← ρ.map_mul, inv_mul_cancel, map_one]; rfl
      have hb1 : ρ g (f b) = ρ h (ρ (h⁻¹ * g) (f b)) := by
        rw [← Module.End.mul_apply, ← ρ.map_mul, mul_inv_cancel_left]
      rw [hg1, hx1, hb1]
    simp_rw [h1]
    exact Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun _ => rfl
  obtain ⟨c, hc⟩ := schur_scalar ρ P hP_comm
  have htr1 : LinearMap.trace ℂ V P = c * (d : ℂ) := by
    rw [hc, map_smul, LinearMap.trace_id]
    simp [hd, smul_eq_mul]
  have htr2 : LinearMap.trace ℂ V P = (Fintype.card G : ℂ) * (if a = b then 1 else 0) := by
    rw [trace_eq_sum_ip ρ f hf_ortho hf_span P]
    have hP_app : ∀ i : Fin d, ip ρ (f i) (P (f i)) =
        ∑ g : G, ip ρ (ρ g (f a)) (f i) * ip ρ (f i) (ρ g (f b)) := by
      intro i
      change ip ρ (f i) (∑ g : G, ip ρ (ρ g (f a)) (f i) • ρ g (f b)) = _
      rw [ip_sum_right]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [ip_smul_right]
    simp_rw [hP_app]
    rw [Finset.sum_comm]
    have hsum : ∀ g : G, (∑ i : Fin d, ip ρ (ρ g (f a)) (f i) * ip ρ (f i) (ρ g (f b))) =
        if a = b then 1 else 0 := by
      intro g
      calc (∑ i : Fin d, ip ρ (ρ g (f a)) (f i) * ip ρ (f i) (ρ g (f b)))
        _ = ip ρ (ρ g (f a)) (ρ g (f b)) :=
            (ortho_parseval ρ f hf_ortho (ρ g (f a)) (hf_span.symm ▸ Submodule.mem_top)).symm
        _ = ip ρ (f a) (f b) := ip_invariant ρ g _ _
        _ = if a = b then 1 else 0 := hf_ortho a b
    simp_rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hd_pos : 0 < d := hd ▸ Module.finrank_pos
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hc_val : c = ((Fintype.card G : ℂ) / (d : ℂ)) * (if a = b then 1 else 0) := by
    have h := htr1.symm.trans htr2
    field_simp [hd_ne] at h ⊢
    linear_combination h
  have heval : ip ρ (f b') (P (f a')) = c * ip ρ (f b') (f a') := by
    rw [hc, LinearMap.smul_apply, LinearMap.id_apply, ip_smul_right]
  have heval2 : ip ρ (f b') (P (f a')) =
      ∑ g : G, ip ρ (ρ g (f a)) (f a') * ip ρ (f b') (ρ g (f b)) := by
    change ip ρ (f b') (∑ g : G, ip ρ (ρ g (f a)) (f a') • ρ g (f b)) = _
    rw [ip_sum_right]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [ip_smul_right]
  rw [← heval2, heval, hc_val, hf_ortho b' a']

/-- Character orthogonality `∑ g, χ g * χ g⁻¹ = |G|`. -/
lemma sum_char_mul_char_inv [hρ : ρ.IsIrreducible] [Nontrivial V] :
    (∑ g : G, LinearMap.trace ℂ V (ρ g) * LinearMap.trace ℂ V (ρ g⁻¹)) = (Fintype.card G : ℂ) := by
  set d := Module.finrank ℂ V
  obtain ⟨f, _, hf_ortho, hf_span⟩ := exists_orthonormal_basis_submodule ρ d ⊤ (finrank_top ℂ V)
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hsum_ab : ∀ a b : Fin d,
      (∑ g : G, ip ρ (ρ g (f a)) (f a) * ip ρ (f b) (ρ g (f b))) =
        ((Fintype.card G : ℂ) / (d : ℂ)) * (if a = b then 1 else 0) := by
    intro a b
    have h := schur_rank_one_sum ρ f hf_ortho hf_span rfl a b a b
    by_cases hab : a = b
    · subst hab; simpa using h
    · simpa [hab, eq_comm] using h
  have htotal : (∑ a : Fin d, ∑ b : Fin d,
      ∑ g : G, ip ρ (ρ g (f a)) (f a) * ip ρ (f b) (ρ g (f b))) = (Fintype.card G : ℂ) := by
    simp_rw [hsum_ab]
    have hmul : (d : ℂ) * ((Fintype.card G : ℂ) / (d : ℂ)) = (Fintype.card G : ℂ) :=
      mul_div_cancel₀ _ hd_ne
    simpa [d] using hmul
  rw [← htotal]
  have hrearrange : (∑ a : Fin d, ∑ b : Fin d,
      ∑ g : G, ip ρ (ρ g (f a)) (f a) * ip ρ (f b) (ρ g (f b))) =
      ∑ g : G, (∑ b : Fin d, ip ρ (f b) (ρ g (f b))) * (∑ a : Fin d, ip ρ (ρ g (f a)) (f a)) := by
    calc (∑ a : Fin d, ∑ b : Fin d, ∑ g : G, ip ρ (ρ g (f a)) (f a) * ip ρ (f b) (ρ g (f b)))
      _ = ∑ a : Fin d, ∑ g : G, ∑ b : Fin d, ip ρ (ρ g (f a)) (f a) * ip ρ (f b) (ρ g (f b)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ g : G, ∑ a : Fin d, ∑ b : Fin d, ip ρ (ρ g (f a)) (f a) * ip ρ (f b) (ρ g (f b)) :=
          Finset.sum_comm
      _ = ∑ g : G, (∑ b : Fin d, ip ρ (f b) (ρ g (f b))) * (∑ a : Fin d, ip ρ (ρ g (f a)) (f a)) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [hrearrange]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  · exact trace_eq_sum_ip ρ f hf_ortho hf_span (ρ g)
  · have htr_inv := trace_eq_sum_ip ρ f hf_ortho hf_span (ρ g⁻¹)
    rw [htr_inv]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hip := ip_invariant ρ g⁻¹ (ρ g (f a)) (f a)
    have h1 : ρ g⁻¹ (ρ g (f a)) = f a := by
      rw [← Module.End.mul_apply, ← ρ.map_mul, inv_mul_cancel, map_one]; rfl
    rw [h1] at hip
    exact hip

/-- The dimension of an irreducible complex representation divides the order of the group. -/
lemma finrank_dvd_card [hρ : ρ.IsIrreducible] [Nontrivial V] :
    Module.finrank ℂ V ∣ Fintype.card G := by
  classical
  set d := Module.finrank ℂ V
  set n := Fintype.card G
  have hd_pos : 0 < d := Module.finrank_pos
  have hn_pos : 0 < n := Fintype.card_pos
  let χ : G → ℂ := fun g => LinearMap.trace ℂ V (ρ g)
  let S : ConjClasses G → Finset G := fun C => Finset.univ.filter fun g => ConjClasses.mk g = C
  let rep : ConjClasses G → G := fun C => Classical.choose C.exists_rep
  have hrep : ∀ C : ConjClasses G, ConjClasses.mk (rep C) = C := fun C =>
    Classical.choose_spec C.exists_rep
  have hχ_conj : ∀ h g : G, χ (h * g * h⁻¹) = χ g := by
    intro h g
    dsimp [χ]
    rw [mul_assoc, ρ.map_mul, LinearMap.trace_mul_comm, ← ρ.map_mul]
    have h1 : g * h⁻¹ * h = g := by group
    rw [h1]
  have hχ_const : ∀ C : ConjClasses G, ∀ g ∈ S C, χ g = χ (rep C) := by
    intro C g hg
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    have his : IsConj (rep C) g := ConjClasses.mk_eq_mk_iff_isConj.mp ((hrep C).trans hg.symm)
    obtain ⟨h, hh⟩ := isConj_iff.mp his
    rw [← hh]
    exact hχ_conj h (rep C)
  let K : ConjClasses G → (V →ₗ[ℂ] V) := fun C => ∑ g ∈ S C, ρ g
  have hK_comm : ∀ C : ConjClasses G, ∀ h : G, (K C).comp (ρ h) = (ρ h).comp (K C) := by
    intro C h
    ext x
    simp only [K, LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply, map_sum]
    have hperm : ∀ g ∈ S C, h * g * h⁻¹ ∈ S C := by
      intro g hg
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [← hg, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
      exact ⟨h⁻¹, by group⟩
    have hterm : ∀ g : G, ρ g (ρ h x) = ρ h (ρ (h⁻¹ * g * h) x) := by
      intro g
      have : g * h = h * (h⁻¹ * g * h) := by group
      rw [← Module.End.mul_apply, ← ρ.map_mul, this, ρ.map_mul, Module.End.mul_apply]
    simp_rw [hterm]
    symm
    refine Finset.sum_bij (fun g _ => h * g * h⁻¹) (fun g hg => hperm g hg) ?_ ?_ ?_
    · intro a _ b _ hab
      have := congrArg (fun u => h⁻¹ * u * h) hab
      simpa [mul_assoc] using this
    · intro b hb
      refine ⟨h⁻¹ * b * h, ?_, by group⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rw [← hb, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
      exact ⟨h, by group⟩
    · intro g _
      congr 1; group
  have hω_ex : ∀ C : ConjClasses G, ∃ ω : ℂ, K C = ω • LinearMap.id := fun C =>
    schur_scalar ρ (K C) (hK_comm C)
  let ω : ConjClasses G → ℂ := fun C => Classical.choose (hω_ex C)
  have hω_eq : ∀ C : ConjClasses G, K C = ω C • LinearMap.id := fun C =>
    Classical.choose_spec (hω_ex C)
  have hω_tr : ∀ C : ConjClasses G, ω C * (d : ℂ) = ((S C).card : ℂ) * χ (rep C) := by
    intro C
    have h1 : LinearMap.trace ℂ V (K C) = ω C * (d : ℂ) := by
      rw [hω_eq C, map_smul, LinearMap.trace_id]; simp [d, smul_eq_mul]
    have h2 : LinearMap.trace ℂ V (K C) = ((S C).card : ℂ) * χ (rep C) := by
      dsimp [K]
      rw [map_sum]
      calc ∑ g ∈ S C, χ g
        _ = ∑ _g ∈ S C, χ (rep C) := Finset.sum_congr rfl fun g hg => hχ_const C g hg
        _ = ((S C).card : ℂ) * χ (rep C) := by simp
    exact h1.symm.trans h2
  let mult : ConjClasses G → ConjClasses G → ConjClasses G → ℕ := fun C₁ C₂ C₃ =>
    ((S C₁ ×ˢ S C₂).filter fun p => p.1 * p.2 = rep C₃).card
  have hmult_inv : ∀ C₁ C₂ C₃ : ConjClasses G, ∀ z ∈ S C₃,
      ((S C₁ ×ˢ S C₂).filter fun p => p.1 * p.2 = z).card = mult C₁ C₂ C₃ := by
    intro C₁ C₂ C₃ z hz
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨h, hh⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp ((hrep C₃).trans hz.symm))
    refine Finset.card_bij (fun p _ => (h⁻¹ * p.1 * h, h⁻¹ * p.2 * h)) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, S, Finset.mem_filter,
        Finset.mem_univ, true_and] at hp ⊢
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [← hp.1.1, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]; exact ⟨h, by group⟩
      · rw [← hp.1.2, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]; exact ⟨h, by group⟩
      · have hprod : h⁻¹ * x * h * (h⁻¹ * y * h) = h⁻¹ * (x * y) * h := by group
        rw [hprod, hp.2, ← hh]
        group
    · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp heq
      ext
      · have := congrArg (fun u => h * u * h⁻¹) h1; simpa [mul_assoc] using this
      · have := congrArg (fun u => h * u * h⁻¹) h2; simpa [mul_assoc] using this
    · rintro ⟨x, y⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, S, Finset.mem_filter,
        Finset.mem_univ, true_and] at hp
      refine ⟨(h * x * h⁻¹, h * y * h⁻¹), ?_, by ext <;> group⟩
      simp only [Finset.mem_filter, Finset.mem_product, S, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [← hp.1.1, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]; exact ⟨h⁻¹, by group⟩
      · rw [← hp.1.2, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]; exact ⟨h⁻¹, by group⟩
      · have hprod : h * x * h⁻¹ * (h * y * h⁻¹) = h * (x * y) * h⁻¹ := by group
        rw [hprod, hp.2, hh]
  have hK_mul : ∀ C₁ C₂ : ConjClasses G,
      (K C₁).comp (K C₂) = ∑ C₃ : ConjClasses G, (mult C₁ C₂ C₃ : ℂ) • K C₃ := by
    intro C₁ C₂
    ext v0
    simp only [K, LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply, map_sum,
      LinearMap.smul_apply]
    have h1 : (∑ y ∈ S C₂, ∑ x ∈ S C₁, ρ x (ρ y v0)) =
        ∑ p ∈ S C₁ ×ˢ S C₂, ρ (p.1 * p.2) v0 := by
      rw [Finset.sum_comm, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [← Module.End.mul_apply, ← ρ.map_mul]
    have h2 : (∑ p ∈ S C₁ ×ˢ S C₂, ρ (p.1 * p.2) v0) =
        ∑ C₃ : ConjClasses G, ∑ z ∈ S C₃,
          ((S C₁ ×ˢ S C₂).filter fun p => p.1 * p.2 = z).card • ρ z v0 := by
      rw [← Finset.sum_fiberwise (S C₁ ×ˢ S C₂) (fun p => p.1 * p.2)]
      have hpart : ∀ s : G → V, (∑ z : G, s z) = ∑ C₃ : ConjClasses G, ∑ z ∈ S C₃, s z := by
        intro s
        symm
        calc (∑ C₃ : ConjClasses G, ∑ z ∈ S C₃, s z)
          _ = ∑ z ∈ Finset.univ.biUnion S, s z := by
              rw [Finset.sum_biUnion]
              intro C _ D _ hCD
              rw [Function.onFun, Finset.disjoint_left]
              intro z hz1 hz2
              simp only [S, Finset.mem_filter] at hz1 hz2
              exact hCD (hz1.2.symm.trans hz2.2)
          _ = ∑ z : G, s z := by
              congr 1; ext z; simp [S]
      rw [hpart (fun z => ∑ p ∈ (S C₁ ×ˢ S C₂).filter (fun p => p.1 * p.2 = z), ρ (p.1 * p.2) v0)]
      refine Finset.sum_congr rfl fun C₃ _ => Finset.sum_congr rfl fun z _ => ?_
      have hc : (∑ p ∈ (S C₁ ×ˢ S C₂).filter (fun p => p.1 * p.2 = z), ρ (p.1 * p.2) v0) =
          ∑ _p ∈ (S C₁ ×ˢ S C₂).filter (fun p => p.1 * p.2 = z), ρ z v0 :=
        Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
      rw [hc, Finset.sum_const]
    calc (∑ y ∈ S C₂, ∑ x ∈ S C₁, ρ x (ρ y v0))
      _ = ∑ p ∈ S C₁ ×ˢ S C₂, ρ (p.1 * p.2) v0 := h1
      _ = ∑ C₃ : ConjClasses G, ∑ z ∈ S C₃,
          ((S C₁ ×ˢ S C₂).filter fun p => p.1 * p.2 = z).card • ρ z v0 := h2
      _ = ∑ C₃ : ConjClasses G, (mult C₁ C₂ C₃ : ℂ) • ∑ z ∈ S C₃, ρ z v0 := by
          refine Finset.sum_congr rfl fun C₃ _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun z hz => ?_
          rw [hmult_inv C₁ C₂ C₃ z hz, ← Nat.cast_smul_eq_nsmul ℂ]
  have hω_mul : ∀ C₁ C₂ : ConjClasses G,
      ω C₁ * ω C₂ = ∑ C₃ : ConjClasses G, (mult C₁ C₂ C₃ : ℂ) * ω C₃ := by
    intro C₁ C₂
    have h := hK_mul C₁ C₂
    rw [hω_eq C₁, hω_eq C₂] at h
    simp_rw [hω_eq] at h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have happly := congrArg (fun f : V →ₗ[ℂ] V => f v) h
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      smul_smul, ← Finset.sum_smul] at happly
    exact smul_left_injective ℂ hv happly
  have hω_ne : ω ≠ 0 := by
    let C0 := ConjClasses.mk (1 : G)
    have hS0 : S C0 = {1} := by
      ext g
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, C0]
      constructor
      · intro hg
        obtain ⟨h, hh⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hg.symm)
        simpa using hh.symm
      · rintro rfl; rfl
    have hK0 : K C0 = LinearMap.id := by
      simp only [K, hS0, Finset.sum_singleton, map_one]; rfl
    have h1 : ω C0 = 1 := by
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have happly := congrArg (fun f : V →ₗ[ℂ] V => f v) ((hω_eq C0).symm.trans hK0)
      simpa using smul_left_injective ℂ hv (by simpa using happly)
    intro hzero
    have := congrFun hzero C0
    rw [h1] at this
    exact one_ne_zero this
  have hω_int : ∀ C₁ : ConjClasses G, IsIntegral ℤ (ω C₁) := by
    intro C₁
    let M : Matrix (ConjClasses G) (ConjClasses G) ℤ := fun C₂ C₃ => (mult C₁ C₂ C₃ : ℤ)
    have hM_mul : (M.map (Int.castRingHom ℂ)).mulVec ω = ω C₁ • ω := by
      ext C₂
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, Pi.smul_apply, smul_eq_mul]
      exact (hω_mul C₁ C₂).symm
    have hroot : (M.map (Int.castRingHom ℂ)).charpoly.IsRoot (ω C₁) := by
      rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
      refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨ω, hω_ne, ?_⟩
      ext C₂
      simp only [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
      have h1 : ((Matrix.scalar (ConjClasses G) (ω C₁)).mulVec ω) C₂ = ω C₁ * ω C₂ := by
        simp [Matrix.mulVec_diagonal]
      have h2 : ((M.map (Int.castRingHom ℂ)).mulVec ω) C₂ = ω C₁ * ω C₂ :=
        congrFun hM_mul C₂
      rw [h1, h2]
    refine ⟨M.charpoly, M.charpoly_monic, ?_⟩
    rw [Polynomial.IsRoot.def] at hroot
    have hmap : (M.map (Int.castRingHom ℂ)).charpoly = M.charpoly.map (Int.castRingHom ℂ) := by
      rw [Matrix.charpoly_map]
    rw [hmap, Polynomial.eval_map] at hroot
    exact hroot
  have hχ_int : ∀ g : G, IsIntegral ℤ (χ g) := by
    intro g
    refine trace_isIntegral_of_pow_eq_one n hn_pos d V rfl (ρ g) ?_
    rw [← ρ.map_pow, pow_card_eq_one, map_one]
  have hsum_int : IsIntegral ℤ (∑ C : ConjClasses G, ω C * χ (rep C)⁻¹) := by
    refine Finset.sum_induction (fun C => ω C * χ (rep C)⁻¹) (IsIntegral ℤ)
      (fun _ _ ha hb => ha.add hb) isIntegral_zero fun C _ => (hω_int C).mul (hχ_int (rep C)⁻¹)
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hsum_eq : (∑ C : ConjClasses G, ω C * χ (rep C)⁻¹) = (n : ℂ) / (d : ℂ) := by
    have h1 : ∀ C : ConjClasses G, ω C * χ (rep C)⁻¹ =
        ((∑ g ∈ S C, χ g * χ g⁻¹) / (d : ℂ)) := by
      intro C
      have hωd := hω_tr C
      have hω_div : ω C = ((S C).card : ℂ) * χ (rep C) / (d : ℂ) := by
        field_simp [hd_ne] at hωd ⊢; linear_combination hωd
      rw [hω_div]
      have hinv : ∀ g ∈ S C, χ g * χ g⁻¹ = χ (rep C) * χ (rep C)⁻¹ := by
        intro g hg
        have hg1 := hχ_const C g hg
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        obtain ⟨h, hh⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp ((hrep C).trans hg.symm))
        have hginv : g⁻¹ = h * (rep C)⁻¹ * h⁻¹ := by
          rw [← hh]; group
        have hg2 : χ g⁻¹ = χ (rep C)⁻¹ := by rw [hginv, hχ_conj]
        rw [hg1, hg2]
      have hsumC : (∑ g ∈ S C, χ g * χ g⁻¹) = ((S C).card : ℂ) * (χ (rep C) * χ (rep C)⁻¹) := by
        calc ∑ g ∈ S C, χ g * χ g⁻¹
          _ = ∑ _g ∈ S C, (χ (rep C) * χ (rep C)⁻¹) := Finset.sum_congr rfl hinv
          _ = ((S C).card : ℂ) * (χ (rep C) * χ (rep C)⁻¹) := by simp
      rw [hsumC]
      ring
    simp_rw [h1, ← Finset.sum_div]
    congr 1
    have hpart : (∑ C : ConjClasses G, ∑ g ∈ S C, χ g * χ g⁻¹) = ∑ g : G, χ g * χ g⁻¹ := by
      calc (∑ C : ConjClasses G, ∑ g ∈ S C, χ g * χ g⁻¹)
        _ = ∑ g ∈ Finset.univ.biUnion S, χ g * χ g⁻¹ := by
            rw [Finset.sum_biUnion]
            intro C _ D _ hCD
            rw [Function.onFun, Finset.disjoint_left]
            intro z hz1 hz2
            simp only [S, Finset.mem_filter] at hz1 hz2
            exact hCD (hz1.2.symm.trans hz2.2)
        _ = ∑ g : G, χ g * χ g⁻¹ := by
            congr 1; ext z; simp [S]
    rw [hpart]
    exact sum_char_mul_char_inv ρ
  rw [hsum_eq] at hsum_int
  have hq_int : IsIntegral ℤ ((n : ℚ) / (d : ℚ)) := by
    obtain ⟨p, hp_monic, hp_eval⟩ := hsum_int
    refine ⟨p, hp_monic, ?_⟩
    apply Rat.cast_injective (α := ℂ)
    rw [Rat.cast_zero, ← hp_eval]
    have hhom := Polynomial.hom_eval₂ p (algebraMap ℤ ℚ) (algebraMap ℚ ℂ) ((n : ℚ) / (d : ℚ))
    have hcomp' : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by
      ext z; simp
    have hcast : (algebraMap ℚ ℂ) ((n : ℚ) / (d : ℚ)) = (n : ℂ) / (d : ℂ) := by
      simp
    have hhom' : (algebraMap ℚ ℂ) (Polynomial.eval₂ (algebraMap ℤ ℚ) ((n : ℚ) / (d : ℚ)) p) =
        Polynomial.eval₂ (algebraMap ℤ ℂ) ((n : ℂ) / (d : ℂ)) p := by
      calc (algebraMap ℚ ℂ) (Polynomial.eval₂ (algebraMap ℤ ℚ) ((n : ℚ) / (d : ℚ)) p)
        _ = Polynomial.eval₂ ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) ((algebraMap ℚ ℂ) ((n : ℚ) / (d : ℚ))) p := hhom
        _ = Polynomial.eval₂ (Int.castRingHom ℂ) ((n : ℂ) / (d : ℂ)) p := by rw [hcomp', hcast]
    simpa using hhom'
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
  simp only [eq_intCast] at hz
  have hz_eq : z * (d : ℤ) = (n : ℤ) := by
    have hq : (z : ℚ) * (d : ℚ) = (n : ℚ) := by
      rw [hz]
      have hd_q : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      field_simp [hd_q]
    exact_mod_cast hq
  have hdvd_int : (d : ℤ) ∣ (n : ℤ) := ⟨z, by linarith⟩
  exact Int.natCast_dvd_natCast.mp hdvd_int

/-- Key subspace bound: `#{g | ρ g v ∈ W} ≤ (|G| / dim V) * dim W`. -/
lemma card_in_subspace_le [hρ : ρ.IsIrreducible] (v : V) (hv : v ≠ 0) (W : Submodule ℂ V) :
    {g : G | ρ g v ∈ W}.ncard ≤
      (Fintype.card G / Module.finrank ℂ V) * Module.finrank ℂ W := by
  classical
  have : Nontrivial V := ⟨⟨v, 0, hv⟩⟩
  set d := Module.finrank ℂ V
  set r := Module.finrank ℂ W
  set n := Fintype.card G
  have hd_pos : 0 < d := Module.finrank_pos
  have hdvd : d ∣ n := finrank_dvd_card ρ
  set k := n / d
  have hkd : k * d = n := Nat.div_mul_cancel hdvd
  obtain ⟨f, _, hf_ortho, hf_span⟩ := exists_orthonormal_basis_submodule ρ d ⊤ (finrank_top ℂ V)
  obtain ⟨e, he_mem, he_ortho, he_span⟩ := exists_orthonormal_basis_submodule ρ r W rfl
  let T : V →ₗ[ℂ] V :=
    { toFun := fun x => ∑ g : G, ip ρ (ρ g v) x • ρ g v
      map_add' := fun x y => by simp_rw [ip_add_right, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [RingHom.id_apply, ip_smul_right, mul_smul] }
  have hT_comm : ∀ h : G, T.comp (ρ h) = (ρ h).comp T := by
    intro h
    ext x
    simp only [T, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
    have h1 : ∀ g : G, ip ρ (ρ g v) (ρ h x) • ρ g v =
        ip ρ (ρ (h⁻¹ * g) v) x • ρ h (ρ (h⁻¹ * g) v) := by
      intro g
      rw [(ip_invariant ρ h⁻¹ _ _).symm]
      have hg1 : ρ h⁻¹ (ρ g v) = ρ (h⁻¹ * g) v := by
        rw [← Module.End.mul_apply, ← ρ.map_mul]
      have hx1 : ρ h⁻¹ (ρ h x) = x := by
        rw [← Module.End.mul_apply, ← ρ.map_mul, inv_mul_cancel, map_one]; rfl
      have hb1 : ρ g v = ρ h (ρ (h⁻¹ * g) v) := by
        rw [← Module.End.mul_apply, ← ρ.map_mul, mul_inv_cancel_left]
      rw [hg1, hx1, hb1]
    simp_rw [h1]
    exact Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun _ => rfl
  obtain ⟨c, hc⟩ := schur_scalar ρ T hT_comm
  have hc_tr1 : LinearMap.trace ℂ V T = c * (d : ℂ) := by
    rw [hc, map_smul, LinearMap.trace_id]; simp [d, smul_eq_mul]
  have hc_tr2 : LinearMap.trace ℂ V T = (n : ℂ) * ip ρ v v := by
    rw [trace_eq_sum_ip ρ f hf_ortho hf_span T]
    change (∑ i : Fin d, ip ρ (f i) (∑ g : G, ip ρ (ρ g v) (f i) • ρ g v)) = _
    simp_rw [ip_sum_right, ip_smul_right]
    rw [Finset.sum_comm]
    have h1 : ∀ g : G, (∑ i : Fin d, ip ρ (ρ g v) (f i) * ip ρ (f i) (ρ g v)) = ip ρ v v := by
      intro g
      rw [← ortho_parseval ρ f hf_ortho (ρ g v) (hf_span.symm ▸ Submodule.mem_top)]
      exact ip_invariant ρ g v v
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hc_val : c = (k : ℂ) * ip ρ v v := by
    have h1 := hc_tr1.symm.trans hc_tr2
    have hnk : (n : ℂ) = (k : ℂ) * (d : ℂ) := by exact_mod_cast hkd.symm
    rw [hnk] at h1
    exact mul_right_cancel₀ hd_ne (by linear_combination h1)
  have hsum_e_lhs : (∑ i : Fin r, (ip ρ (e i) (T (e i))).re) =
      (k : ℝ) * (r : ℝ) * (ip ρ v v).re := by
    have h1 : ∀ i : Fin r, ip ρ (e i) (T (e i)) = (k : ℂ) * ip ρ v v := by
      intro i
      rw [hc, LinearMap.smul_apply, LinearMap.id_apply, ip_smul_right, he_ortho i i, if_pos rfl,
        mul_one, hc_val]
    simp_rw [h1]
    have hre : ((k : ℂ) * ip ρ v v).re = (k : ℝ) * (ip ρ v v).re := by
      rw [Complex.mul_re]; simp
    simp [hre]
    ring
  have hsum_e_rhs : (∑ i : Fin r, (ip ρ (e i) (T (e i))).re) =
      ∑ g : G, ∑ i : Fin r, Complex.normSq (ip ρ (e i) (ρ g v)) := by
    have h1 : ∀ i : Fin r, ip ρ (e i) (T (e i)) =
        ∑ g : G, (Complex.normSq (ip ρ (e i) (ρ g v)) : ℂ) := by
      intro i
      change ip ρ (e i) (∑ g : G, ip ρ (ρ g v) (e i) • ρ g v) = _
      rw [ip_sum_right]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [ip_smul_right, ip_conj_symm ρ (e i) (ρ g v), mul_comm, Complex.mul_conj]
    simp_rw [h1, Complex.re_sum, Complex.ofReal_re]
    exact Finset.sum_comm
  let S_W := Finset.univ.filter fun g : G => ρ g v ∈ W
  have hncard_eq : {g : G | ρ g v ∈ W}.ncard = S_W.card := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1; ext g; simp [S_W]
  rw [hncard_eq]
  have hbound_real : (S_W.card : ℝ) * (ip ρ v v).re ≤ (k : ℝ) * (r : ℝ) * (ip ρ v v).re := by
    rw [← hsum_e_lhs, hsum_e_rhs]
    calc (S_W.card : ℝ) * (ip ρ v v).re
      _ = ∑ _g ∈ S_W, (ip ρ v v).re := by simp
      _ = ∑ g ∈ S_W, ∑ i : Fin r, Complex.normSq (ip ρ (e i) (ρ g v)) := by
          refine Finset.sum_congr rfl fun g hg => ?_
          have hmem : ρ g v ∈ Submodule.span ℂ (Set.range e) := by
            rw [he_span]; exact (Finset.mem_filter.mp hg).2
          have hpar := ortho_parseval ρ e he_ortho (ρ g v) hmem
          have hpar' : ip ρ (ρ g v) (ρ g v) = ∑ i : Fin r, (Complex.normSq (ip ρ (e i) (ρ g v)) : ℂ) := by
            rw [hpar]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [ip_conj_symm ρ (e i) (ρ g v), mul_comm, Complex.mul_conj]
          have hre := congrArg Complex.re hpar'
          rw [Complex.re_sum] at hre
          simpa [ip_invariant ρ g v v] using hre
      _ ≤ ∑ g : G, ∑ i : Fin r, Complex.normSq (ip ρ (e i) (ρ g v)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun g _ _ => ?_
          exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hv_pos : 0 < (ip ρ v v).re := ip_self_re_pos ρ hv
  have hcard_real : (S_W.card : ℝ) ≤ ((k * r : ℕ) : ℝ) := by
    have h := le_of_mul_le_mul_right hbound_real hv_pos
    simpa [Nat.cast_mul] using h
  exact_mod_cast hcard_real

end SchurAndDvd

end RepTheory

section MatroidPartition

variable {G V : Type} [Fintype G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Exchangeability preserves linear independence and span. -/
lemma linearIndepOn_exchange {f : G → V} {I : Set G} (hI : LinearIndepOn ℂ f I)
    {x : G} (hx : f x ∈ Submodule.span ℂ (f '' I)) :
    f x ∈ Submodule.span ℂ (f '' {y ∈ I | LinearIndepOn ℂ f (insert x (I \ {y}))}) := by
  classical
  have hI_fin : I.Finite := Set.toFinite I
  let s : Finset G := hI_fin.toFinset
  have him_s : f '' I = Set.range (fun y : s => f y.1) := by
    ext v0; simp [s]
  have hx_mem : f x ∈ Submodule.span ℂ (Set.range (fun y : s => f y.1)) := by
    rw [← him_s]; exact hx
  obtain ⟨α, hα_supp, hα_sum⟩ : ∃ α : G → ℂ, (∀ y, α y ≠ 0 → y ∈ s) ∧ ∑ y ∈ s, α y • f y = f x := by
    obtain ⟨g, hg⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx_mem
    refine ⟨fun y => if hy : y ∈ s then g ⟨y, hy⟩ else 0, fun y hy => ?_, ?_⟩
    · by_contra hnot
      simp [hnot] at hy
    · have hsum_sub : ∑ y ∈ s, (if hy : y ∈ s then g ⟨y, hy⟩ else 0) • f y =
          ∑ y : s, g y • f y.1 := by
        rw [← Finset.sum_coe_sort s]
        refine Finset.sum_congr rfl fun y _ => by simp
      rw [hsum_sub]
      simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hg
  let s' := s.filter fun y => α y ≠ 0
  have hsum_s' : ∑ y ∈ s', α y • f y = f x := by
    rw [← hα_sum, ← Finset.sum_filter_add_sum_filter_not s (fun y => α y ≠ 0)]
    have hz : (∑ y ∈ s.filter (fun y => ¬ α y ≠ 0), α y • f y) = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      simp only [Finset.mem_filter, not_not] at hy
      rw [hy.2, zero_smul]
    rw [hz, add_zero]
  rw [← hsum_s']
  refine Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ ?_
  refine Submodule.subset_span ⟨y, ⟨?_, ?_⟩, rfl⟩
  · exact hI_fin.mem_toFinset.mp (Finset.mem_filter.mp hy).1
  · have hyI : y ∈ I := hI_fin.mem_toFinset.mp (Finset.mem_filter.mp hy).1
    have hαy : α y ≠ 0 := (Finset.mem_filter.mp hy).2
    by_cases hx_in : x ∈ I \ {y}
    · rw [Set.insert_eq_of_mem hx_in]
      exact hI.mono Set.sdiff_subset
    · rw [linearIndepOn_insert hx_in]
      refine ⟨hI.mono Set.sdiff_subset, ?_⟩
      intro hx_span
      have him_erase : f '' (I \ {y}) = Set.range (fun z : ↑(s.erase y) => f z.1) := by
        ext v0; simp [s, and_comm]
      have hx_span' : f x ∈ Submodule.span ℂ (Set.range (fun z : ↑(s.erase y) => f z.1)) := by
        rw [← him_erase]; exact hx_span
      obtain ⟨β, hβ_sum⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx_span'
      let β' : G → ℂ := fun z => if hz : z ∈ s.erase y then β ⟨z, hz⟩ else 0
      have hdiff : (∑ z ∈ s, (α z - β' z) • f z) = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, hα_sum]
        have hβ' : (∑ z ∈ s, β' z • f z) = f x := by
          have hsub : s.erase y ⊆ s := Finset.erase_subset _ _
          rw [← Finset.sum_filter_add_sum_filter_not s (fun z => z ∈ s.erase y)]
          have h1 : (∑ z ∈ s.filter (fun z => ¬ z ∈ s.erase y), β' z • f z) = 0 := by
            refine Finset.sum_eq_zero fun z hz => ?_
            simp only [Finset.mem_filter] at hz
            dsimp only [β']
            rw [dif_neg hz.2, zero_smul]
          have h2 : s.filter (fun z => z ∈ s.erase y) = s.erase y := by
            ext z; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hsub h
          rw [h1, add_zero, h2, ← Finset.sum_coe_sort (s.erase y)]
          have h3 : (∑ z : ↑(s.erase y), β' z.1 • f z.1) = ∑ z : ↑(s.erase y), β z • f z.1 :=
            Finset.sum_congr rfl fun z _ => by dsimp only [β']; rw [dif_pos z.2]
          rw [h3]
          simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hβ_sum
        rw [hβ', sub_self]
      have hzero_coeff : α y - β' y = 0 := by
        have hli_s : LinearIndependent ℂ (fun z : s => f z) :=
          hI.mono (by intro z hz; exact hI_fin.mem_toFinset.mp hz)
        have hsum_subtype : (∑ z : s, (α z.1 - β' z.1) • f z.1) = 0 := by
          rw [Finset.sum_coe_sort s (fun z => (α z - β' z) • f z)]
          exact hdiff
        have := Fintype.linearIndependent_iff.mp hli_s _ hsum_subtype ⟨y, hI_fin.mem_toFinset.mpr hyI⟩
        simpa using this
      have hβy0 : β' y = 0 := by simp [β']
      rw [hβy0, sub_zero] at hzero_coeff
      exact hαy hzero_coeff

lemma mem_span_of_not_linearIndepOn_insert {f : G → V} {I : Set G} (hI : LinearIndepOn ℂ f I)
    {x : G} (hx : x ∉ I) (hnot : ¬ LinearIndepOn ℂ f (insert x I)) :
    f x ∈ Submodule.span ℂ (f '' I) := by
  by_contra hmem
  exact hnot ((linearIndepOn_insert hx).mpr ⟨hI, hmem⟩)

/-- Augmenting-path matroid partition theorem for complex vector spaces. -/
theorem matroid_partition (f : G → V) (k : ℕ) (hk : 0 < k)
    (hkd : k * Module.finrank ℂ V = Fintype.card G)
    (hbound : ∀ W : Submodule ℂ V, {g : G | f g ∈ W}.ncard ≤ k * Module.finrank ℂ W) :
    ∃ c : G → Fin k, ∀ j : Fin k,
      LinearIndepOn ℂ f {g | c g = j} ∧
      Submodule.span ℂ (f '' {g | c g = j}) = ⊤ := by
  classical
  let Valid (c : G → Option (Fin k)) : Prop :=
    ∀ j : Fin k, LinearIndepOn ℂ f {g | c g = some j}
  let score (c : G → Option (Fin k)) : ℕ :=
    (Finset.univ.filter fun g : G => (c g).isSome).card
  let Cands : Finset (G → Option (Fin k)) := Finset.univ.filter Valid
  have hCands_ne : Cands.Nonempty := by
    refine ⟨fun _ => none, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩⟩
    have hemp : {g : G | (none : Option (Fin k)) = some j} = ∅ := by
      ext g; simp
    rw [hemp]
    exact linearIndepOn_empty ℂ f
  obtain ⟨c_max, hc_max_mem, hc_max_le⟩ := Cands.exists_max_image score hCands_ne
  set M := score c_max
  have hM_eq : M = Fintype.card G := by
    by_contra hM_lt
    let I (c : G → Option (Fin k)) (j : Fin k) : Set G := {g | c g = some j}
    let W (c : G → Option (Fin k)) (j : Fin k) : Submodule ℂ V := Submodule.span ℂ (f '' I c j)
    let Exch (c : G → Option (Fin k)) (j : Fin k) (x y : G) : Prop :=
      c x ≠ some j ∧ y ∈ I c j ∧ LinearIndepOn ℂ f (insert x (I c j \ {y}))
    let Step (c : G → Option (Fin k)) (x y : G) : Prop :=
      ∃ j : Fin k, Exch c j x y
    have hex_path : ∃ c : G → Option (Fin k), Valid c ∧ score c = M ∧
        ∃ g0 : G, c g0 = none ∧ ∃ xm : G, Relation.ReflTransGen (Step c) g0 xm ∧
          ∃ j_end : Fin k, f xm ∉ W c j_end := by
      have hc_valid : Valid c_max := (Finset.mem_filter.mp hc_max_mem).2
      have h_exists_none : ∃ g0 : G, c_max g0 = none := by
        have hlt : score c_max < Fintype.card G :=
          lt_of_le_of_ne (Finset.card_filter_le _ _) hM_lt
        rw [← Finset.card_univ (α := G)] at hlt
        obtain ⟨g0, _, hg0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        refine ⟨g0, ?_⟩
        cases hcg0 : c_max g0 with
        | none => rfl
        | some j => exfalso; apply hg0; simp [hcg0]
      obtain ⟨g0, hg0⟩ := h_exists_none
      refine ⟨c_max, hc_valid, rfl, g0, hg0, ?_⟩
      by_contra hno
      push Not at hno
      let R : Set G := {y | Relation.ReflTransGen (Step c_max) g0 y}
      let U : Submodule ℂ V := Submodule.span ℂ (f '' R)
      have hR_span : ∀ j : Fin k, U = Submodule.span ℂ (f '' (I c_max j ∩ R)) := by
        intro j
        apply le_antisymm
        · refine Submodule.span_le.mpr ?_
          rintro _ ⟨x, hxR, rfl⟩
          have hx_in_Wj : f x ∈ W c_max j := hno x hxR j
          by_cases hxj : c_max x = some j
          · exact Submodule.subset_span ⟨x, ⟨hxj, hxR⟩, rfl⟩
          · have h1 := linearIndepOn_exchange (hc_valid j) hx_in_Wj
            refine Submodule.span_mono ?_ h1
            rintro _ ⟨y, ⟨hyI, hyLI⟩, rfl⟩
            refine ⟨y, ⟨hyI, Relation.ReflTransGen.tail hxR ⟨j, hxj, hyI, hyLI⟩⟩, rfl⟩
        · exact Submodule.span_mono (Set.image_mono Set.inter_subset_right)
      have hfin_le : ∀ j : Fin k, Module.finrank ℂ U ≤
          (Finset.univ.filter fun g : G => g ∈ I c_max j ∩ R).card := by
        intro j
        rw [hR_span j]
        let s : Finset G := Finset.univ.filter fun g : G => g ∈ I c_max j ∩ R
        have hli : LinearIndependent ℂ (fun g : s => f g.1) :=
          (hc_valid j).mono (by intro g hg; exact ((Finset.mem_filter.mp hg).2).1)
        have hsub : (f '' (I c_max j ∩ R)) = Set.range (fun g : s => f g.1) := by
          ext v0; simp [s, Set.mem_image]
        rw [hsub, finrank_span_eq_card hli, Fintype.card_coe]
      have hsum_le : k * Module.finrank ℂ U ≤
          (Finset.univ.filter fun g : G => g ∈ R ∧ (c_max g).isSome).card := by
        calc k * Module.finrank ℂ U
          _ = ∑ _j : Fin k, Module.finrank ℂ U := by simp
          _ ≤ ∑ j : Fin k, (Finset.univ.filter fun g : G => g ∈ I c_max j ∩ R).card :=
              Finset.sum_le_sum fun j _ => hfin_le j
          _ = (Finset.univ.filter fun g : G => g ∈ R ∧ (c_max g).isSome).card := by
              rw [← Finset.card_biUnion]
              · congr 1; ext g
                simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter,
                  true_and, Set.mem_inter_iff, I, Option.isSome_iff_exists]
                constructor
                · rintro ⟨j, hj, hR⟩; exact ⟨hR, j, hj⟩
                · rintro ⟨hR, j, hj⟩; exact ⟨j, hj, hR⟩
              · intro j₁ _ j₂ _ h12
                rw [Function.onFun, Finset.disjoint_left]
                intro g hg1 hg2
                simp only [Finset.mem_filter, Set.mem_inter_iff, I] at hg1 hg2
                exact h12 (Option.some.inj (hg1.2.1.symm.trans hg2.2.1))
      have hstrict : (Finset.univ.filter fun g : G => g ∈ R ∧ (c_max g).isSome).card <
          (Finset.univ.filter fun g : G => g ∈ R).card := by
        refine Finset.card_lt_card ⟨fun g hg => ?_, ?_⟩
        · simp only [Finset.mem_filter] at hg ⊢; exact ⟨hg.1, hg.2.1⟩
        · rw [Finset.not_subset]
          refine ⟨g0, ?_, ?_⟩
          · simp [R, Relation.ReflTransGen.refl]
          · simp [hg0]
      have hR_le_U : (Finset.univ.filter fun g : G => g ∈ R).card ≤
          (Finset.univ.filter fun g : G => f g ∈ U).card := by
        refine Finset.card_le_card fun g hg => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        exact Submodule.subset_span ⟨g, hg, rfl⟩
      have hbound_U : (Finset.univ.filter fun g : G => f g ∈ U).card ≤ k * Module.finrank ℂ U := by
        simpa [Set.ncard_eq_toFinset_card'] using hbound U
      omega
    let HasLen (m : ℕ) : Prop :=
      ∃ (c : G → Option (Fin k)) (g0 : G) (L : List G) (j_end : Fin k),
        Valid c ∧ score c = M ∧ c g0 = none ∧ L.length = m ∧
        (∀ t : Fin L.length, Step c (if h : t.1 = 0 then g0 else L[t.1 - 1]) L[t.1]) ∧
        f (if h : L.length = 0 then g0 else L[L.length - 1]) ∉ W c j_end
    have hex_len : ∃ m : ℕ, HasLen m := by
      obtain ⟨c, hc_val, hc_sc, g0, hg0, xm, hrt, j_end, hj_end⟩ := hex_path
      obtain ⟨L, hL, hlast⟩ := reflTransGen_to_list (Step c) hrt
      exact ⟨L.length, c, g0, L, j_end, hc_val, hc_sc, hg0, rfl, hL, hlast ▸ hj_end⟩
    let m_min := Nat.find hex_len
    obtain ⟨c, g0, L, j_end, hc_val, hc_sc, hg0, hL_len, hL_steps, hj_end⟩ := Nat.find_spec hex_len
    cases m_cases : m_min with
    | zero =>
      have hL0 : L.length = 0 := hL_len.trans m_cases
      simp only [hL0, ↓reduceDIte] at hj_end
      let c' : G → Option (Fin k) := Function.update c g0 (some j_end)
      have hc'_val : Valid c' := by
        intro j
        change LinearIndepOn ℂ f (I c' j)
        by_cases hj : j = j_end
        · subst hj
          have hI' : I c' j = insert g0 (I c j) := by
            ext g
            simp only [I, c', Function.update_apply, Set.mem_insert_iff, Set.mem_ofPred_eq]
            by_cases hgg0 : g = g0
            · subst hgg0; simp [hg0]
            · simp [hgg0]
          rw [hI', linearIndepOn_insert (by simp [I, hg0])]
          exact ⟨hc_val j, hj_end⟩
        · have hI' : I c' j = I c j := by
            ext g
            simp only [I, c', Function.update_apply, Set.mem_ofPred_eq]
            by_cases hgg0 : g = g0
            · subst hgg0; simp [hg0, Ne.symm hj]
            · simp [hgg0]
          rw [hI']
          exact hc_val j
      have hc'_sc : score c' = M + 1 := by
        have h1 : (Finset.univ.filter fun g : G => (c' g).isSome) =
            insert g0 (Finset.univ.filter fun g : G => (c g).isSome) := by
          ext g
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            c', Function.update_apply]
          by_cases hgg0 : g = g0
          · subst hgg0; simp [hg0]
          · simp [hgg0]
        dsimp only [score]
        rw [h1, Finset.card_insert_of_notMem (by simp [hg0])]
        exact congrArg (· + 1) hc_sc
      have hle := hc_max_le c' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'_val⟩)
      omega
    | succ m' =>
      have hm_gt : 0 < L.length := by
        change L.length = m_min at hL_len
        omega
      obtain ⟨x1, Ltail, hL_cons⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hm_gt)
      have hLtail_len : Ltail.length = m' := by
        have := congrArg List.length hL_cons
        change L.length = m_min at hL_len
        rw [List.length_cons] at this
        omega
      have hx1_step := hL_steps ⟨0, hm_gt⟩
      simp only [↓reduceDIte] at hx1_step
      have hx1_eq : L[0]'hm_gt = x1 := by simp [hL_cons]
      change Step c g0 (L[0]'hm_gt) at hx1_step
      rw [hx1_eq] at hx1_step
      obtain ⟨j0, hj0_ne, hx1_in, hx1_li⟩ := hx1_step
      have hxg0_ne_x1 : g0 ≠ x1 := by
        intro h
        change c x1 = some j0 at hx1_in
        rw [← h, hg0] at hx1_in
        simp at hx1_in
      have hg0_mem_W : ∀ j : Fin k, f g0 ∈ W c j := by
        intro j
        by_contra hnot
        have hlen0 : HasLen 0 := ⟨c, g0, [], j, hc_val, hc_sc, hg0, rfl, fun t => Fin.elim0 t, by simpa using hnot⟩
        have hmin0 := Nat.find_min' hex_len hlen0
        change m_min ≤ 0 at hmin0
        omega
      let c' : G → Option (Fin k) := Function.update (Function.update c g0 (some j0)) x1 none
      have hc'_x1 : c' x1 = none := by simp [c']
      have hc'_g0 : c' g0 = some j0 := by simp [c', hxg0_ne_x1]
      have hc'_other : ∀ g : G, g ≠ g0 → g ≠ x1 → c' g = c g := fun g h1 h2 => by
        simp [c', h1, h2]
      have hI'_j0 : I c' j0 = insert g0 (I c j0 \ {x1}) := by
        ext g
        simp only [I, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        by_cases hgx1 : g = x1
        · subst hgx1; simp [hc'_x1, hxg0_ne_x1.symm]
        · by_cases hgg0 : g = g0
          · subst hgg0; simp [hc'_g0]
          · simp [hc'_other g hgg0 hgx1, hgg0, hgx1]
      have hI'_other : ∀ j : Fin k, j ≠ j0 → I c' j = I c j := by
        intro j hj
        ext g
        simp only [I, Set.mem_ofPred_eq]
        by_cases hgx1 : g = x1
        · subst hgx1
          have hx1' : c g = some j0 := hx1_in
          simp [hc'_x1, hx1', hj.symm]
        · by_cases hgg0 : g = g0
          · subst hgg0; simp [hc'_g0, hg0, hj.symm]
          · simp [hc'_other g hgg0 hgx1]
      have hc'_val : Valid c' := by
        intro j
        change LinearIndepOn ℂ f (I c' j)
        by_cases hj : j = j0
        · subst hj; rw [hI'_j0]; exact hx1_li
        · rw [hI'_other j hj]; exact hc_val j
      have hc'_sc : score c' = M := by
        have h1 : (Finset.univ.filter fun g : G => (c' g).isSome) =
            insert g0 ((Finset.univ.filter fun g : G => (c g).isSome).erase x1) := by
          ext g
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_erase]
          by_cases hgx1 : g = x1
          · subst hgx1
            have hx1' : c g = some j0 := hx1_in
            simp [hc'_x1, hxg0_ne_x1.symm, hx1']
          · by_cases hgg0 : g = g0
            · subst hgg0; simp [hc'_g0, hg0]
            · simp [hc'_other g hgg0 hgx1, hgg0, hgx1]
        dsimp only [score]
        rw [h1, Finset.card_insert_of_notMem (by simp [hg0, hxg0_ne_x1]),
          Finset.card_erase_of_mem (by simp [show c x1 = some j0 from hx1_in])]
        change (score c - 1) + 1 = M
        rw [hc_sc]
        have hpos : 0 < M := by
          rw [← hc_sc]; dsimp only [score]; rw [Finset.card_pos]
          exact ⟨x1, by simp [show c x1 = some j0 from hx1_in]⟩
        omega
      have h_no_shortcut : ∀ (t : Fin L.length), 1 ≤ t.1 → ¬ Step c g0 (L[t.1]'t.2) := by
        intro t ht hstep
        have ht2 := t.2
        let Lshort : List G := L.drop t.1
        have hLshort_len : Lshort.length = L.length - t.1 := List.length_drop
        have hLshort_lt : Lshort.length < m_min := by
          change L.length = m_min at hL_len
          omega
        have hLshort_steps : ∀ s : Fin Lshort.length,
            Step c (if h : s.1 = 0 then g0 else Lshort[s.1 - 1]) Lshort[s.1] := by
          intro s
          have hs2 := s.2
          have hs_eq : Lshort[s.1] = L[t.1 + s.1]'(by omega) := List.getElem_drop
          rw [hs_eq]
          by_cases hs0 : s.1 = 0
          · simp only [hs0, ↓reduceDIte, Nat.add_zero]
            exact hstep
          · have hprev_len : s.1 - 1 < (L.drop t.1).length := by
              have hlen : s.1 - 1 < Lshort.length := by omega
              exact hlen
            have hprev : (if h : s.1 = 0 then g0 else Lshort[s.1 - 1]) =
                L[t.1 + s.1 - 1]'(by omega) := by
              rw [dif_neg hs0]
              change (L.drop t.1)[s.1 - 1]'hprev_len = L[t.1 + s.1 - 1]'(by omega)
              rw [List.getElem_drop]
              congr 1; omega
            rw [hprev]
            have hstep_orig := hL_steps ⟨t.1 + s.1, by omega⟩
            have hne0 : t.1 + s.1 ≠ 0 := by omega
            rw [dif_neg hne0] at hstep_orig
            exact hstep_orig
        have hLshort_last : (if h : Lshort.length = 0 then g0 else Lshort[Lshort.length - 1]) =
            (if h : L.length = 0 then g0 else L[L.length - 1]) := by
          have hpos : 0 < Lshort.length := by omega
          rw [dif_neg hpos.ne', dif_neg hm_gt.ne']
          have hlast_len : Lshort.length - 1 < (L.drop t.1).length := by
            have hlen : Lshort.length - 1 < Lshort.length := by omega
            exact hlen
          change (L.drop t.1)[Lshort.length - 1]'hlast_len = L[L.length - 1]'_
          rw [List.getElem_drop]
          congr 1; omega
        have hlen_short : HasLen Lshort.length :=
          ⟨c, g0, Lshort, j_end, hc_val, hc_sc, hg0, rfl, hLshort_steps, hLshort_last ▸ hj_end⟩
        have hmin_s := Nat.find_min' hex_len hlen_short
        change m_min ≤ Lshort.length at hmin_s
        omega
      have h_tail_isSome : ∀ (t : Fin L.length), c (L[t.1]'t.2) ≠ none := by
        intro t hnone
        have ht2 := t.2
        let Lshort : List G := L.drop (t.1 + 1)
        have hLshort_len : Lshort.length = L.length - (t.1 + 1) := List.length_drop
        have hLshort_lt : Lshort.length < m_min := by
          change L.length = m_min at hL_len
          omega
        have hLshort_steps : ∀ s : Fin Lshort.length,
            Step c (if h : s.1 = 0 then L[t.1] else Lshort[s.1 - 1]) Lshort[s.1] := by
          intro s
          have hs2 := s.2
          have hs_eq : Lshort[s.1] = L[t.1 + 1 + s.1]'(by omega) := List.getElem_drop
          rw [hs_eq]
          have hstep_orig := hL_steps ⟨t.1 + 1 + s.1, by omega⟩
          have hne0 : t.1 + 1 + s.1 ≠ 0 := by omega
          rw [dif_neg hne0] at hstep_orig
          by_cases hs0 : s.1 = 0
          · simpa [hs0] using hstep_orig
          · have hprev_len : s.1 - 1 < (L.drop (t.1 + 1)).length := by
              have hlen : s.1 - 1 < Lshort.length := by omega
              exact hlen
            have hprev : (if h : s.1 = 0 then L[t.1] else Lshort[s.1 - 1]) =
                L[t.1 + 1 + s.1 - 1]'(by omega) := by
              rw [dif_neg hs0]
              change (L.drop (t.1 + 1))[s.1 - 1]'hprev_len = L[t.1 + 1 + s.1 - 1]'(by omega)
              rw [List.getElem_drop]
              congr 1; omega
            rw [hprev]
            exact hstep_orig
        have hLshort_last : (if h : Lshort.length = 0 then L[t.1] else Lshort[Lshort.length - 1]) =
            (if h : L.length = 0 then g0 else L[L.length - 1]) := by
          rw [dif_neg hm_gt.ne']
          by_cases h0 : Lshort.length = 0
          · rw [dif_pos h0]
            have hteq : t.1 = L.length - 1 := by omega
            congr 1
          · rw [dif_neg h0]
            have hlast_len : Lshort.length - 1 < (L.drop (t.1 + 1)).length := by
              have hlen : Lshort.length - 1 < Lshort.length := by omega
              exact hlen
            change (L.drop (t.1 + 1))[Lshort.length - 1]'hlast_len = L[L.length - 1]'_
            rw [List.getElem_drop]
            congr 1; omega
        have hlen_short : HasLen Lshort.length :=
          ⟨c, L[t.1]'t.2, Lshort, j_end, hc_val, hc_sc, hnone, rfl, hLshort_steps, hLshort_last ▸ hj_end⟩
        have hmin_s := Nat.find_min' hex_len hlen_short
        change m_min ≤ Lshort.length at hmin_s
        omega
      have htail_steps : ∀ s : Fin Ltail.length,
          Step c' (if h : s.1 = 0 then x1 else Ltail[s.1 - 1]) Ltail[s.1] := by
        intro s
        have hs2 := s.2
        have hlt_s1 : s.1 + 1 < L.length := by rw [hL_cons, List.length_cons]; omega
        have hs_orig := hL_steps ⟨s.1 + 1, hlt_s1⟩
        have hne0 : s.1 + 1 ≠ 0 := Nat.succ_ne_zero s.1
        rw [dif_neg hne0] at hs_orig
        have hprev_eq : L[s.1 + 1 - 1]'(by omega) = (if h : s.1 = 0 then x1 else Ltail[s.1 - 1]) := by
          by_cases hs0 : s.1 = 0
          · simp [hs0, hL_cons]
          · simp only [hs0, ↓reduceDIte, Nat.add_sub_cancel]
            have hL_s : L[s.1]'(by omega) = Ltail[s.1 - 1] := by
              have hlen_s : s.1 - 1 < Ltail.length := by omega
              have hlt_s : s.1 < L.length := by rw [hL_cons, List.length_cons]; omega
              calc L[s.1]'hlt_s
                _ = (x1 :: Ltail)[s.1]'(by rw [← hL_cons]; exact hlt_s) := by simp [hL_cons]
                _ = (x1 :: Ltail)[(s.1 - 1) + 1]'(by rw [List.length_cons]; omega) := by
                    congr 1; omega
                _ = Ltail[s.1 - 1]'hlen_s := List.getElem_cons_succ x1 Ltail (s.1 - 1) _
            exact hL_s
        have hcurr_eq : L[s.1 + 1]'hlt_s1 = Ltail[s.1] := by
          simp [hL_cons]
        change Step c (L[s.1 + 1 - 1]'(by omega)) (L[s.1 + 1]'hlt_s1) at hs_orig
        rw [hprev_eq, hcurr_eq] at hs_orig
        obtain ⟨jt, hjt_ne, hcurr_in, hjt_li⟩ := hs_orig
        refine ⟨jt, ?_⟩
        set prev := (if h : s.1 = 0 then x1 else Ltail[s.1 - 1])
        set curr := Ltail[s.1]
        have hcurr_ne_g0 : curr ≠ g0 := by
          intro h
          change c curr = some jt at hcurr_in
          rw [h, hg0] at hcurr_in
          simp at hcurr_in
        have hcurr_ne_x1 : curr ≠ x1 := by
          intro h
          have hstep_self : Step c g0 (L[s.1 + 1]'hlt_s1) := by
            rw [hcurr_eq, h]
            exact ⟨j0, hj0_ne, hx1_in, hx1_li⟩
          exact h_no_shortcut ⟨s.1 + 1, hlt_s1⟩ (Nat.succ_pos s.1) hstep_self
        have hprev_ne_g0 : prev ≠ g0 := by
          by_cases hs0 : s.1 = 0
          · simpa [prev, hs0] using hxg0_ne_x1.symm
          · have hlt_s : s.1 < L.length := by rw [hL_cons, List.length_cons]; omega
            have hpeq : prev = L[s.1]'hlt_s := by
              simp only [prev, dif_neg hs0]
              have hlen_s : s.1 - 1 < Ltail.length := by omega
              symm
              calc L[s.1]'hlt_s
                _ = (x1 :: Ltail)[s.1]'(by rw [← hL_cons]; exact hlt_s) := by simp [hL_cons]
                _ = (x1 :: Ltail)[(s.1 - 1) + 1]'(by rw [List.length_cons]; omega) := by
                    congr 1; omega
                _ = Ltail[s.1 - 1]'hlen_s := List.getElem_cons_succ x1 Ltail (s.1 - 1) _
            intro h
            have hnone := h_tail_isSome ⟨s.1, hlt_s⟩
            rw [← hpeq, h] at hnone
            exact hnone hg0
        by_cases hj : jt = j0
        · rw [hj] at hjt_ne hcurr_in hjt_li ⊢
          have hs_ne0 : s.1 ≠ 0 := by
            intro hs0
            have hprev_x1 : prev = x1 := by simp [prev, hs0]
            rw [hprev_x1] at hjt_ne
            exact hjt_ne hx1_in
          have hprev_ne_x1 : prev ≠ x1 := by
            intro h
            have hlt : s.1 < L.length := by rw [hL_cons, List.length_cons]; omega
            have hstep_self : Step c g0 (L[s.1]'hlt) := by
              have hL_s : L[s.1]'hlt = prev := by
                simp only [prev, dif_neg hs_ne0]
                have hlen_s : s.1 - 1 < Ltail.length := by omega
                calc L[s.1]'hlt
                  _ = (x1 :: Ltail)[s.1]'(by rw [← hL_cons]; exact hlt) := by simp [hL_cons]
                  _ = (x1 :: Ltail)[(s.1 - 1) + 1]'(by rw [List.length_cons]; omega) := by
                      congr 1; omega
                  _ = Ltail[s.1 - 1]'hlen_s := List.getElem_cons_succ x1 Ltail (s.1 - 1) _
              rw [hL_s, h]
              exact ⟨j0, hj0_ne, hx1_in, hx1_li⟩
            exact h_no_shortcut ⟨s.1, hlt⟩ (Nat.pos_of_ne_zero hs_ne0) hstep_self
          have hc'_prev : c' prev = c prev := hc'_other prev hprev_ne_g0 hprev_ne_x1
          have hcurr_in' : curr ∈ I c' j0 := by
            rw [hI'_j0]
            exact Set.mem_insert_of_mem _ ⟨hcurr_in, hcurr_ne_x1⟩
          refine ⟨hc'_prev ▸ hjt_ne, hcurr_in', ?_⟩
          have hno_edge : ¬ Exch c j0 g0 curr := by
            intro h
            apply h_no_shortcut ⟨s.1 + 1, hlt_s1⟩ (Nat.succ_pos s.1)
            rw [hcurr_eq]
            exact ⟨j0, h⟩
          have hnot_li : ¬ LinearIndepOn ℂ f (insert g0 (I c j0 \ {curr})) := by
            intro h
            exact hno_edge ⟨hj0_ne, hcurr_in, h⟩
          have hg0_not_mem : g0 ∉ I c j0 \ {curr} := by simp [I, hg0]
          have hg0_span : f g0 ∈ Submodule.span ℂ (f '' (I c j0 \ {curr})) :=
            mem_span_of_not_linearIndepOn_insert ((hc_val j0).mono Set.sdiff_subset) hg0_not_mem hnot_li
          have hsub_span : Submodule.span ℂ (f '' (I c' j0 \ {curr})) ≤
              Submodule.span ℂ (f '' (I c j0 \ {curr})) := by
            refine Submodule.span_le.mpr ?_
            rintro _ ⟨z, hz, rfl⟩
            rw [hI'_j0] at hz
            rcases hz with ⟨rfl | hz, hzne⟩
            · exact hg0_span
            · exact Submodule.subset_span ⟨z, ⟨hz.1, hzne⟩, rfl⟩
          have hprev_not_mem' : prev ∉ I c' j0 \ {curr} := by
            intro h
            have := h.1
            change c' prev = some j0 at this
            rw [hc'_prev] at this
            exact hjt_ne this
          rw [linearIndepOn_insert hprev_not_mem']
          refine ⟨(hc'_val j0).mono Set.sdiff_subset, ?_⟩
          intro hmem
          have hmem2 : f prev ∈ Submodule.span ℂ (f '' (I c j0 \ {curr})) := hsub_span hmem
          have hprev_not_mem : prev ∉ I c j0 \ {curr} := fun h => hjt_ne h.1
          have hli := (linearIndepOn_insert hprev_not_mem).mp hjt_li
          exact hli.2 hmem2
        · have hc'_prev_ne : c' prev ≠ some jt := by
            by_cases hpg0 : prev = g0
            · contradiction
            · by_cases hpx1 : prev = x1
              · rw [hpx1, hc'_x1]; simp
              · rw [hc'_other prev hpg0 hpx1]; exact hjt_ne
          have hcurr_in' : curr ∈ I c' jt := by rw [hI'_other jt hj]; exact hcurr_in
          have hli' : LinearIndepOn ℂ f (insert prev (I c' jt \ {curr})) := by
            rw [hI'_other jt hj]; exact hjt_li
          exact ⟨hc'_prev_ne, hcurr_in', hli'⟩
      have hj_end' : f (if h : Ltail.length = 0 then x1 else Ltail[Ltail.length - 1]) ∉ W c' j_end := by
        have hlast_eq : (if h : Ltail.length = 0 then x1 else Ltail[Ltail.length - 1]) =
            (if h : L.length = 0 then g0 else L[L.length - 1]) := by
          rw [dif_neg hm_gt.ne']
          by_cases h0 : Ltail.length = 0
          · rw [dif_pos h0]
            have hL1 : L.length = 1 := by rw [hL_cons, List.length_cons, h0]
            simp [hL_cons, h0]
          · rw [dif_neg h0]
            have hLgt1 : 1 < L.length := by
              rw [hL_cons, List.length_cons]; exact Nat.succ_lt_succ (Nat.pos_of_ne_zero h0)
            have hlen_last : Ltail.length - 1 < Ltail.length := by omega
            symm
            calc L[L.length - 1]'(by omega)
              _ = (x1 :: Ltail)[L.length - 1]'(by rw [← hL_cons]; omega) := by simp [hL_cons]
              _ = (x1 :: Ltail)[(Ltail.length - 1) + 1]'(by rw [List.length_cons]; omega) := by
                  congr 1; rw [hL_cons, List.length_cons]; omega
              _ = Ltail[Ltail.length - 1]'hlen_last := List.getElem_cons_succ x1 Ltail (Ltail.length - 1) _
        rw [hlast_eq]
        by_cases hj : j_end = j0
        · rw [hj] at hj_end ⊢
          have hW_le : W c' j0 ≤ W c j0 := by
            refine Submodule.span_le.mpr ?_
            rintro _ ⟨z, hz, rfl⟩
            rw [hI'_j0] at hz
            rcases hz with rfl | hz
            · exact hg0_mem_W j0
            · exact Submodule.subset_span ⟨z, hz.1, rfl⟩
          intro hmem
          exact hj_end (hW_le hmem)
        · have hW_eq : W c' j_end = W c j_end := by simp [W, hI'_other j_end hj]
          rw [hW_eq]
          exact hj_end
      have hlen' : HasLen m' :=
        ⟨c', x1, Ltail, j_end, hc'_val, hc'_sc, hc'_x1, hLtail_len, htail_steps, hj_end'⟩
      have hmin' := Nat.find_min' hex_len hlen'
      change m_min ≤ m' at hmin'
      omega
  have hsome : ∀ g : G, (c_max g).isSome := by
    have hcard_eq : (Finset.univ.filter fun g : G => (c_max g).isSome).card =
        (Finset.univ : Finset G).card := by
      simpa [score] using hM_eq
    intro g
    by_contra hnot
    have hlt : (Finset.univ.filter fun g : G => (c_max g).isSome).card <
        (Finset.univ : Finset G).card := by
      refine Finset.card_lt_card ⟨Finset.filter_subset _ _, Finset.not_subset.mpr ⟨g, Finset.mem_univ g, ?_⟩⟩
      simp [hnot]
    omega
  let c : G → Fin k := fun g => Option.get (c_max g) (hsome g)
  have hc_val : Valid c_max := (Finset.mem_filter.mp hc_max_mem).2
  have hI_eq : ∀ j : Fin k, {g : G | c g = j} = {g : G | c_max g = some j} := by
    intro j
    ext g
    simp only [Set.mem_ofPred_eq, c]
    constructor
    · intro h; rw [← h, Option.some_get]
    · intro h; exact Option.some.inj (by rw [Option.some_get, h])
  have hc_li : ∀ j : Fin k, LinearIndepOn ℂ f {g | c g = j} := fun j => by
    rw [hI_eq j]; exact hc_val j
  have hcard_le : ∀ j : Fin k, (Finset.univ.filter fun g : G => c g = j).card ≤ Module.finrank ℂ V := by
    intro j
    have hli : LinearIndependent ℂ (fun g : ↑(Finset.univ.filter fun g : G => c g = j) => f g) :=
      (hc_li j).mono (by intro g hg; simpa using hg)
    rw [← Fintype.card_coe]
    exact hli.fintype_card_le_finrank
  have hsum_eq : ∑ j : Fin k, (Finset.univ.filter fun g : G => c g = j).card =
      ∑ _j : Fin k, Module.finrank ℂ V := by
    calc ∑ j : Fin k, (Finset.univ.filter fun g : G => c g = j).card
      _ = (Finset.univ.biUnion fun j : Fin k => Finset.univ.filter fun g : G => c g = j).card := by
          rw [Finset.card_biUnion]
          intro j₁ _ j₂ _ h12
          rw [Function.onFun, Finset.disjoint_left]
          intro g hg1 hg2
          simp only [Finset.mem_filter] at hg1 hg2
          exact h12 (hg1.2.symm.trans hg2.2)
      _ = Fintype.card G := by
          congr 1; ext g; simp
      _ = k * Module.finrank ℂ V := hkd.symm
      _ = ∑ _j : Fin k, Module.finrank ℂ V := by simp
  have hcard_eq : ∀ j : Fin k, (Finset.univ.filter fun g : G => c g = j).card = Module.finrank ℂ V := by
    intro j
    exact (Finset.sum_eq_sum_iff_of_le (fun i _ => hcard_le i)).mp hsum_eq j (Finset.mem_univ j)
  refine ⟨c, fun j => ⟨hc_li j, ?_⟩⟩
  let sj := Finset.univ.filter fun g : G => c g = j
  have hli : LinearIndependent ℂ (fun g : sj => f g.1) :=
    (hc_li j).mono (by intro g hg; simpa [sj] using hg)
  have him : f '' {g | c g = j} = Set.range (fun g : sj => f g.1) := by
    ext v0; simp [sj]
  rw [him]
  exact Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_coe, hcard_eq j])

end MatroidPartition

end OMA.Mo253135

theorem OMA.solution : type_of% @OMA.S_mo_253135.main := by
  intro G V _ _ _ _ _ ρ _ v hv
  have : Nontrivial V := ⟨⟨v, 0, hv⟩⟩
  have hd_pos : 0 < Module.finrank ℂ V := Module.finrank_pos
  have hdvd : Module.finrank ℂ V ∣ Fintype.card G := OMA.Mo253135.finrank_dvd_card ρ
  have hk_pos : 0 < Fintype.card G / Module.finrank ℂ V :=
    Nat.div_pos (Nat.le_of_dvd Fintype.card_pos hdvd) hd_pos
  have hkd : (Fintype.card G / Module.finrank ℂ V) * Module.finrank ℂ V = Fintype.card G :=
    Nat.div_mul_cancel hdvd
  exact OMA.Mo253135.matroid_partition (fun g => ρ g v) (Fintype.card G / Module.finrank ℂ V)
    hk_pos hkd (OMA.Mo253135.card_in_subspace_le ρ v hv)
