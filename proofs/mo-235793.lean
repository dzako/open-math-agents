import OMAStatements.S_mo_235793
import Mathlib

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235793.main) := by
  classical
  intro h
  let Rs : Subalgebra ℚ ℚ[X] := Algebra.adjoin ℚ ((({X ^ 2, X ^ 3} : Finset ℚ[X])) : Set ℚ[X])
  haveI : IsNoetherianRing Rs := isNoetherianRing_of_fg (Subalgebra.fg_adjoin_finset _)
  have hc1 : ∀ x : Rs, (x : ℚ[X]).coeff 1 = 0 := by
    rintro ⟨x, hx⟩
    show x.coeff 1 = 0
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> simp [coeff_X_pow]
    | algebraMap r => simp [Polynomial.algebraMap_eq, coeff_C]
    | add x y _ _ hx hy => rw [coeff_add, hx, hy, add_zero]
    | mul x y _ _ hx hy =>
      rw [coeff_mul, Finset.Nat.antidiagonal_succ]
      simp [hx, hy]
  let φ : Rs →+* ℚ := (Polynomial.evalRingHom 0).comp (Rs.val : Rs →+* ℚ[X])
  let m : Ideal Rs := RingHom.ker φ
  have hmax : m.IsMaximal := RingHom.ker_isMaximal_of_surjective φ
    (fun c => ⟨algebraMap ℚ Rs c, by simp [φ]⟩)
  have hm_iff : ∀ x : Rs, x ∈ m ↔ (x : ℚ[X]).eval 0 = 0 := fun x => by
    simp [m, φ, RingHom.mem_ker]
  have hdvd : ∀ x ∈ m, X ^ 2 ∣ (x : ℚ[X]) := by
    intro x hx
    rw [X_pow_dvd_iff]
    intro d hd
    interval_cases d
    · rw [coeff_zero_eq_eval_zero]; exact (hm_iff x).1 hx
    · exact hc1 x
  let a : Rs := ⟨X ^ 2, Algebra.subset_adjoin (by simp)⟩
  let f : Rs := ⟨X ^ 3, Algebra.subset_adjoin (by simp)⟩
  let i : Rs →+* ℚ[X] := (Rs.val : Rs →+* ℚ[X])
  have hi : Function.Injective i := Subtype.val_injective
  have ha : a ∈ m := (hm_iff a).2 (by simp [a])
  have hf : f ∈ m := (hm_iff f).2 (by simp [f])
  have ha0 : a ≠ 0 := fun h0 => by
    have := congrArg Subtype.val h0
    simp [a] at this
  have hf0 : f ≠ 0 := fun h0 => by
    have := congrArg Subtype.val h0
    simp [f] at this
  have hfrac : ∀ x ∈ m, ∃ b : ℚ[X], i a * b = i x := by
    intro x hx
    obtain ⟨b, hb⟩ := hdvd x hx
    exact ⟨b, hb.symm⟩
  have hf1 : f ∈ m ^ 1 := by rw [pow_one]; exact hf
  have hf2 : f ∉ m ^ (1 + 1) := by
    intro hfm
    have hle : m ^ (1 + 1) ≤ Ideal.comap i (Ideal.span {X ^ 4}) := by
      rw [show 1 + 1 = 2 from rfl, pow_two, Ideal.mul_le]
      intro r hr s hs
      rw [Ideal.mem_comap, Ideal.mem_span_singleton, map_mul]
      obtain ⟨u, hu⟩ := hdvd r hr
      obtain ⟨w, hw⟩ := hdvd s hs
      refine ⟨u * w, ?_⟩
      rw [show i r = (r : ℚ[X]) from rfl, show i s = (s : ℚ[X]) from rfl, hu, hw]
      ring
    have h4 := hle hfm
    rw [Ideal.mem_comap, Ideal.mem_span_singleton] at h4
    have h3 := (X_pow_dvd_iff.1 h4) 3 (by norm_num)
    simp [i, f, coeff_X_pow] at h3
  have key := h Rs ℚ[X] i hi m hmax a f ha ha0 hf hf0 hfrac 1 hf1 hf2
  let a' : OMA.S_mo_235793.chart i m a :=
    ⟨i a, Subring.subset_closure (Or.inl ⟨a, rfl⟩)⟩
  let f' : OMA.S_mo_235793.chart i m a :=
    ⟨i f, Subring.subset_closure (Or.inl ⟨f, rfl⟩)⟩
  have key' : Ideal.span {f'} =
      OMA.S_mo_235793.saturation (Ideal.span {f'}) a' * (Ideal.span {a'}) ^ 1 := key
  let t : OMA.S_mo_235793.chart i m a :=
    ⟨X, Subring.subset_closure (Or.inr ⟨f, hf, by
      show (X ^ 2 : ℚ[X]) * X = X ^ 3
      ring⟩)⟩
  have hsat : (1 : OMA.S_mo_235793.chart i m a) ∈
      OMA.S_mo_235793.saturation (Ideal.span {f'}) a' := by
    show ∃ n : ℕ, a' ^ n * 1 ∈ Ideal.span {f'}
    refine ⟨2, ?_⟩
    rw [Ideal.mem_span_singleton']
    refine ⟨t, Subtype.ext ?_⟩
    show (X : ℚ[X]) * X ^ 3 = (X ^ 2) ^ 2 * 1
    ring
  have hmem : a' ∈ OMA.S_mo_235793.saturation (Ideal.span {f'}) a' *
      (Ideal.span {a'}) ^ 1 := by
    rw [pow_one]
    simpa using Ideal.mul_mem_mul hsat (Ideal.mem_span_singleton_self a')
  rw [← key'] at hmem
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hmem
  have hc' : (c : ℚ[X]) * X ^ 3 = X ^ 2 := congrArg Subtype.val hc
  have h2 := congrArg (fun p => Polynomial.coeff p 2) hc'
  simp only [coeff_mul_X_pow', coeff_X_pow] at h2
  norm_num at h2
