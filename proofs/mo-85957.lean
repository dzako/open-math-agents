import OMAStatements.S_mo_85957
import Mathlib

namespace OMA.H85957
open OMA.S_mo_85957

lemma cert_card (t h : ℕ) : Nat.card (Certificate t h) ≤ (t + 1) ^ h := by
  have hinj : Function.Injective (fun l : Certificate t h => fun k : Fin h => l.val[k.val]?) := by
    intro l1 l2 e
    apply Subtype.ext
    apply List.ext_getElem?
    intro k
    by_cases hk : k < h
    · exact congrFun e ⟨k, hk⟩
    · have h1 := l1.2
      have h2 := l2.2
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have := Nat.card_le_card_of_injective _ hinj
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_option] using this

lemma unitary_trace (d : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) (hU : U.conjTranspose * U = 1) :
    U.trace = (d : ℂ) ↔ U = 1 := by
  constructor
  · intro htr
    have hcol : ∀ j, ∑ k, Complex.normSq (U k j) = 1 := by
      intro j
      have e := congrFun (congrFun hU j) j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at e
      have e2 : ((∑ k, Complex.normSq (U k j) : ℝ) : ℂ) = 1 := by
        rw [← e]; push_cast
        apply Finset.sum_congr rfl; intro k _
        rw [Complex.normSq_eq_conj_mul_self]; rfl
      exact_mod_cast e2
    have hsplit : ∀ j, Complex.normSq (U j j) + ∑ k ∈ Finset.univ.erase j, Complex.normSq (U k j) = 1 := by
      intro j; rw [Finset.add_sum_erase _ (fun k => Complex.normSq (U k j)) (Finset.mem_univ j)]; exact hcol j
    have hrest : ∀ j, 0 ≤ ∑ k ∈ Finset.univ.erase j, Complex.normSq (U k j) :=
      fun j => Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
    have hre1 : ∀ j, (U j j).re ≤ 1 := by
      intro j
      have h1 : Complex.normSq (U j j) ≤ 1 := by linarith [hsplit j, hrest j]
      rw [Complex.normSq_apply] at h1
      nlinarith [sq_nonneg (U j j).im]
    have hsum : ∑ j, (U j j).re = d := by
      have := congrArg Complex.re htr
      simpa [Matrix.trace, Complex.re_sum] using this
    have hre : ∀ j, (U j j).re = 1 := by
      have h0 : ∑ j, (1 - (U j j).re) = 0 := by
        rw [Finset.sum_sub_distrib, hsum]; simp
      intro j
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.2 (hre1 j))).1 h0 j
        (Finset.mem_univ j)
      linarith
    have hdiag : ∀ j, Complex.normSq (U j j) = 1 ∧ (U j j).im = 0 := by
      intro j
      have h1 := hsplit j
      have h2 := hrest j
      have h3 := hre j
      rw [Complex.normSq_apply, h3] at h1
      constructor
      · rw [Complex.normSq_apply, h3]; nlinarith [sq_nonneg (U j j).im]
      · nlinarith [sq_nonneg (U j j).im]
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq]
      exact Complex.ext (hre i) (hdiag i).2
    · rw [Matrix.one_apply_ne hij]
      have h1 := hsplit j
      rw [(hdiag j).1] at h1
      have h0 : ∑ k ∈ Finset.univ.erase j, Complex.normSq (U k j) = 0 := by linarith
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg (U k j))).1 h0 i
        (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩)
      exact Complex.normSq_eq_zero.1 this
  · rintro rfl
    simp [Matrix.trace_one]

lemma ta_iff {G : Type} [Fintype G] [DecidableEq G] [Group G] {t : ℕ}
    (K : Fin t → Finset G) (d : Fin t → ℕ) : ∀ (fuel : ℕ) (H : Finset G) (B : ℕ),
    tableAccept K d fuel H B = true ↔ ∃ l : List (Fin t), l.length ≤ fuel ∧ (l.map d).sum ≤ B ∧
      ∀ g ∈ H, (∀ i ∈ l, g ∈ K i) → g = 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro H B
    simp only [tableAccept, decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨[], le_rfl, by simp, fun g hg _ => by simpa using h hg⟩
    · rintro ⟨l, hl, -, hg⟩
      have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      intro g hgH
      simpa using hg g hgH (by simp)
  | succ fuel ih =>
    intro H B
    simp only [tableAccept, Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (h | ⟨i, hi, l, hl, hs, hg⟩)
      · exact ⟨[], by simp, by simp, fun g hg _ => by simpa using h hg⟩
      · refine ⟨i :: l, by simp; omega, ?_, ?_⟩
        · simp only [List.map_cons, List.sum_cons]; omega
        · intro g hgH hall
          exact hg g (Finset.mem_inter.2 ⟨hgH, hall i (by simp)⟩)
            (fun j hj => hall j (by simp [hj]))
    · rintro ⟨l, hl, hs, hg⟩
      cases l with
      | nil =>
        left
        intro g hgH
        simpa using hg g hgH (by simp)
      | cons i rest =>
        right
        simp only [List.map_cons, List.sum_cons] at hs
        refine ⟨i, by omega, rest, by simp at hl; omega, by omega, ?_⟩
        intro g hg' hall
        rw [Finset.mem_inter] at hg'
        exact hg g hg'.1 (fun j hj => by
          simp only [List.mem_cons] at hj
          rcases hj with rfl | hj
          · exact hg'.2
          · exact hall j hj)

lemma prodCongr_eq_one {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (e1 : V ≃ₗ[ℂ] V) (e2 : W ≃ₗ[ℂ] W) : e1.prodCongr e2 = 1 ↔ e1 = 1 ∧ e2 = 1 := by
  constructor
  · intro h
    constructor
    · ext v
      have := congrArg (fun e : (V × W) ≃ₗ[ℂ] (V × W) => (e (v, 0)).1) h
      simpa using this
    · ext w
      have := congrArg (fun e : (V × W) ≃ₗ[ℂ] (V × W) => (e (0, w)).2) h
      simpa using this
  · rintro ⟨rfl, rfl⟩
    ext ⟨v, w⟩ <;> simp

lemma blocks_act {G : Type} [Group G] {t : ℕ} (R : Fin t → Action G) (g : G) :
    ∀ l : List (Fin t), (Action.blocks R l).act g = 1 ↔ ∀ i ∈ l, (R i).act g = 1 := by
  intro l
  induction l with
  | nil =>
    exact ⟨fun _ i hi => absurd hi (by simp), fun _ => MonoidHom.one_apply g⟩
  | cons i l ih =>
    show ((R i).act g).prodCongr ((Action.blocks R l).act g) = 1 ↔ _
    rw [prodCongr_eq_one, ih]
    simp

lemma blocks_degree {G : Type} [Group G] {t : ℕ} (R : Fin t → Action G) :
    ∀ l : List (Fin t), (Action.blocks R l).degree = (l.map fun i => (R i).degree).sum := by
  intro l
  induction l with
  | nil =>
    show Module.finrank ℂ (Fin 0 → ℂ) = 0
    simp
  | cons i l ih =>
    show Module.finrank ℂ ((R i).V × (Action.blocks R l).V) = _
    rw [Module.finrank_prod]
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    rfl

lemma shorten {G : Type} [Group G] [Finite G] {t : ℕ} (S : Fin t → Subgroup G) :
    ∀ (l : List (Fin t)) (H : Subgroup G), (∀ g ∈ H, (∀ i ∈ l, g ∈ S i) → g = 1) →
      ∃ l' : List (Fin t), l'.Sublist l ∧ 2 ^ l'.length ≤ Nat.card H ∧
        ∀ g ∈ H, (∀ i ∈ l', g ∈ S i) → g = 1 := by
  intro l
  induction l with
  | nil =>
    intro H hH
    exact ⟨[], List.Sublist.slnil, by simp; exact Nat.card_pos, hH⟩
  | cons i rest ih =>
    intro H hH
    by_cases hsub : H ≤ S i
    · obtain ⟨l', hl', hc, hg⟩ := ih H (fun g hg hall => hH g hg (fun j hj => by
        simp only [List.mem_cons] at hj
        rcases hj with rfl | hj
        · exact hsub hg
        · exact hall j hj))
      exact ⟨l', hl'.cons i, hc, hg⟩
    · obtain ⟨l', hl', hc, hg⟩ := ih (H ⊓ S i) (fun g hg hall => hH g hg.1 (fun j hj => by
        simp only [List.mem_cons] at hj
        rcases hj with rfl | hj
        · exact hg.2
        · exact hall j hj))
      refine ⟨i :: l', hl'.cons_cons i, ?_, ?_⟩
      · have hle : H ⊓ S i ≤ H := inf_le_left
        have hdvd := Subgroup.card_dvd_of_le hle
        obtain ⟨m, hm⟩ := hdvd
        have hpos : 0 < Nat.card (H ⊓ S i : Subgroup G) := Nat.card_pos
        have hne : H ⊓ S i ≠ H := fun e => hsub (e ▸ inf_le_right)
        have hm1 : m ≠ 1 := by
          intro h1
          rw [h1, mul_one] at hm
          exact hne (Subgroup.eq_of_le_of_card_ge hle hm.le)
        have hm0 : m ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hm
          exact absurd hm (Nat.card_pos (α := H)).ne'
        have hm2 : 2 ≤ m := by omega
        rw [List.length_cons, pow_succ, hm]
        calc 2 ^ l'.length * 2 ≤ Nat.card (H ⊓ S i : Subgroup G) * 2 := Nat.mul_le_mul_right 2 hc
          _ ≤ Nat.card (H ⊓ S i : Subgroup G) * m := Nat.mul_le_mul_left _ hm2
      · intro g hgH hall
        exact hg g ⟨hgH, hall i (by simp)⟩ (fun j hj => hall j (by simp [hj]))

noncomputable def ofMat {G : Type} [Group G] (d : ℕ) (M : G → Matrix (Fin d) (Fin d) ℂ)
    (h1 : M 1 = 1) (hm : ∀ x y, M (x * y) = M x * M y) : Action G where
  V := Fin d → ℂ
  add := inferInstance
  mod := inferInstance
  fd := inferInstance
  act := { toFun := fun g => LinearEquiv.ofLinearMap (Matrix.toLin' (M g)) (Matrix.toLin' (M g⁻¹))
              (by rw [← Matrix.toLin'_mul, ← hm, mul_inv_cancel, h1, Matrix.toLin'_one])
              (by rw [← Matrix.toLin'_mul, ← hm, inv_mul_cancel, h1, Matrix.toLin'_one])
           map_one' := by ext v i; simp [h1]
           map_mul' := by intro x y; ext v i; simp [hm, Matrix.mulVec_mulVec] }

lemma cayley_iff (G : Type) [Group G] (B : ℕ) : CayleyFeasible G B ↔ HasFaithfulAtMost G B := by
  constructor
  · rintro ⟨d, hd, M, h1, hm, hf⟩
    refine ⟨ofMat d M h1 hm, ?_, ?_⟩
    · show Module.finrank ℂ (Fin d → ℂ) ≤ B
      simpa using hd
    · refine (injective_iff_map_eq_one _).2 fun g hg => hf g ?_
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_one]
      apply LinearMap.ext
      intro v
      have := congrArg (fun e : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) => e v) hg
      exact this
  · rintro ⟨A, hdeg, hinj⟩
    let b := Module.finBasis ℂ A.V
    refine ⟨Module.finrank ℂ A.V, hdeg, fun g => LinearMap.toMatrix b b (A.act g).toLinearMap, ?_, ?_, ?_⟩
    · show LinearMap.toMatrix b b (A.act 1).toLinearMap = 1
      rw [map_one]
      exact LinearMap.toMatrix_id b
    · intro x y
      show LinearMap.toMatrix b b (A.act (x * y)).toLinearMap =
        LinearMap.toMatrix b b (A.act x).toLinearMap * LinearMap.toMatrix b b (A.act y).toLinearMap
      rw [map_mul, ← LinearMap.toMatrix_mul]
      rfl
    · intro x hx
      have hx' : LinearMap.toMatrix b b (A.act x).toLinearMap = 1 := hx
      apply (injective_iff_map_eq_one A.act).1 hinj
      have : (A.act x).toLinearMap = LinearMap.id :=
        (LinearMap.toMatrix b b).injective (by rw [hx', LinearMap.toMatrix_id])
      ext v
      exact congrArg (fun f => f v) this

lemma sublist_sum {l1 l2 : List ℕ} (h : l1.Sublist l2) : l1.sum ≤ l2.sum := by
  induction h with
  | slnil => exact le_refl _
  | cons a _ ih => simp only [List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.sum_cons]; omega

lemma faithful_iff (G : Type) [Group G] [Fintype G] [DecidableEq G] (t : ℕ)
    (R : Fin t → Action G) (hR : Decomposes R) (K : Fin t → Finset G) (d : Fin t → ℕ)
    (hK : ∀ i g, g ∈ K i ↔ (R i).act g = 1) (hd : ∀ i, d i = (R i).degree) (B : ℕ) :
    HasFaithfulAtMost G B ↔ ∃ l : List (Fin t), l.length ≤ (Fintype.card G).log2 ∧
        (l.map d).sum ≤ B ∧ ∀ g, (∀ i ∈ l, g ∈ K i) → g = 1 := by
  have hmap : ∀ l : List (Fin t), (l.map d).sum = (Action.blocks R l).degree := by
    intro l
    rw [blocks_degree]
    congr 1
    exact List.map_congr_left (fun i _ => hd i)
  constructor
  · rintro ⟨A, hdeg, hinj⟩
    obtain ⟨l, e, he⟩ := hR A
    have kerl : ∀ g : G, (∀ i ∈ l, g ∈ ((R i).act).ker) → g = 1 := by
      intro g hall
      have hb : (Action.blocks R l).act g = 1 :=
        (blocks_act R g l).2 fun i hi => (MonoidHom.mem_ker).1 (hall i hi)
      apply (injective_iff_map_eq_one A.act).1 hinj
      ext v
      apply e.injective
      rw [he g v, hb]
      rfl
    obtain ⟨l', hsub, hcard, hker⟩ := shorten (fun i => ((R i).act).ker) l ⊤
      (fun g _ hall => kerl g hall)
    refine ⟨l', ?_, ?_, ?_⟩
    · rw [Nat.le_log2 Fintype.card_ne_zero]
      rw [Subgroup.card_top, Nat.card_eq_fintype_card] at hcard
      exact hcard
    · calc (l'.map d).sum ≤ (l.map d).sum := sublist_sum (hsub.map d)
        _ = (Action.blocks R l).degree := hmap l
        _ = A.degree := (LinearEquiv.finrank_eq e).symm
        _ ≤ B := hdeg
    · intro g hall
      exact hker g (Subgroup.mem_top g) (fun i hi => (MonoidHom.mem_ker).2 ((hK i g).1 (hall i hi)))
  · rintro ⟨l, -, hs, hg⟩
    refine ⟨Action.blocks R l, by rw [← hmap]; exact hs, ?_⟩
    refine (injective_iff_map_eq_one _).2 fun g h1 => hg g fun i hi => (hK i g).2 ?_
    exact (blocks_act R g l).1 h1 i hi

end OMA.H85957

open OMA.H85957 OMA.S_mo_85957 in
theorem OMA.solution : type_of% @OMA.S_mo_85957.main := by
  refine ⟨fun G _ _ B => cayley_iff G B, ?_, fun t h => cert_card t h,
    fun d U hU => unitary_trace d U hU⟩
  intro G _ _ _ t R hR K d hK hd B
  have hf := faithful_iff G t R hR K d hK hd B
  refine ⟨?_, hf⟩
  rw [ta_iff K d, hf]
  simp only [Finset.mem_univ, true_implies]
